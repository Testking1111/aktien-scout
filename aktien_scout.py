#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
aktien_scout.py - sammelt Aktien-Signale und verfolgt sie mit Spielgeld auf einer eigenen Seite.

  python aktien_scout.py                    alles aktualisieren, danach Seite im Browser oeffnen
  python aktien_scout.py automatik          jeden Tag um 8 Uhr von Windows starten lassen
  python aktien_scout.py automatik-aus      taeglichen Start wieder abschalten
  python aktien_scout.py seite              nur Kurse und Seite aktualisieren
  python aktien_scout.py fonds-dazu 1167483 "Tiger Global"
  python aktien_scout.py fonds-weg 1167483

  python aktien_scout.py github             Ordner fuer den Betrieb ohne eigenen PC vorbereiten

Einzelne Teile: insider, fonds, aktivisten, strategien, news.
Das Skript liest nur. Es kauft nichts, das Depot ist reines Spielgeld.
Braucht nur Python ab 3.9, keine Zusatzpakete.
"""
import argparse
import base64
import datetime as dt
import html
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
import zlib
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ORDNER = Path(__file__).resolve().parent / "aktien_scout_daten"
CACHE = ORDNER / "cache"
JOURNAL = ORDNER / "journal.json"        # wann welches Depot was gekauft hat
SIGNALE = ORDNER / "signale.json"        # jedes Kaufsignal von Insidern und Aktivisten
STAND = ORDNER / "stand.json"            # letzte Ergebnisse, falls eine Quelle einmal ausfaellt
FONDSLISTE = ORDNER / "fonds.json"
NEWS = ORDNER / "news.json"              # alles Auffaellige mit Fundtag
TAGE = ORDNER / "tage"                   # eine Datei je Tag
SEITE = Path(__file__).resolve().parent / "Aktien-Scout.html"
KONTAKT = ORDNER / "kontakt.txt"

# ---------------------------------------------------------------- Einstellungen
MIN_KAUF_USD = 100_000      # Insider: ab dieser Kaufsumme zaehlt es als Signal
MIN_KURS = 2.0              # Insider: keine Pennystocks
MIN_FONDS = 3               # Fonds: so viele muessen die Aktie in ihren Top 10 haben
HALTEDAUER = 183            # Insider und Aktivisten: Tage bis zum Verkauf
TESTDAUER = 183             # so lange laeuft der Test
KOSTEN_SEITE = 0.0025       # Spielgeld: 0,25 % je gehandeltem Betrag, also 0,5 % fuer Kauf und Verkauf
STARTGELD = 10_000
FONDS_AB = "2026-08-01"     # ab hier werden Fonds-Meldungen geladen
KOSTEN_TRADE = 0.001        # Backtest: 0,1 % je gehandeltem Betrag
STEUER = 0.26375 * 0.70     # Backtest: Abgeltungsteuer + Soli, 30 % Teilfreistellung

FONDS = {
    1067983: "Berkshire Hathaway (Buffett)", 1061768: "Baupost (Klarman)",
    1112520: "Akre Capital", 1647251: "TCI (Hohn)", 1709323: "Himalaya (Li Lu)",
    1358706: "Abrams Capital", 1418814: "ValueAct", 1656456: "Appaloosa (Tepper)",
    1040273: "Third Point (Loeb)", 1103804: "Viking Global", 1061165: "Lone Pine",
    1489933: "Greenlight/DME (Einhorn)", 1541617: "Altimeter", 1671657: "Dorsey",
    1135730: "Coatue", 1536411: "Duquesne (Druckenmiller)",
}

AKTIVISTEN = [
    "elliott investment", "elliott associates", "starboard value", "icahn", "trian fund",
    "trian partners", "valueact", "third point", "pershing square", "jana partners",
    "engine capital", "engine no. 1", "ancora", "land & buildings", "legion partners",
    "sachem head", "corvex", "politan", "irenic", "mantle ridge", "impactive",
    "barington", "carronade", "kimmeridge", "browning west", "palliser", "engaged capital",
    "macellum", "voss capital", "blackwells", "cannell capital", "radoff", "driver management",
    "holdco asset", "stilwell", "saba capital", "bulldog investors", "muddy waters",
    "findell", "ananym", "hestia capital", "toms capital", "caligan", "raging capital", "glenview",
]

# Kaufen geschlossene Fonds mit Abschlag, keine Firmen. Anzeigen ja, Spielgeld-Kauf nein.
FONDS_AKTIVISTEN = ("saba capital", "bulldog investors")

ABSICHT = {
    "undervalued": "hält die Aktie für unterbewertet",
    "strategic alternatives": "spricht Verkauf oder Umbau an",
    "nominat": "will Kandidaten in den Vorstand bringen",
    "board representation": "will einen Sitz im Board",
    "letter to the": "hat einen Brief geschrieben",
    "proxy": "erwähnt eine Abstimmung der Aktionäre",
}


# ---------------------------------------------------------------- Netz
class Bremse:
    """Hoechstens `pro_sekunde` Anfragen, auch bei mehreren Threads (SEC erlaubt 10)."""

    def __init__(self, pro_sekunde):
        self.abstand, self.naechste, self.lock = 1 / pro_sekunde, 0.0, threading.Lock()

    def warte(self):
        with self.lock:
            jetzt = time.monotonic()
            start = max(jetzt, self.naechste)
            self.naechste = start + self.abstand
        time.sleep(max(0, start - jetzt))


SEC_BREMSE, KURS_BREMSE = Bremse(7), Bremse(3)


def kontakt():
    """Die SEC verlangt in jeder Anfrage eine Kontakt-E-Mail."""
    if os.environ.get("SEC_KONTAKT", "").strip():
        return os.environ["SEC_KONTAKT"].strip()
    if os.environ.get("GITHUB_ACTIONS"):
        raise RuntimeError("Bei GitHub fehlt das Secret SEC_KONTAKT mit deiner E-Mail")
    if KONTAKT.exists() and "@" in KONTAKT.read_text(encoding="utf-8"):
        return KONTAKT.read_text(encoding="utf-8").strip()
    print("Die US-Boersenaufsicht SEC verlangt bei automatischen Abfragen eine Kontakt-E-Mail.")
    print("Sie wird nur an sec.gov geschickt und liegt in", KONTAKT)
    while True:
        mail = input("Deine E-Mail: ").strip()
        if re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", mail) and mail.isascii():
            ORDNER.mkdir(parents=True, exist_ok=True)
            KONTAKT.write_text(mail, encoding="utf-8")
            return mail
        print("Das sieht nicht nach einer E-Mail aus, bitte noch mal.")


def hole(url, daten=None, anfang=0):
    """Laedt eine Adresse als Text, mit Bremse und Wiederholung. Mit `anfang` nur die ersten Bytes, gepackt uebertragen."""
    sec = "sec.gov/" in url
    kopf = {"User-Agent": f"aktien_scout {kontakt()}" if sec else "Mozilla/5.0", "Accept": "*/*"}
    if daten is not None:
        kopf["Content-Type"] = "application/json"
        daten = json.dumps(daten).encode()
    if anfang:
        kopf["Accept-Encoding"] = "gzip"
    fehler = None
    for versuch in range(4):
        (SEC_BREMSE if sec else KURS_BREMSE).warte()
        try:
            anfrage = urllib.request.Request(url, data=daten, headers=kopf)
            with urllib.request.urlopen(anfrage, timeout=40) as antwort:
                roh = antwort.read(anfang) if anfang else antwort.read()
                if anfang and antwort.headers.get("Content-Encoding") == "gzip":
                    roh = zlib.decompressobj(31).decompress(roh)
                return roh.decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            fehler = e
            if e.code in (400, 404):
                raise
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            fehler = e
        if "//query1." in url:                          # Yahoo hat zwei gleiche Server
            url = url.replace("//query1.", "//query2.")
        time.sleep(2 ** versuch)
    raise RuntimeError(f"{url.split('?')[0]} nicht erreichbar: {fehler}")


def sec_suche(formular, von, bis, ciks=None):
    """Alle Meldungen eines Typs aus der SEC-Suche, seitenweise."""
    treffer, ab = [], 0
    while True:
        frage = {"forms": formular, "dateRange": "custom", "startdt": von, "enddt": bis, "from": ab}
        if ciks:
            frage["ciks"] = ",".join(f"{c:010d}" for c in ciks)
        antwort = json.loads(hole("https://efts.sec.gov/LATEST/search-index?"
                                  + urllib.parse.urlencode(frage)))
        seite = antwort["hits"]["hits"]
        treffer += seite
        ab += 100
        if not seite or ab >= min(antwort["hits"]["total"]["value"], 10_000):
            return treffer


def adresse(treffer, ganze_datei=False):
    """Adresse der Meldung auf sec.gov."""
    q = treffer["_source"]
    nummer, datei = treffer["_id"].split(":", 1)
    basis = f"https://www.sec.gov/Archives/edgar/data/{int(q['ciks'][-1])}/"
    if ganze_datei:
        return f"{basis}{nummer}.txt"
    return f"{basis}{nummer.replace('-', '')}/{datei}"


def lesbar(treffer):
    """Fuer Menschen lesbare Fassung derselben Meldung."""
    xsl = treffer["_source"].get("xsl")
    url = adresse(treffer)
    if not xsl:
        return url
    kopf, datei = url.rsplit("/", 1)
    return f"{kopf}/{xsl}/{datei}"


def mit_cache(name, funktion):
    datei = CACHE / f"{name}.json"
    if datei.exists():
        try:
            return json.loads(datei.read_text(encoding="utf-8"))
        except ValueError:
            pass
    wert = funktion()
    CACHE.mkdir(parents=True, exist_ok=True)
    datei.write_text(json.dumps(wert), encoding="utf-8")
    return wert


def xml_ohne_ns(text):
    """XML einlesen und Namensraeume aus den Tags entfernen."""
    wurzel = ET.fromstring(text.strip())
    for e in wurzel.iter():
        if isinstance(e.tag, str) and "}" in e.tag:
            e.tag = e.tag.split("}", 1)[1]
    return wurzel


def zahl(text):
    try:
        return float((text or "").replace(",", ""))
    except ValueError:
        return 0.0


def txt(knoten, pfad):
    return " ".join((knoten.findtext(pfad) or "").split())


def ticker_aus(anzeigename):
    m = re.search(r"\(([A-Z0-9 ,.\-]+)\)\s+\(CIK \d+\)", anzeigename)
    return m.group(1).split(",")[0].strip() if m else ""


def parallel(funktion, liste, was):
    """Arbeitet eine Liste in Threads ab und zeigt den Fortschritt."""
    ergebnis, fehler, start = [], 0, time.monotonic()
    with ThreadPoolExecutor(6) as pool:
        for i, auftrag in enumerate([pool.submit(funktion, x) for x in liste], 1):
            try:
                ergebnis.append(auftrag.result())
            except Exception:
                fehler += 1
            if i % 50 == 0 or i == len(liste):
                print(f"\r  {i}/{len(liste)} {was}, {time.monotonic() - start:.0f} s", end="", flush=True)
    print()
    if fehler:
        print(f"  {fehler} davon waren nicht lesbar und fehlen.")
        if fehler > max(5, len(liste) * 0.2):
            raise RuntimeError(f"{fehler} von {len(liste)} {was} waren nicht lesbar, Ergebnis unbrauchbar")
    return ergebnis


# ---------------------------------------------------------------- 1. Insider
# Kaeufe aus Platzierungen und Boersengaengen sind keine freien Kaeufe an der Boerse.
KEIN_FREIER_KAUF = re.compile(
    r"private placement|public offering|registered direct|underwrit|subscription agreement|"
    r"securities purchase agreement|dividend reinvestment|employee stock purchase|rights offering", re.I)


def lies_form4(text):
    """Freie Boersenkaeufe aus einer Form-4-Meldung."""
    w = xml_ohne_ns(text)
    fussnoten = {f.get("id"): " ".join("".join(f.itertext()).split()) for f in w.iter("footnote")}
    personen, chef, intern = [], False, False
    for o in w.iter("reportingOwner"):
        titel = txt(o, "reportingOwnerRelationship/officerTitle")
        ja = lambda feld: txt(o, "reportingOwnerRelationship/" + feld).lower() in ("1", "true")
        personen.append(txt(o, "reportingOwnerId/rptOwnerName"))
        intern |= ja("isDirector") or ja("isOfficer")
        chef |= bool(re.search(r"chief (executive|financial)|\bCEO\b|\bCFO\b|president", titel, re.I)
                     and not re.search(r"vice president|\bvp\b", titel, re.I))
    plan = txt(w, "aff10b5One").lower() in ("1", "true")
    kaeufe = []
    for t in w.iter("nonDerivativeTransaction"):
        if txt(t, "transactionCoding/transactionCode") != "P":
            continue
        if txt(t, "transactionAmounts/transactionAcquiredDisposedCode/value") != "A":
            continue
        notizen = " ".join(fussnoten.get(f.get("id"), "") for f in t.iter("footnoteId"))
        if KEIN_FREIER_KAUF.search(notizen):
            continue
        menge = zahl(txt(t, "transactionAmounts/transactionShares/value"))
        preis = zahl(txt(t, "transactionAmounts/transactionPricePerShare/value"))
        if menge and preis:
            kaeufe.append([txt(t, "transactionDate/value"), menge, preis])
    return {"ticker": txt(w, "issuer/issuerTradingSymbol").upper(), "firma": txt(w, "issuer/issuerName"),
            "person": " / ".join(personen[:2]), "chef": chef, "intern": intern, "plan": plan,
            "kaeufe": kaeufe}


def insider(tage):
    heute = dt.date.today()
    print(f"Insider-Kaeufe der letzten {tage} Tage ...")
    meldungen = []
    for i in range(tage + 1):
        tag = heute - dt.timedelta(days=i)
        if tag.weekday() < 5:
            meldungen += sec_suche("4", tag.isoformat(), tag.isoformat())
    meldungen = [m for m in meldungen if m["_source"]["form"] == "4"]

    def eine(m):
        name = "f4_" + m["_id"].split(":")[0]
        return m, mit_cache(name, lambda: lies_form4(hole(adresse(m))))

    return insider_auswerten(parallel(eine, meldungen, "Insider-Meldungen"))


def insider_auswerten(gelesen):
    firmen = defaultdict(lambda: {"kaeufe": {}, "personen": set(), "chef": False, "links": [], "datum": ""})
    for m, f in gelesen:
        if re.fullmatch(r"\W*(N\s*/?\s*A|NONE|NOT .*)?\W*", f["ticker"]):
            continue                                    # nicht boersennotiert
        ticker = re.sub(r"[^A-Z0-9.\-]", "", re.split(r"[,;/ ]", f["ticker"])[0]).replace(".", "-")
        # Nachgereichte Meldungen ueber alte Kaeufe sind kein frisches Signal.
        frist = (dt.date.fromisoformat(m["_source"]["file_date"]) - dt.timedelta(days=14)).isoformat()
        f["kaeufe"] = [k for k in f["kaeufe"] if k[0] >= frist]
        if not ticker or not f["kaeufe"] or f["plan"] or not f["intern"]:
            continue
        x = firmen[ticker]
        # Derselbe Kauf taucht bei verbundenen Personen doppelt auf: nur einmal zaehlen.
        neu = {tuple(k): None for k in f["kaeufe"] if tuple(k) not in x["kaeufe"]}
        if not neu:
            continue
        x["kaeufe"].update(neu)
        x["personen"].add(f["person"])
        x["chef"] |= f["chef"]
        x["firma"] = f["firma"]
        x["links"].append(lesbar(m))
        x["datum"] = max(x["datum"], m["_source"]["file_date"])
    zeilen = []
    for ticker, x in firmen.items():
        summe = sum(menge * preis for _, menge, preis in x["kaeufe"])
        kurs = summe / sum(menge for _, menge, _ in x["kaeufe"])
        # Mehrere Personen, ein Tag, exakt ein Preis: eher Programm oder Platzierung als freie Kaeufe.
        paket = len(x["personen"]) >= 2 and len({(tag, preis) for tag, _, preis in x["kaeufe"]}) == 1
        signal = (summe >= MIN_KAUF_USD and kurs >= MIN_KURS and (len(x["personen"]) >= 2 or x["chef"])
                  and not paket and not re.search(r"\bfund\b", x["firma"], re.I))
        zeilen.append(dict(ticker=ticker, firma=x["firma"], datum=x["datum"], summe=summe, kurs=kurs,
                           personen=sorted(x["personen"]), chef=x["chef"], paket=paket, signal=signal, link=x["links"][0]))
    return sorted(zeilen, key=lambda z: (not z["signal"], -len(z["personen"]), -z["summe"]))


# ---------------------------------------------------------------- 6. Aktivisten
def lies_13d(text):
    w = xml_ohne_ns(text)
    personen = [(txt(p, "reportingPersonName"), zahl(txt(p, "percentOfClass")), txt(p, "typeOfReportingPerson"))
                for p in w.iter("reportingPersonInfo")]
    zweck = " ".join(" ".join("".join(e.itertext()).split()) for e in w.iter("transactionPurpose"))
    return {"firma": txt(w, "formData/coverPageHeader/issuerInfo/issuerName"),
            "issuer": int(zahl(txt(w, "formData/coverPageHeader/issuerInfo/issuerCIK"))),
            "ereignis": txt(w, "formData/coverPageHeader/dateOfEvent"), "personen": personen, "zweck": zweck}


def aktivisten(tage):
    heute = dt.date.today()
    print(f"Neue 5-Prozent-Einstiege der letzten {tage} Tage ...")
    alle = sec_suche("SCHEDULE 13D", (heute - dt.timedelta(days=tage)).isoformat(), heute.isoformat())
    neu = [m for m in alle if m["_source"]["form"] == "SCHEDULE 13D"]   # ohne Nachtraege (/A)

    def eine(m):
        return m, mit_cache("13d_" + m["_id"].split(":")[0], lambda: lies_13d(hole(adresse(m))))

    return aktivisten_auswerten(parallel(eine, neu, "Einstiegs-Meldungen"))


def aktivisten_auswerten(gelesen):
    zeilen = []
    for m, d in gelesen:
        q = m["_source"]
        namen = [p[0] for p in d["personen"]] or q["display_names"][1:]
        text = " | ".join(namen + q["display_names"][1:]).lower()
        bekannt = next((a for a in AKTIVISTEN if re.search(r"(?<![a-z])" + re.escape(a), text)), "")
        ticker = next((ticker_aus(n) for n in q["display_names"] if f"(CIK {d['issuer']:010d})" in n), "")
        zweck = d["zweck"].lower()
        absicht = [sinn for wort, sinn in ABSICHT.items() if wort in zweck]
        fonds = any(p[2] in ("PN", "IA", "HC") for p in d["personen"])
        if not (bekannt or (fonds and len(absicht) >= 2)):
            continue
        zeilen.append(dict(ticker=ticker, firma=d["firma"], datum=q["file_date"], wer=namen[0] if namen else "?",
                           anteil=max([p[1] for p in d["personen"]] or [0]), bekannt=bool(bekannt),
                           absicht=absicht, signal=bool(ticker and bekannt and bekannt not in FONDS_AKTIVISTEN),
                           link=lesbar(m)))
    return sorted(zeilen, key=lambda z: (z["bekannt"], z["datum"]), reverse=True)


# ---------------------------------------------------------------- 4. Hedgefonds kombinieren
def lies_13f(text):
    """Aktienbestaende aus einer 13F-Meldung, je Firma zusammengefasst."""
    m = re.search(r"<(?:\w+:)?informationTable\b.*?</(?:\w+:)?informationTable>", text, re.S)
    if not m:
        raise ValueError("keine Bestandsliste")
    firmen = {}
    for e in xml_ohne_ns(m.group(0)).iter("infoTable"):
        name = txt(e, "nameOfIssuer")
        if txt(e, "putCall") or txt(e, "shrsOrPrnAmt/sshPrnamtType") != "SH":
            continue                                    # Optionen und Anleihen weglassen
        if re.search(r"\bETF\b|SPDR|ISHARES|VANGUARD|INVESCO QQQ", name + " " + txt(e, "titleOfClass"), re.I):
            continue
        cusip, wert = txt(e, "cusip").upper(), zahl(txt(e, "value"))
        x = firmen.setdefault(cusip[:6], {"name": name, "wert": 0, "stueck": 0, "klassen": {}})
        x["wert"] += wert
        x["stueck"] += zahl(txt(e, "shrsOrPrnAmt/sshPrnamt"))
        x["klassen"][cusip] = x["klassen"].get(cusip, 0) + wert
    return firmen


def lade_fonds():
    """Fondsliste aus fonds.json, beim ersten Mal mit der Startauswahl angelegt."""
    if not FONDSLISTE.exists():
        fonds_speichern([dict(cik=c, name=n, seit=dt.date.today().isoformat()) for c, n in FONDS.items()])
    return {f["cik"]: f["name"] for f in json.loads(FONDSLISTE.read_text(encoding="utf-8"))}


def fonds_speichern(liste):
    ORDNER.mkdir(parents=True, exist_ok=True)
    FONDSLISTE.write_text(json.dumps(liste, ensure_ascii=False, indent=1), encoding="utf-8")


def fonds_aendern(cik, name=None):
    """Mit Name: Fonds aufnehmen. Ohne Name: Fonds entfernen."""
    lade_fonds()
    liste = json.loads(FONDSLISTE.read_text(encoding="utf-8"))
    rest = [f for f in liste if f["cik"] != cik]
    if name is None:
        print("Entfernt." if len(rest) < len(liste) else "Dieser Fonds stand nicht in der Liste.")
    else:
        d = json.loads(hole(f"https://data.sec.gov/submissions/CIK{cik:010d}.json"))
        neu = d["filings"]["recent"]
        if not any(f == "13F-HR" and t >= FONDS_AB for f, t in zip(neu["form"], neu["filingDate"])):
            print(f"{d['name']} hat seit {FONDS_AB} keine Bestaende (13F) gemeldet. Nicht aufgenommen.")
            return
        rest.append(dict(cik=cik, name=name, seit=dt.date.today().isoformat()))
        print(f"Aufgenommen: {name}, bei der SEC gemeldet als {d['name']}.")
    fonds_speichern(rest)


def fonds():
    liste, heute = lade_fonds(), dt.date.today()
    print(f"Bestaende von {len(liste)} Fonds ...")
    je_fonds = defaultdict(dict)
    for m in sec_suche("13F-HR", FONDS_AB, heute.isoformat(), list(liste)):
        q = m["_source"]
        cik = next((int(c) for c in q["ciks"] if int(c) in liste), None)
        if cik and q["form"] == "13F-HR":
            alt = je_fonds[cik].get(q["period_ending"])
            if not alt or q["file_date"] < alt["_source"]["file_date"]:
                je_fonds[cik][q["period_ending"]] = m
    if not je_fonds:
        raise RuntimeError("keine Fonds-Meldungen gefunden")

    def eine(a):
        cik, periode, m = a
        nr = m["_id"].split(":")[0]
        return cik, periode, m["_source"]["file_date"], mit_cache("13f_" + nr, lambda: lies_13f(hole(adresse(m, True))))

    gelesen = parallel(eine, [(c, p, m) for c, ps in je_fonds.items() for p, m in ps.items()], "Bestandslisten")
    return fonds_auswerten(gelesen, liste, (heute - dt.timedelta(days=200)).isoformat())


def fonds_auswerten(gelesen, liste, frist):
    """Gemeinsame Favoriten und fuer jeden Fonds ein nachgebautes Depot seiner zehn groessten Aktien.
    Es zaehlt immer die letzte Meldung jedes Fonds, denn sie kommen nicht am selben Tag."""
    je = defaultdict(list)
    for cik, periode, gemeldet, bestand in gelesen:
        je[cik].append((periode, gemeldet, bestand))
    aktien = defaultdict(lambda: {"fonds": [], "punkte": 0.0, "klassen": defaultdict(float), "neu": [], "mehr": []})
    klone, staende = [], []
    haupt = lambda x: max(x["klassen"], key=x["klassen"].get)
    for cik, meldungen in je.items():
        meldungen.sort(key=lambda m: m[0])
        plan = []
        for periode, gemeldet, bestand in meldungen:
            top = sorted(bestand.items(), key=lambda kv: -kv[1]["wert"])[:10]
            plan.append([gemeldet, {haupt(x): [x["wert"], x["name"]] for _, x in top}])
        klone.append(dict(cik=cik, name=liste[cik], stand=meldungen[-1][0], plan=plan))
        if meldungen[-1][1] < frist:
            continue                                    # meldet nicht mehr
        bestand = meldungen[-1][2]
        vorher = meldungen[-2][2] if len(meldungen) > 1 else None
        staende.append(meldungen[-1][0])
        gesamt = sum(x["wert"] for x in bestand.values())
        for schluessel, x in sorted(bestand.items(), key=lambda kv: -kv[1]["wert"])[:10]:
            a, gewicht = aktien[schluessel], x["wert"] / gesamt
            a["name"] = x["name"]
            a["fonds"].append([liste[cik], gewicht])
            a["punkte"] += min(gewicht, 0.15)       # ein Fonds allein soll nicht dominieren
            for c, w in x["klassen"].items():
                a["klassen"][c] += w
            if vorher is not None:
                alt = vorher.get(schluessel, {}).get("stueck", 0)
                if alt == 0:
                    a["neu"].append(liste[cik])
                elif x["stueck"] > alt * 1.05:
                    a["mehr"].append(liste[cik])
    zeilen = [dict(cusip=max(a["klassen"], key=a["klassen"].get), firma=a["name"].title(),
                   fonds=sorted(a["fonds"], key=lambda f: -f[1]), punkte=a["punkte"], neu=a["neu"], mehr=a["mehr"])
              for a in aktien.values() if len(a["fonds"]) >= MIN_FONDS]
    zeilen.sort(key=lambda z: (-len(z["fonds"]), -z["punkte"]))
    namen = {z["cusip"]: z["firma"] for z in zeilen}
    for k in klone:
        for _, d in k["plan"]:
            namen.update({c: n for c, (_, n) in d.items() if c not in namen})
    ticker = ticker_fuer(namen)
    for z in zeilen:
        z["ticker"] = ticker.get(z["cusip"], "")
        z["signal"] = bool(z["ticker"])
    for k in klone:
        k["plan"] = [[tag, {ticker[c]: w for c, (w, _) in d.items() if c in ticker}] for tag, d in k["plan"]]
    return dict(zeilen=zeilen, klone=sorted(klone, key=lambda k: k["name"]), von=min(staende), bis=max(staende))


def ticker_fuer(namen):
    """CUSIP-Nummern in Boersenkuerzel uebersetzen (OpenFIGI, sonst Namensvergleich)."""
    datei = CACHE / "cusip_ticker.json"
    bekannt = json.loads(datei.read_text(encoding="utf-8")) if datei.exists() else {}
    offen = [c for c in namen if c not in bekannt]
    for i in range(0, len(offen), 10):
        teil = offen[i:i + 10]
        if i:
            time.sleep(2.6)                             # erlaubt sind 25 Anfragen pro Minute
        try:
            antwort = json.loads(hole("https://api.openfigi.com/v3/mapping",
                                      [{"idType": "ID_CUSIP", "idValue": c, "exchCode": "US"} for c in teil]))
            for c, a in zip(teil, antwort):
                if a.get("data"):
                    bekannt[c] = a["data"][0]["ticker"].replace("/", "-")
        except Exception as e:
            print("  OpenFIGI nicht erreichbar, vergleiche Firmennamen:", e)
            break
    fehlend = [c for c in namen if c not in bekannt]
    if fehlend:
        kurz = lambda n: " ".join(re.sub(
            r"\b(INC|CORP|CO|LTD|PLC|DEL|NEW|HOLDINGS?|HLDGS?|GROUP|COM|THE|CL [A-C])\b|[^A-Z0-9 ]", "", n.upper()).split())
        try:
            liste = {}
            for f in json.loads(hole("https://www.sec.gov/files/company_tickers.json")).values():
                liste.setdefault(kurz(f["title"]), f["ticker"])
            bekannt.update({c: liste[kurz(namen[c])] for c in fehlend if kurz(namen[c]) in liste})
        except Exception as e:
            print("  Tickerliste nicht erreichbar:", e)
    CACHE.mkdir(parents=True, exist_ok=True)
    datei.write_text(json.dumps(bekannt), encoding="utf-8")
    return bekannt


# ---------------------------------------------------------------- Kurse
def kurse(ticker, start, intervall="1d"):
    """[(Datum, bereinigter Schlusskurs)] von Yahoo Finance, in Boersenzeit."""
    p1 = int(dt.datetime.combine(start, dt.time(), dt.timezone.utc).timestamp())
    url = (f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(ticker)}"
           f"?period1={p1}&period2={int(time.time())}&interval={intervall}")
    r = json.loads(hole(url))["chart"]["result"][0]
    if r["meta"].get("dataGranularity", intervall) != intervall:
        raise RuntimeError(f"Yahoo liefert fuer {ticker} das falsche Intervall")
    # Monatswerte beginnen um 0 Uhr New Yorker Zeit, also 4 oder 5 Uhr UTC am Monatsersten.
    # Der Versatz gilt nur fuer heute und wuerde Sommermonate in den Vormonat schieben.
    versatz = 0 if intervall == "1mo" else r["meta"].get("gmtoffset", 0)
    reihe = {}
    for t, k in zip(r.get("timestamp", []), r["indicators"]["adjclose"][0].get("adjclose", [])):
        if k:
            reihe[dt.datetime.fromtimestamp(t + versatz, dt.timezone.utc).date()] = k
    handel = r["meta"].get("currentTradingPeriod", {}).get("regular", {})
    if intervall == "1d" and reihe and handel.get("start", 0) <= time.time() < handel.get("end", 0) + 900:
        reihe.pop(dt.datetime.fromtimestamp(handel["end"] + versatz, dt.timezone.utc).date(), None)   # Boerse noch offen
    return sorted(reihe.items())


def tageskurse(ticker_liste, start):
    """{Ticker: {Datum: Kurs}}. Faellt Yahoo aus, gelten die zuletzt gespeicherten Kurse."""
    ordner = CACHE / "kurse"
    ordner.mkdir(parents=True, exist_ok=True)

    def eine(t):
        datei = ordner / (re.sub(r"[^A-Z0-9.\-]", "_", t) + "_.json")      # Unterstrich: CON oder PRN sind in Windows verboten
        try:
            reihe = {d.isoformat(): p for d, p in kurse(t, start)}
            if reihe:
                datei.write_text(json.dumps(reihe), encoding="utf-8")
                return t, reihe
        except Exception:
            pass
        return t, json.loads(datei.read_text(encoding="utf-8")) if datei.exists() else {}

    return dict(parallel(eine, sorted(set(ticker_liste)), "Kurse"))


# ---------------------------------------------------------------- 7. Handelsstrategien
SEKTOREN = ["XLB", "XLE", "XLF", "XLI", "XLK", "XLP", "XLU", "XLV", "XLY"]


def wahl_liegenlassen(k, i):
    return ["SPY"]


def wahl_trend(k, i):
    schnitt = sum(k["SPY"][i - 9:i + 1]) / 10
    return ["SPY"] if k["SPY"][i] > schnitt else ["SHY"]


def wahl_dual(k, i):
    r = {t: k[t][i] / k[t][i - 12] for t in ("SPY", "EFA", "SHY")}
    bester = max(("SPY", "EFA"), key=r.get)
    return [bester] if r[bester] > r["SHY"] else ["AGG"]


def wahl_sektoren(k, i):
    return sorted(SEKTOREN, key=lambda t: k[t][i - 1] / k[t][i - 12], reverse=True)[:3]


STRATEGIEN = {
    "spy": ("S&P 500 liegen lassen", wahl_liegenlassen),
    "trend": ("Trendfolge", wahl_trend),
    "dual": ("Dual Momentum", wahl_dual),
    "branchen": ("Branchen-Momentum", wahl_sektoren),
}


def simuliere(k, wahl, von, bis, kosten=0.0, steuer=0.0):
    """Entscheidung am Monatsende, Kauf zum selben Schluss, Ergebnis ab dem Folgemonat.
    Verluste werden mit spaeteren Gewinnen verrechnet, am Ende wird alles verkauft."""
    bar, depot, topf, verlauf, wechsel = 1.0, {}, 0.0, [], 0     # depot: Titel -> [Wert, Einstand]

    def verkaufe(t):
        nonlocal topf
        wert, einstand = depot.pop(t)
        erloes = wert * (1 - kosten)
        topf += erloes - einstand                   # topf ist nie positiv: nur offene Verluste
        steuerpflichtig, topf = max(topf, 0), min(topf, 0)
        return erloes - steuer * steuerpflichtig

    for i in range(von, bis):
        ziel = wahl(k, i)
        if set(ziel) != set(depot):
            wechsel += bool(depot)
            for t in [t for t in depot if t not in ziel]:
                bar += verkaufe(t)
            neu = [t for t in ziel if t not in depot]
            je = bar / len(neu)
            for t in neu:
                depot[t] = [je * (1 - kosten), je]
            bar = 0.0
        for t in depot:
            depot[t][0] *= k[t][i + 1] / k[t][i]
        verlauf.append(sum(w for w, _ in depot.values()))
    ende = sum(verkaufe(t) for t in list(depot))
    hoch, rueck = 1.0, 0.0
    for w in verlauf:
        hoch = max(hoch, w)
        rueck = min(rueck, w / hoch - 1)
    jahre = (bis - von) / 12
    return dict(pa=ende ** (1 / jahre) - 1, rueckgang=rueck, wechsel=wechsel / jahre, verlauf=[1.0] + verlauf)


def strategien():
    print("Backtest bekannter Strategien ...")
    monate = {}
    for t in ["SPY", "EFA", "AGG", "SHY"] + SEKTOREN:
        monate[t] = {d.strftime("%Y-%m"): p for d, p in kurse(t, dt.date(2000, 1, 1), "1mo")}
        monate[t].pop(dt.date.today().strftime("%Y-%m"), None)     # laufender Monat ist unfertig
    achse = sorted(set.intersection(*(set(m) for m in monate.values())))
    j = [int(a[:4]) * 12 + int(a[5:]) for a in achse]
    if len(j) < 60 or j[-1] - j[0] != len(j) - 1:
        raise RuntimeError("in den Kursdaten fehlen Monate, Rueckblick waere falsch")
    try:
        welt = {d.strftime("%Y-%m"): p for d, p in kurse("URTH", dt.date(2000, 1, 1), "1mo")}
    except Exception:
        welt = {}
    return strategien_auswerten({t: [m[a] for a in achse] for t, m in monate.items()}, achse, welt)


def strategien_auswerten(k, achse, welt):
    von, bis = 12, len(achse) - 1
    mitte = (von + bis) // 2
    zeilen, linien, ziele = [], {}, {}
    for kennung, (name, wahl) in STRATEGIEN.items():
        roh = simuliere(k, wahl, von, bis)
        netto = simuliere(k, wahl, von, bis, KOSTEN_TRADE, STEUER)
        a = simuliere(k, wahl, von, mitte, KOSTEN_TRADE, STEUER)
        b = simuliere(k, wahl, mitte, bis, KOSTEN_TRADE, STEUER)
        linien[kennung] = [round(w * STARTGELD, 2) for w in simuliere(k, wahl, von, bis, KOSTEN_TRADE)["verlauf"]]
        zeilen.append(dict(id=kennung, name=name, brutto=roh["pa"], netto=netto["pa"], rueckgang=roh["rueckgang"],
                           haelfte1=a["pa"], haelfte2=b["pa"], wechsel=roh["wechsel"]))
        if kennung != "spy":
            ziele[kennung] = {t: 1.0 for t in wahl(k, bis)}      # gilt fuer den laufenden Monat
    basis = zeilen[0]
    for z in zeilen:
        z["besser"] = sum(z[h] > basis[h] + 1e-9 for h in ("haelfte1", "haelfte2"))
    linien["welt"] = [welt.get(m) for m in achse[von:]]
    return dict(zeilen=zeilen, grenzen=[achse[von], achse[mitte], achse[bis]], monate=achse[von:], linien=linien, ziele=ziele)


# ---------------------------------------------------------------- Spielgeld-Depots
# Journal und Signale werden nur ergaenzt, nie umgeschrieben. Kommt spaeter ein Fonds dazu, der gut lief,
# zaehlt er erst ab dem Tag seiner Aufnahme. Sonst wuerde das Ergebnis im Nachhinein geschoent.
DEPOTS = {"insider": "Insider", "fonds": "Fonds-Favoriten", "aktivisten": "Aktivisten",
          "trend": "Trendfolge", "dual": "Dual Momentum", "branchen": "Branchen-Momentum",
          "spy": "S&P 500", "welt": "MSCI World"}
ETF = {"spy": "SPY", "welt": "URTH"}
KLARNAMEN = {"SPY": "S&P 500", "URTH": "MSCI World", "EFA": "Industrieländer ohne USA", "AGG": "US-Anleihen", "SHY": "kurze US-Anleihen",
             "XLB": "Rohstoffe", "XLE": "Energie", "XLF": "Finanzen", "XLI": "Industrie", "XLK": "Technologie", "XLP": "Basiskonsum",
             "XLU": "Versorger", "XLV": "Gesundheit", "XLY": "Konsum"}


def lesen(datei, leer):
    return json.loads(datei.read_text(encoding="utf-8")) if datei.exists() else leer


def schreiben(datei, wert):
    """Erst daneben schreiben, dann tauschen: ein Absturz kann die gesammelten Daten nicht zerstoeren."""
    datei.parent.mkdir(parents=True, exist_ok=True)
    neben = datei.with_suffix(".neu")
    neben.write_text(json.dumps(wert, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(neben, datei)


def signaltag(jetzt=None):
    """Gekauft wird zum ersten Schlusskurs NACH diesem Tag. Die US-Boerse schliesst um 20 oder 21 Uhr UTC:
    Was bis 19:30 Uhr UTC gefunden wird, ist noch zum Schluss desselben Tages kaufbar."""
    jetzt = jetzt or dt.datetime.now(dt.timezone.utc)
    frueh = (jetzt.hour, jetzt.minute) < (19, 30)
    return (jetzt.date() - dt.timedelta(days=1 if frueh else 0)).isoformat()


def plus(tag, n):
    return (dt.date.fromisoformat(tag) + dt.timedelta(days=n)).isoformat()


def signale_merken(quelle, zeilen, tag):
    alle = lesen(SIGNALE, [])
    offen = {(s["quelle"], s["ticker"]) for s in alle if plus(s["tag"], HALTEDAUER) > tag}
    neu = [dict(quelle=quelle, ticker=z["ticker"], firma=z["firma"], tag=tag, link=z["link"])
           for z in zeilen if z["signal"] and (quelle, z["ticker"]) not in offen]
    schreiben(SIGNALE, alle + neu)
    print(f"  {len(neu)} neue Spielgeld-Kaeufe")


def ziel_aus_signalen(quelle, tag):
    """Jede offene Aktie gleich viel, hoechstens 10 % vom Depot. Der Rest liegt im S&P 500."""
    offen = sorted({s["ticker"] for s in lesen(SIGNALE, [])
                    if s["quelle"] == quelle and s["tag"] <= tag < plus(s["tag"], HALTEDAUER)})
    if not offen:
        return {"SPY": 1.0}
    je = min(0.10, 1 / len(offen))
    ziel = {t: je for t in offen}
    if je * len(offen) < 0.999:
        ziel["SPY"] = ziel.get("SPY", 0) + 1 - je * len(offen)
    return ziel


def journal_ergaenzen(ziele, tag):
    journal = lesen(JOURNAL, {"start": tag, "depots": {}})
    for name, ziel in ziele.items():
        summe = sum(ziel.values())
        if not summe:
            continue
        ziel = {t: round(w / summe, 6) for t, w in sorted(ziel.items())}
        plan = journal["depots"].setdefault(name, [])
        if plan and plan[-1][1] == ziel:
            continue
        if plan and plan[-1][0] == tag:
            plan[-1][1] = ziel                          # noch nicht gekauft, also nur ersetzen
        else:
            plan.append([tag, ziel])
    schreiben(JOURNAL, journal)


def ziele_aus(name, wert, tag):
    if name in ("insider", "aktivisten"):
        signale_merken(name, wert, tag)
        return {name: ziel_aus_signalen(name, tag)}
    if name == "news":
        return {}
    if name == "fonds":
        ziele = {f"fonds:{k['cik']}": k["plan"][-1][1] for k in wert["klone"]}
        ziele["fonds"] = {z["ticker"]: 1.0 for z in wert["zeilen"] if z["signal"]}
        return ziele
    return wert["ziele"]


def auffuellen(reihe, tage):
    """Kurse auf die Handelstage legen. An Tagen ohne Kurs gilt der letzte bekannte."""
    aus, letzter, i, punkte = [], None, 0, sorted(reihe.items())
    for t in tage:
        while i < len(punkte) and punkte[i][0] <= t:
            letzter = punkte[i][1]
            i += 1
        aus.append(letzter)
    return aus


def wertverlauf(plan, preise, tage):
    """Depotwert je Handelstag. Umgeschichtet wird zum ersten Schlusskurs nach dem Signaltag."""
    stueck, bar, naechster, aus = {}, float(STARTGELD), 0, []
    for i, tag in enumerate(tage):
        faellig = None
        while naechster < len(plan) and plan[naechster][0] < tag:
            faellig = plan[naechster][1]
            naechster += 1
        if faellig is None and naechster == 0:
            aus.append(None)                            # noch nicht gestartet
            continue
        wert = bar + sum(n * preise[t][i] for t, n in stueck.items())
        if faellig is not None:
            kaufbar = {t: w for t, w in faellig.items() if t in preise and preise[t][i]}
            summe = sum(kaufbar.values())
            if summe:
                ziel = {t: wert * w / summe for t, w in kaufbar.items()}
                bewegt = sum(abs(ziel.get(t, 0) - stueck.get(t, 0) * (preise[t][i] if t in stueck else 0))
                             for t in set(ziel) | set(stueck))
                netto = wert - bewegt * KOSTEN_SEITE
                stueck = {t: z * netto / wert / preise[t][i] for t, z in ziel.items()}
                wert, bar = netto, 0.0
        aus.append(round(wert, 2))
    return aus


def rendite(werte):
    da = [w for w in werte if w is not None]
    return da[-1] / da[0] - 1 if len(da) > 1 else None


def rueckgang(werte):
    hoch, tief = 0.0, 0.0
    for w in werte:
        if w is not None:
            hoch = max(hoch, w)
            tief = min(tief, w / hoch - 1)
    return tief


def auswerten(stand):
    """Rechnet alle Depots aus Journal und Kursen neu durch. Tage, an denen der PC aus war, fuellen sich so von selbst."""
    journal, signale = lesen(JOURNAL, None), lesen(SIGNALE, [])
    if not journal:
        raise RuntimeError("Noch keine Daten. Starte das Skript einmal ohne Zusatz.")
    start = journal["start"]
    klone = stand.get("fonds", {}).get("daten", {}).get("klone", [])
    plaene = {**journal["depots"], "spy": [[start, {"SPY": 1}]], "welt": [[start, {"URTH": 1}]]}
    ticker = {"SPY", "URTH"} | {s["ticker"] for s in signale}
    for plan in list(plaene.values()) + [k["plan"] for k in klone]:
        for _, ziel in plan:
            ticker |= set(ziel)
    print(f"Kurse fuer {len(ticker)} Aktien und ETFs ...")
    frueh = min([start] + [k["plan"][0][0] for k in klone])
    roh = tageskurse(ticker, dt.date.fromisoformat(plus(frueh, -10)))
    if not roh.get("SPY") or not roh.get("URTH"):
        raise RuntimeError("Yahoo liefert gerade keine Kurse")
    alle = sorted(t for t in roh["SPY"] if t > frueh)
    preise = {t: auffuellen(r, alle) for t, r in roh.items() if r}
    ab = next((i for i, t in enumerate(alle) if t > start), len(alle))
    tage = alle[ab:]
    test_preise = {t: r[ab:] for t, r in preise.items()}
    linien = {n: wertverlauf(p, test_preise, tage) for n, p in plaene.items()}

    def gegen(name, markt):
        """Rendite eines Depots und des Marktes im selben Zeitraum."""
        von = next((i for i, w in enumerate(linien[name]) if w is not None), None)
        return (None, None) if von is None else (rendite(linien[name]), rendite(linien[markt][von:]))

    rang = []
    for n, titel in DEPOTS.items():
        if n in linien:
            r, m = gegen(n, "spy")
            inhalt = plaene[n][-1][1] if plaene.get(n) else {}
            rang.append(dict(id=n, name=titel, wert=next((w for w in reversed(linien[n]) if w is not None), None),
                             rendite=r, markt=m, tief=rueckgang(linien[n]), aktien=sorted(inhalt, key=lambda t: -inhalt[t])))
    kaeufe = []
    for s in signale:
        reihe = test_preise.get(s["ticker"])
        i = next((i for i, t in enumerate(tage) if t > s["tag"]), None)
        k = dict(s, kauf=None, rendite=None, markt=None, ohne=reihe is None, zu=False)
        if reihe and i is not None and reihe[i]:
            j = next((j for j in range(len(tage) - 1, -1, -1) if tage[j] <= plus(s["tag"], HALTEDAUER)))
            k["kauf"], k["zu"] = tage[i], tage[-1] > plus(s["tag"], HALTEDAUER)
            if j > i:
                k["rendite"] = reihe[j] / reihe[i] - 1 - 2 * KOSTEN_SEITE
                k["markt"] = test_preise["SPY"][j] / test_preise["SPY"][i] - 1
        kaeufe.append(k)
    einzeln = []
    for k in klone:
        werte = wertverlauf(k["plan"], preise, alle)
        von = next((i for i, w in enumerate(werte) if w is not None), None)
        if von is None:
            continue
        name = f"fonds:{k['cik']}"
        r, m = gegen(name, "spy") if name in linien else (None, None)
        ziel = k["plan"][-1][1]
        einzeln.append(dict(name=k["name"], werte=werte[von:], seit=alle[von], zurueck=rendite(werte), zurueck_markt=rendite(preise["SPY"][von:]),
                            rendite=r, markt=m, stand=k["stand"], top=sorted(ziel, key=lambda t: -ziel[t])[:5]))
    return dict(start=start, tage=tage, linien={n: linien[n] for n in DEPOTS if n in linien}, rang=rang, kaeufe=kaeufe,
                fonds=einzeln, vorlauf=dict(tage=alle, spy=preise["SPY"], welt=preise["URTH"]))


# ---------------------------------------------------------------- News: worauf man schauen koennte
MIN_IPO = 100e6             # kleinere Boersengaenge weglassen
GROSSER_IPO = 500e6         # ab hier wird verfolgt, was daraus wurde
KEINE_FIRMA = {"6770", "6221"}   # leere Boersenmaentel (SPACs) und Rohstoff- oder Krypto-ETFs
BANKEN = ["Goldman Sachs", "Morgan Stanley", "J.P. Morgan", "BofA Securities", "Citigroup", "Barclays", "UBS", "Deutsche Bank", "Jefferies",
          "Wells Fargo", "Evercore", "RBC Capital"]


def lies_prospekt(text):
    """Deckblatt eines Boersenprospekts: Ist es ein Boersengang, zu welchem Preis und mit welchem Volumen?"""
    t = re.sub(r"<(ix:header|style|script)\b.*?</\1>", " ", text, flags=re.S | re.I)
    t = " ".join(html.unescape(re.sub(r"<[^>]*>?", " ", t)).split())[:22000]
    t = re.sub(r"\$\s+(?=\d)", "$", t)
    # Spaetere Aktienverkaeufe erwaehnen den Boersengang auch, nennen aber den letzten Kurs statt "bisher kein Handel".
    ist = bool(re.search(r"\bthis is (an|our|the) initial public offering", t, re.I)
               or (re.search(r"\bno (established |current )?public (trading )?market", t, re.I) and re.search("initial public offering", t, re.I)
                   and not re.search(r"last reported (sales?|closing) price|closing (sales? )?price of our", t, re.I)))
    preis = volumen = 0.0
    m = re.search(r"(?:offering price|price to (?:the )?public)[^$]{0,60}\$([\d,]+\.\d+)\s*\$([\d,]{9,})", t, re.I)
    if m:
        preis, volumen = zahl(m.group(1)), zahl(m.group(2))
    else:
        p = re.search(r"offering price[^$]{0,60}\$([\d,]+\.\d+)", t, re.I)
        n = (re.search(r"\b(\d{1,3}(?:,\d{3}){2,})\s+(?:American Depositary Shares|ADSs)", t, re.I)     # der Preis gilt je ADS
             or re.search(r"\b(\d{1,3}(?:,\d{3}){2,})\s+(?:[\w-]+\s+){0,5}shares", t, re.I))
        if p and n:
            preis, volumen = zahl(p.group(1)), zahl(p.group(1)) * zahl(n.group(1))
    spanne = re.search(r"between \$([\d,]+\.\d+) and \$([\d,]+\.\d+)", t)
    kuerzel = re.search(r"(?:symbol|ticker)s?\s*[“\"']\s*([A-Z]{1,5})\b", t)
    return dict(ist=ist, preis=preis, volumen=volumen, spanne=[zahl(spanne.group(1)), zahl(spanne.group(2))] if spanne else None,
                ticker=kuerzel.group(1) if kuerzel else "", banken=[b for b in BANKEN if re.search(r"(?<!\w)" + re.escape(b) + r"(?!\w)", t, 0 if b == "UBS" else re.I)][:3])


def boersengaenge():
    """Boersengaenge direkt aus den Prospekten bei der SEC: 424B4 ist der fertige mit Preis, S-1 und F-1 sind Antraege."""
    heute = dt.date.today()
    fertig = sec_suche("424B4", (heute - dt.timedelta(days=210)).isoformat(), heute.isoformat())
    antraege = sec_suche("S-1,F-1", (heute - dt.timedelta(days=30)).isoformat(), heute.isoformat())
    firma = lambda m: not KEINE_FIRMA & set(m["_source"].get("sics") or [])
    je = {}                                             # je Firma nur der neueste Antrag, die Suche liefert den neuesten zuerst
    for m in filter(firma, antraege):
        je.setdefault(m["_source"]["ciks"][0], m)

    def eine(m):
        return m, mit_cache("prospekt2_" + m["_id"].split(":")[0], lambda: lies_prospekt(hole(adresse(m), anfang=200_000)))

    aus = {}
    for m, p in parallel(eine, [m for m in fertig if firma(m)] + list(je.values()), "Prospekte"):
        q = m["_source"]
        cik, name = q["ciks"][0], sec_name(q["display_names"][0])
        if not p["ist"]:
            continue
        x = dict(id=cik, firma=name, ticker=ticker_aus(q["display_names"][0]) or p["ticker"], tag=q["file_date"], preis=p["preis"],
                 volumen=p["volumen"], spanne=p["spanne"], banken=p["banken"], link=lesbar(m))
        if q["form"] == "424B4":
            if p["volumen"] >= MIN_IPO:
                aus[cik] = dict(x, art="gestartet")
        elif p["banken"] and aus.get(cik, {}).get("art") != "gestartet":
            aus[cik] = dict(x, art="geplant" if p["spanne"] else "beantragt")
    return sorted(aus.values(), key=lambda x: x["tag"], reverse=True)


def dollar(x):
    return f"{x:.2f} $".replace(".", ",")


def sec_name(anzeige):
    return re.sub(r"\s*\((CIK \d+|[A-Z0-9 ,.\-]+)\)", "", anzeige).strip()


def news(stand):
    """Sammelt Auffaelliges. Jeder Eintrag bleibt mit dem Tag gespeichert, an dem er gefunden wurde."""
    print("News: Boersengaenge, Uebernahmen, Abspaltungen ...")
    heute, neu, fehler = dt.date.today(), [], []
    daten = lambda n: stand.get(n, {}).get("daten")

    def eintrag(kennung, art, tag, ticker, firma, text, link="", gross=False):
        neu.append(dict(id=kennung, art=art, tag=tag, ticker=ticker, firma=firma, text=text, link=link, gross=gross))

    ipos = daten("news")["ipos"] if daten("news") else []
    ipos_frisch = False
    try:
        ipos = boersengaenge()
        ipos_frisch = True
    except Exception as e:
        fehler.append(f"Börsengänge nicht abrufbar ({e})")
    frisch = (heute - dt.timedelta(days=30)).isoformat()
    for x in ipos:
        if x["tag"] < frisch and not (x["art"] == "gestartet" and x["volumen"] >= 10e9):
            continue
        mit = f", begleitet von {', '.join(x['banken'])}" if x["banken"] else ""
        if x["art"] == "gestartet":
            text = f"Neu an der Börse zu {dollar(x['preis'])} je Aktie, Volumen {usd(x['volumen'])}."
        elif x["art"] == "geplant":
            text = f"Steht kurz vor dem Börsengang, Preisspanne {dollar(x['spanne'][0])} bis {dollar(x['spanne'][1])}{mit}."
        else:
            text = f"Hat einen Börsengang beantragt{mit}."
        eintrag(f"ipo:{x['id']}:{x['art']}", "Börsengang", x["tag"], x["ticker"], x["firma"], text, x["link"], x["volumen"] >= 1e9 or x["art"] == "geplant")
    for formular, art, tage in (("SC TO-T", "Übernahme", 30), ("10-12B", "Abspaltung", 45)):
        try:
            for m in sec_suche(formular, (heute - dt.timedelta(days=tage)).isoformat(), heute.isoformat()):
                q = m["_source"]
                if q["form"] != formular:
                    continue                            # Nachtraege weglassen
                namen = q["display_names"]
                if art == "Übernahme":
                    text = f"Übernahmeangebot von {sec_name(namen[1]).rstrip('.')}." if len(namen) > 1 else "Übernahmeangebot liegt vor."
                else:
                    text = "Will als eigene Aktie an die Börse, meist als Abspaltung von einem Konzern."
                eintrag(f"sec:{m['_id'].split(':')[0]}", art, q["file_date"], ticker_aus(namen[0]), sec_name(namen[0]), text, lesbar(m))
        except Exception as e:
            fehler.append(f"{art} nicht abrufbar ({e})")
    gefunden = defaultdict(dict)                        # Aktie -> Quelle -> Erklaerung
    for z in daten("insider") or []:
        if z["signal"]:
            gefunden[z["ticker"]]["Insider"] = (z["firma"], f"Insider kauften für {usd(z['summe'])}")
            if z["summe"] >= 1e6:
                n = len(z["personen"])
                wer = ("Der Chef oder Finanzchef kaufte" if z["chef"] else "Ein Insider kaufte") if n == 1 else f"{n} Insider{', darunter der Chef oder Finanzchef,' if z['chef'] else ''} kauften"
                eintrag(f"insider:{z['ticker']}:{z['datum'][:7]}", "Insider", z["datum"], z["ticker"], z["firma"],
                        f"{wer} für {usd(z['summe'])}.",
                        z["link"], z["summe"] >= 5e6)
    for z in daten("aktivisten") or []:
        if z["signal"]:
            anteil = f"{z['anteil']:.1f}".replace(".", ",")
            gefunden[z["ticker"]]["Aktivist"] = (z["firma"], f"{z['wer']} hält {anteil} %")
            eintrag(f"aktivist:{z['ticker']}:{z['datum']}", "Aktivist", z["datum"], z["ticker"], z["firma"],
                    f"{z['wer']} ist mit {anteil} % eingestiegen.", z["link"])
    f = daten("fonds")
    if f:
        halter = defaultdict(list)
        for k in f["klone"]:
            for t in k["plan"][-1][1]:
                halter[t].append(re.sub(r" \(.*", "", k["name"]))
        for x in ipos:
            if x["art"] == "gestartet" and x["ticker"]:
                gefunden[x["ticker"]]["Börsengang"] = (x["firma"], "neu an der Börse")
        for t, wer in halter.items():
            if t in gefunden:
                gefunden[t]["Fonds"] = (next(iter(gefunden[t].values()))[0], f"unter den zehn größten Positionen bei {', '.join(wer[:4])}")
        for z in f["zeilen"]:
            if len(z["neu"]) >= 2 and z["ticker"]:
                eintrag(f"fonds:{z['ticker']}:{f['bis']}", "Fonds", f["bis"], z["ticker"], z["firma"],
                        f"{len(z['neu'])} Fonds sind neu eingestiegen: {', '.join(z['neu'])}.")
    for t, q in gefunden.items():
        if len(q) >= 2:
            text = "; ".join(x[1] for x in q.values())
            eintrag(f"doppelt:{t}:{'+'.join(sorted(q))}", "Doppelt aufgefallen", heute.isoformat(), t, next(iter(q.values()))[0], text[0].upper() + text[1:] + ".", gross=True)
    alt = lesen(NEWS, [])
    if ipos_frisch:                                     # frische Eintraege, die eine erneute Pruefung nicht bestehen, wieder entfernen
        gueltig, woche, neulich = {x["id"] for x in ipos}, plus(heute.isoformat(), -7), plus(heute.isoformat(), -25)
        alt = [n for n in alt if not (n["art"] == "Börsengang" and n["gefunden"] >= woche and n["tag"] >= neulich and n["id"].split(":")[1] not in gueltig)]
    da = {n["id"] for n in alt}
    dazu = [dict(n, gefunden=heute.isoformat()) for n in neu if n["id"] not in da]
    schreiben(NEWS, alt + dazu)
    print(f"  {len(dazu)} neue Eintraege")
    if fehler and len(fehler) == 3:
        raise RuntimeError("; ".join(fehler))
    return dict(ipos=ipos, hinweis="; ".join(fehler))


def ipo_verlauf(ipos):
    """Was aus den grossen Boersengaengen wurde, gerechnet ab dem ersten Schlusskurs."""
    gross = sorted((x for x in ipos if x["art"] == "gestartet" and x["volumen"] >= GROSSER_IPO and re.fullmatch(r"[A-Z]{1,5}", x["ticker"])),
                   key=lambda x: -x["volumen"])[:15]
    if not gross:
        return []
    print("Was wurde aus den grossen Boersengaengen ...")
    roh = tageskurse([x["ticker"] for x in gross], dt.date.fromisoformat(plus(min(x["tag"] for x in gross), -20)))
    spy = {d.isoformat(): p for d, p in kurse("SPY", dt.date.fromisoformat(plus(min(x["tag"] for x in gross), -20)))}
    aus = []
    for x in gross:
        reihe = roh.get(x["ticker"]) or {}
        tage = sorted(reihe)
        if len(tage) < 2 or not plus(x["tag"], -6) <= tage[0] <= plus(x["tag"], 7):
            continue                                    # schon vorher gehandelt oder Kuerzel passt nicht
        markt, preis = auffuellen(spy, tage), x["preis"]
        aus.append(dict(firma=x["firma"], ticker=x["ticker"], tag=tage[0], volumen=x["volumen"], preis=preis, erster=reihe[tage[0]], jetzt=reihe[tage[-1]],
                        seit_preis=reihe[tage[-1]] / preis - 1 if preis else None, seit_start=reihe[tage[-1]] / reihe[tage[0]] - 1,
                        markt=markt[-1] / markt[0] - 1, tage=tage, werte=[round(reihe[t], 4) for t in tage], spy=[round(p, 4) for p in markt]))
    return aus


# ---------------------------------------------------------------- Tagesarchiv
def tag_speichern(w):
    """Haelt fest, was die Seite heute zeigt. Fruehere Tage werden nie mehr angefasst."""
    heute = dt.date.today().isoformat()
    frueher = [lesen(d, {}) for d in sorted(TAGE.glob("*.json")) if d.stem < heute]
    bekannt = {k["id"] for t in frueher for k in t.get("kaeufe", [])}
    kaeufe = [dict(id=f"{s['quelle']}:{s['ticker']}:{s['tag']}", quelle=s["quelle"], ticker=s["ticker"], firma=s["firma"]) for s in lesen(SIGNALE, [])]
    schreiben(TAGE / f"{heute}.json", dict(
        tag=heute, zeit=f"{dt.datetime.now():%H:%M}", kurse_bis=w["vorlauf"]["tage"][-1],
        depots={z["id"]: dict(wert=z["wert"], aktien=z["aktien"]) for z in w["rang"]},
        fonds={z["name"]: round(z["rendite"], 5) for z in w["fonds"] if z["rendite"] is not None},
        kaeufe=[k for k in kaeufe if k["id"] not in bekannt],
        news=[{k: n[k] for k in ("art", "ticker", "firma", "text")} for n in lesen(NEWS, []) if n["gefunden"] == heute]))


# ---------------------------------------------------------------- Umzug zu GitHub
ABLAUF = r'''name: Aktien-Scout

on:
  schedule:
    - cron: '17 5 * * *'
    - cron: '47 11 * * *'
  workflow_dispatch:
    inputs:
      fonds_nummer:
        description: 'Nur fuer einen neuen Fonds: SEC-Nummer'
        required: false
      fonds_name:
        description: 'Name des Fonds (leer lassen, um ihn zu entfernen)'
        required: false

permissions:
  contents: write
  pages: write
  id-token: write

concurrency:
  group: scout
  cancel-in-progress: false

jobs:
  scout:
    runs-on: ubuntu-latest
    timeout-minutes: 60
    environment:
      name: github-pages
      url: ${{ steps.seite.outputs.page_url }}
    env:
      TZ: Europe/Berlin
      PYTHONUNBUFFERED: '1'
      SEC_KONTAKT: ${{ secrets.SEC_KONTAKT }}
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-python@v7
        with:
          python-version: '3.13'
      - uses: actions/cache@v6
        with:
          path: aktien_scout_daten/cache
          key: scout-${{ github.run_id }}
          restore-keys: scout-
      - name: Fonds aufnehmen oder entfernen
        if: ${{ inputs.fonds_nummer != '' }}
        env:
          NUMMER: ${{ inputs.fonds_nummer }}
          NAME: ${{ inputs.fonds_name }}
        run: |
          if [ -n "$NAME" ]; then python aktien_scout.py fonds-dazu "$NUMMER" "$NAME"
          else python aktien_scout.py fonds-weg "$NUMMER"; fi
      - name: Daten sammeln
        run: python aktien_scout.py --kein-browser
      - name: Daten speichern
        if: always()
        run: |
          git config user.name 'github-actions[bot]'
          git config user.email '41898282+github-actions[bot]@users.noreply.github.com'
          git add -A aktien_scout_daten
          if ! git diff --cached --quiet; then
            git commit -m "Daten vom $(date +%d.%m.%Y)"
            git pull --rebase
            git push
          fi
      - name: Seite bauen
        run: mkdir seite && cp Aktien-Scout.html seite/index.html
      - uses: actions/upload-pages-artifact@v5
        with:
          path: seite
      - id: seite
        uses: actions/deploy-pages@v5
'''
IGNORIEREN = "aktien_scout_daten/cache/\naktien_scout_daten/kontakt.txt\naktien_scout_daten/protokoll.txt\naktien_scout_daten/sicherung/\nAktien-Scout.html\n__pycache__/\n"


def github_ordner():
    """Legt einen Ordner an, der komplett zu GitHub hochgeladen werden kann. Die E-Mail bleibt draussen, denn dort ist alles oeffentlich."""
    ziel = Path(__file__).resolve().parent / "fuer_github"
    if ziel.exists():
        shutil.rmtree(ziel)
    (ziel / ".github" / "workflows").mkdir(parents=True)
    (ziel / ".github" / "workflows" / "taeglich.yml").write_text(ABLAUF, encoding="utf-8", newline="\n")
    (ziel / ".gitignore").write_text(IGNORIEREN, encoding="utf-8", newline="\n")
    shutil.copy(Path(__file__).resolve(), ziel / "aktien_scout.py")
    (ziel / ORDNER.name / "tage").mkdir(parents=True)
    for datei in (JOURNAL, SIGNALE, STAND, FONDSLISTE, NEWS):
        if datei.exists():
            shutil.copy(datei, ziel / ORDNER.name / datei.name)
    for datei in TAGE.glob("*.json"):
        shutil.copy(datei, ziel / ORDNER.name / "tage" / datei.name)
    print("Fertig. Lade alles aus diesem Ordner zu GitHub hoch:", ziel)
    if os.name == "nt":
        os.startfile(ziel)


# ---------------------------------------------------------------- Seite
def pz(x, stellen=1):
    if x is None:
        return "–"
    s = f"{x * 100:+.{stellen}f}"
    return ("0,0" if stellen == 1 else "0") + " %" if float(s) == 0 else s.replace(".", ",").replace("-", "−") + " %"


def pp(a, b):
    """Abstand zum Markt in Prozentpunkten, mit Farbe und Vorzeichen."""
    if a is None or b is None:
        return "–"
    d = round((a - b) * 100, 1)
    art = "gut" if d > 0 else "schlecht" if d < 0 else ""
    return f'<span class="{art}">' + f"{d:+.1f}".replace(".", ",").replace("-", "−").replace("+0,0", "0,0") + " Punkte</span>"


def usd(x):
    if x >= 1e9:
        return f"{x / 1e9:.1f}".replace(".", ",") + " Mrd. $"
    return f"{x / 1e6:.1f}".replace(".", ",") + " Mio. $" if x >= 1e6 else f"{x:,.0f} $".replace(",", ".")


def tag_de(t):
    return f"{t[8:10]}.{t[5:7]}.{t[:4]}" if t else "–"


def tabelle(kopf, zeilen, rechts=()):
    if not zeilen:
        return "<p>Noch nichts dabei.</p>"
    art = lambda i: ' class="z"' if i in rechts else ""
    k = "".join(f"<th{art(i)}>{h}</th>" for i, h in enumerate(kopf))
    z = "".join("<tr>" + "".join(f"<td{art(i)}>{c}</td>" for i, c in enumerate(r)) + "</tr>" for r in zeilen)
    return f'<div class="t"><table><tr>{k}</tr>{z}</table></div>'


VORLAGE = r'''<!DOCTYPE html>
<html lang="de">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex">
<title>Aktien-Scout</title>
<style>
:root{color-scheme:light;--g:#f4f5f7;--k:#fff;--t:#191919;--l:#5f6368;--r:#e2e4e8;--n:#8a8f98;--link:#1757ac;--gut:#006c10;--schlecht:#b3261e;
--spy:#191919;--welt:#8a8f98;--insider:#257de0;--fonds:#f47230;--aktivisten:#00b894;--trend:#6a4ce2;--dual:#ee7fac;--branchen:#008a17;--einzel:#257de0}
@media(prefers-color-scheme:dark){:root{color-scheme:dark;--g:#101113;--k:#191919;--t:#efefef;--l:#a3a6ab;--r:#303236;--n:#85898f;--link:#84b9f3;--gut:#5fce70;--schlecht:#ff8a80;
--spy:#efefef;--welt:#85898f;--insider:#338ced;--fonds:#e76624;--aktivisten:#00a888;--trend:#9887ef;--dual:#e24d8b;--branchen:#0aac23;--einzel:#338ced}}
*{box-sizing:border-box}
body{margin:0;background:var(--g);color:var(--t);font:16px/1.5 system-ui,"Segoe UI",sans-serif}
main{max-width:1160px;margin:auto;padding:32px 20px 60px}
h1{font-size:30px;line-height:1.2;margin:0 0 6px;letter-spacing:-.01em;text-wrap:balance}
h2{font-size:20px;margin:0 0 4px}
h3{font-size:16px;margin:20px 0 4px}
p{margin:4px 0 12px;color:var(--l);max-width:78ch}
section{background:var(--k);border:1px solid var(--r);border-radius:10px;padding:20px 22px;margin-top:18px}
.zeit{height:6px;border-radius:3px;background:var(--r);margin:14px 0 6px;max-width:420px}
.zeit i{display:block;height:100%;border-radius:3px;background:var(--t)}
.warn{border-left:3px solid var(--schlecht);padding-left:12px;color:var(--t)}
.t{overflow-x:auto}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{text-align:left;vertical-align:top;padding:8px 16px 8px 0;border-bottom:1px solid var(--r)}
th{color:var(--l);font-weight:600;white-space:nowrap}
td{font-variant-numeric:tabular-nums}
.z,td:first-child{white-space:nowrap}.z{text-align:right}
.gut{color:var(--gut)}.schlecht{color:var(--schlecht)}
a{color:var(--link)}
.s{display:inline-block;width:18px;height:3px;border-radius:2px;vertical-align:middle;margin-right:8px}
details{margin-top:12px}summary{cursor:pointer;color:var(--link);min-height:28px}
.leiste{display:flex;flex-wrap:wrap;gap:6px 8px;align-items:center;margin:10px 0 6px}
button,select{font:inherit;font-size:14px;color:var(--t);background:var(--k);border:1px solid var(--r);border-radius:6px;padding:5px 11px;min-height:34px;max-width:100%}
button{cursor:pointer}
button:hover,select:hover{border-color:var(--n)}
button:focus-visible,select:focus-visible,.graph:focus-visible,summary:focus-visible{outline:2px solid var(--link);outline-offset:2px}
.wahl button[aria-pressed=true]{border-color:var(--t);font-weight:600}
.legende button[aria-pressed=false]{color:var(--n);text-decoration:line-through}
.legende button[aria-pressed=false] .s{opacity:.3}
.graph{position:relative;border-radius:6px}
.graph svg{display:block;width:100%;overflow:visible}
.graph text{font-size:12px;fill:var(--l)}
.graph text.ende{fill:var(--t);font-size:13px}
.tipp{position:absolute;pointer-events:none;background:var(--k);border:1px solid var(--n);border-radius:8px;padding:8px 11px;font-size:13px;white-space:nowrap;box-shadow:0 4px 14px rgba(0,0,0,.14);z-index:2}
.tipp div{display:flex;align-items:center;gap:0}.tipp b{font-variant-numeric:tabular-nums;margin-right:8px}.tipp span:last-child{color:var(--l)}
.leer{border:1px dashed var(--n);border-radius:8px;padding:20px;color:var(--t);max-width:none}
.tabs{display:flex;flex-wrap:wrap;gap:4px;margin-top:20px;border-bottom:1px solid var(--r)}
.tabs button{border:0;background:none;border-radius:6px 6px 0 0;padding:9px 14px;color:var(--l);border-bottom:2px solid transparent;margin-bottom:-1px}
.tabs button[aria-selected=true]{color:var(--t);font-weight:600;border-bottom-color:var(--t)}
.neu{display:inline-block;background:var(--t);color:var(--k);border-radius:9px;padding:0 7px;font-size:12px;font-weight:600;line-height:18px}
.wahl{display:inline-flex;flex-wrap:wrap;gap:8px}
.meldung{padding:12px 0;border-bottom:1px solid var(--r)}.meldung p{margin:2px 0;color:var(--t);max-width:85ch}
.meldung small{color:var(--l);font-size:13px}.meldung small a{margin-left:12px;white-space:nowrap}
footer{margin-top:22px;font-size:14px;color:var(--l)}
</style>
</head>
<body><main>
__INHALT__
</main>
<script id="daten" type="application/json">__DATEN__</script>
<script>
"use strict";
const D = JSON.parse(document.getElementById("daten").textContent);
const SVG = "http://www.w3.org/2000/svg";
const NAMEN = D.namen;
const geld = w => Math.round(w).toLocaleString("de-DE") + " $";
const proz = w => (w >= 0 ? "+" : "\u2212") + Math.abs(w * 100).toLocaleString("de-DE", {minimumFractionDigits: 1, maximumFractionDigits: 1}) + " %";
const datum = t => t.length === 7 ? t.slice(5) + "/" + t.slice(0, 4) : t.slice(8) + "." + t.slice(5, 7) + "." + t.slice(0, 4);
const MON = ["Jan", "Feb", "Mär", "Apr", "Mai", "Jun", "Jul", "Aug", "Sep", "Okt", "Nov", "Dez"];

function el(art, attr, eltern, text) {
  const e = art.startsWith("s:") ? document.createElementNS(SVG, art.slice(2)) : document.createElement(art);
  for (const k in attr || {}) e.setAttribute(k, attr[k]);
  if (text !== undefined) e.textContent = text;
  if (eltern) eltern.appendChild(e);
  return e;
}

/* Alle Linien eines Ausschnitts starten bei 10.000, sonst waere der Vergleich schief. */
function ausschnitt(tage, linien, ab) {
  const i = Math.max(0, tage.findIndex(t => t >= ab));
  return {tage: tage.slice(i), linien: linien.map(l => {
    const w = l.werte.slice(i);
    return {...l, werte: w[0] ? w.map(x => x == null ? null : x / w[0] * D.startgeld) : null};
  }).filter(l => l.werte)};
}

function graph(ziel, hole, opt = {}) {
  const aus = new Set(), rahmen = document.getElementById(ziel);
  const legende = el("div", {class: "leiste legende", role: "group", "aria-label": "Linien ein- und ausblenden"}, rahmen);
  const feld = el("div", {class: "graph", tabindex: 0, role: "group", "aria-label": opt.titel + ". Mit den Pfeiltasten durch die Tage gehen."}, rahmen);
  let stand, stelle = null, tipp, faden;

  function zeichne() {
    stand = hole();
    if (!feld.clientWidth) return;                      /* auf einem verdeckten Reiter, wird beim Oeffnen gezeichnet */
    const {tage} = stand, linien = stand.linien.filter(l => !aus.has(l.id));
    legende.textContent = "";
    for (const l of stand.linien) {
      const b = el("button", {type: "button", "aria-pressed": !aus.has(l.id)}, legende);
      el("span", {class: "s", style: `background:var(--${l.farbe || l.id})`}, b);
      b.append(l.name);
      b.onclick = () => { aus.has(l.id) ? aus.delete(l.id) : aus.add(l.id); zeichne(); legende.children[stand.linien.indexOf(l)]?.focus(); };
    }
    feld.textContent = ""; tipp = faden = null;
    const breite = feld.clientWidth || 800, schmal = breite < 620, hoehe = schmal ? 280 : 380;
    if (!tage.length) return;
    const rand = {o: 14, u: 28, l: 66, r: schmal ? 12 : 172};
    const svg = el("s:svg", {viewBox: `0 0 ${breite} ${hoehe}`, height: hoehe, "aria-hidden": "true"}, feld);
    const werte = linien.flatMap(l => l.werte.filter(w => w != null));
    if (!werte.length) return;
    let u = opt.null ? 0 : Math.min(...werte), o = Math.max(...werte);
    if (o - u < D.startgeld * .01) { u -= D.startgeld * .01; o += D.startgeld * .01; }
    const roh = (o - u) / 5, zehner = 10 ** Math.floor(Math.log10(roh));
    const schritt = [1, 2, 5, 10].map(f => f * zehner).find(s => s >= roh);
    u = Math.floor(u / schritt) * schritt; o = Math.ceil(o / schritt) * schritt;
    const x = i => rand.l + (breite - rand.l - rand.r) * (tage.length > 1 ? i / (tage.length - 1) : 0);
    const y = w => rand.o + (hoehe - rand.o - rand.u) * (1 - (w - u) / (o - u));
    for (let w = u; w <= o + schritt / 2; w += schritt) {
      el("s:line", {x1: rand.l, x2: breite - rand.r, y1: y(w), y2: y(w), stroke: "var(--r)"}, svg);
      el("s:text", {x: rand.l - 10, y: y(w) + 4, "text-anchor": "end"}, svg, geld(w));
    }
    achse(svg, tage, x, hoehe, schmal);
    if (opt.marke) {
      const i = tage.findIndex(t => t > opt.marke);
      if (i > 0) {
        el("s:line", {x1: x(i), x2: x(i), y1: rand.o, y2: hoehe - rand.u, stroke: "var(--l)", "stroke-width": 1.5, "stroke-dasharray": "6 4"}, svg);
        el("s:text", {x: x(i) - 6, y: rand.o + 10, "text-anchor": "end"}, svg, "Teststart");
      }
    }
    for (const l of linien) {
      let d = "", an = false;
      l.werte.forEach((w, i) => { if (w == null) { an = false; return; } d += (an ? "L" : "M") + x(i).toFixed(1) + " " + y(w).toFixed(1); an = true; });
      el("s:path", {d, fill: "none", stroke: `var(--${l.farbe || l.id})`, "stroke-width": 2, "stroke-linejoin": "round", "stroke-linecap": "round"}, svg);
    }
    const enden = linien.map(l => ({l, w: l.werte.at(-1)})).filter(e => e.w != null).map(e => ({...e, y: y(e.w), ty: y(e.w)})).sort((a, b) => a.y - b.y);
    for (const e of enden) el("s:circle", {cx: x(tage.length - 1), cy: e.y, r: 4, fill: `var(--${e.l.farbe || e.l.id})`, stroke: "var(--k)", "stroke-width": 2}, svg);
    if (!schmal) {
      const platz = 18;
      for (let i = 1; i < enden.length; i++) enden[i].ty = Math.max(enden[i].ty, enden[i - 1].ty + platz);
      const zuviel = enden.length ? enden.at(-1).ty - (hoehe - rand.u) : 0;
      if (zuviel > 0) { enden.at(-1).ty -= zuviel; for (let i = enden.length - 2; i >= 0; i--) enden[i].ty = Math.min(enden[i].ty, enden[i + 1].ty - platz); }
      const xe = x(tage.length - 1);
      for (const e of enden) {
        el("s:path", {d: `M${xe + 6} ${e.y}L${xe + 16} ${e.ty}`, stroke: "var(--n)", fill: "none"}, svg);
        el("s:text", {x: xe + 20, y: e.ty + 4, class: "ende"}, svg, e.l.name);
      }
    }
    faden = el("s:line", {y1: rand.o, y2: hoehe - rand.u, stroke: "var(--n)", visibility: "hidden"}, svg);
    tipp = el("div", {class: "tipp", hidden: ""}, feld);
    feld.zeige = i => {
      stelle = i = Math.max(0, Math.min(tage.length - 1, i));
      faden.setAttribute("x1", x(i)); faden.setAttribute("x2", x(i)); faden.setAttribute("visibility", "visible");
      tipp.textContent = ""; tipp.hidden = false;
      el("div", {}, tipp, datum(tage[i]));
      linien.filter(l => l.werte[i] != null).sort((a, b) => b.werte[i] - a.werte[i]).forEach(l => {
        const z = el("div", {}, tipp);
        el("span", {class: "s", style: `background:var(--${l.farbe || l.id})`}, z);
        el("b", {}, z, geld(l.werte[i]) + "  " + proz(l.werte[i] / D.startgeld - 1));
        el("span", {}, z, l.name);
      });
      const links = x(i) + 14 + tipp.offsetWidth > breite ? x(i) - 14 - tipp.offsetWidth : x(i) + 14;
      tipp.style.left = Math.max(0, links) + "px"; tipp.style.top = rand.o + "px";
    };
    feld.weg = () => { stelle = null; tipp.hidden = true; faden.setAttribute("visibility", "hidden"); };
    feld.finde = px => Math.round((px - rand.l) / (breite - rand.l - rand.r) * (tage.length - 1));
  }
  feld.addEventListener("pointermove", e => feld.zeige?.(feld.finde(e.clientX - feld.getBoundingClientRect().left)));
  feld.addEventListener("pointerdown", e => feld.zeige?.(feld.finde(e.clientX - feld.getBoundingClientRect().left)));
  feld.addEventListener("pointerleave", () => feld.weg?.());
  feld.addEventListener("blur", () => feld.weg?.());
  feld.addEventListener("keydown", e => {
    const s = {ArrowLeft: -1, ArrowRight: 1}[e.key];
    if (s) { e.preventDefault(); feld.zeige?.(stelle == null ? stand.tage.length - 1 : stelle + s); }
  });
  let alt = 0;
  new ResizeObserver(() => { if (feld.clientWidth !== alt) { alt = feld.clientWidth; if (alt) zeichne(); } }).observe(feld);
  return zeichne;
}

function achse(svg, tage, x, hoehe, schmal) {
  const text = (i, t) => el("s:text", {x: x(i), y: hoehe - 8, "text-anchor": i === 0 ? "start" : "middle"}, svg, t);
  const jahre = +tage.at(-1).slice(0, 4) - +tage[0].slice(0, 4), platz = schmal ? 62 : 76;
  let letzte = -1e9;
  if (tage.length < 25) {
    tage.forEach((t, i) => { if (x(i) - letzte >= platz) { text(i, t.slice(8) + "." + t.slice(5, 7) + "."); letzte = x(i); } });
    return;
  }
  tage.forEach((t, i) => {
    if (i === 0) return;
    const neu = jahre > 3 ? t.slice(0, 4) !== tage[i - 1].slice(0, 4) : t.slice(0, 7) !== tage[i - 1].slice(0, 7);
    if (!neu || x(i) - letzte < platz) return;
    text(i, jahre > 3 ? t.slice(0, 4) : MON[+t.slice(5, 7) - 1] + " " + t.slice(2, 4)); letzte = x(i);
  });
}

/* Zeitraum-Knoepfe: eine Zeile, gilt fuer alle Graphen darunter */
function wahl(ziel, optionen, bei) {
  const z = document.getElementById(ziel);
  if (!z) return;
  optionen.forEach(([text, wert], i) => {
    const b = el("button", {type: "button", "aria-pressed": i === 0}, z, text);
    b.onclick = () => { z.querySelectorAll("button").forEach(k => k.setAttribute("aria-pressed", k === b)); bei(wert); };
  });
}

function wertetabelle(ziel, tage, linien) {
  const d = document.getElementById(ziel);
  if (!d) return;
  d.addEventListener("toggle", () => {
    if (!d.open || d.querySelector("table")) return;
    const t = el("table", {}, el("div", {class: "t"}, d)), k = el("tr", {}, t);
    el("th", {}, k, "Datum"); linien.forEach(l => el("th", {class: "z"}, k, l.name));
    for (let i = tage.length - 1; i >= 0; i--) {
      const r = el("tr", {}, t); el("td", {}, r, datum(tage[i]));
      linien.forEach(l => el("td", {class: "z"}, r, l.werte[i] == null ? "–" : geld(l.werte[i])));
    }
  });
}

const reihe = (quelle, ids) => ids.filter(i => quelle[i]).map(i => ({id: i, name: NAMEN[i], werte: quelle[i]}));

if (D.test.tage.length > 1) {
  let ab = "";
  const {tage, linien} = D.test;
  const a = graph("g-kopieren", () => ausschnitt(tage, reihe(linien, ["insider", "fonds", "aktivisten", "spy", "welt"]), ab), {titel: "Kopier-Depots gegen S&P 500 und MSCI World"});
  const b = graph("g-strategien", () => ausschnitt(tage, reihe(linien, ["trend", "dual", "branchen", "spy", "welt"]), ab), {titel: "Handelsstrategien gegen S&P 500 und MSCI World"});
  const vor = n => { const d = new Date(tage.at(-1) + "T12:00:00Z"); d.setUTCDate(d.getUTCDate() - n); return d.toISOString().slice(0, 10); };
  wahl("w-test", [["Seit Teststart", ""], ["3 Monate", vor(91)], ["1 Monat", vor(30)], ["1 Woche", vor(7)]].filter(([, t]) => !t || t > tage[0]), t => { ab = t; a(); b(); });
  wertetabelle("t-test", tage, reihe(linien, Object.keys(NAMEN)));
}
if (D.fonds.length) {
  let nr = 0;
  const s = document.getElementById("w-fonds");
  D.fonds.forEach((f, i) => el("option", {value: i}, s, f.name));
  const z = graph("g-fonds", () => {
    const f = D.fonds[nr], i = D.vorlauf.tage.length - f.werte.length;
    return ausschnitt(D.vorlauf.tage.slice(i), [{id: "einzel", name: f.name.replace(/ \(.*/, ""), werte: f.werte}, ...reihe({spy: D.vorlauf.spy.slice(i), welt: D.vorlauf.welt.slice(i)}, ["spy", "welt"])], "");
  }, {titel: "Nachgebauter Fonds gegen S&P 500 und MSCI World", marke: D.start});
  s.onchange = () => { nr = +s.value; z(); };
}
if (D.rueck) {
  let ab = "";
  const {monate, linien} = D.rueck;
  const z = graph("g-rueck", () => ausschnitt(monate, reihe(linien, ["trend", "dual", "branchen", "spy", "welt"]), ab), {titel: "Rückblick der Strategien", null: true});
  const w = linien.welt.findIndex(x => x != null), k = [["Seit " + monate[0].slice(0, 4), ""]];
  if (w > 0) k.push(["Seit " + monate[w].slice(0, 4) + ", mit MSCI World", monate[w]]);
  wahl("w-rueck", k, t => { ab = t; z(); });
}
/* Reiter */
const knoepfe = [...document.querySelectorAll(".tabs button")];
function reiter(k, merken) {
  knoepfe.forEach(b => { const an = b.id === "k-" + k; b.setAttribute("aria-selected", an); b.tabIndex = an ? 0 : -1; document.getElementById("r-" + b.id.slice(2)).hidden = !an; });
  if (merken) history.replaceState(null, "", "#" + k);
}
knoepfe.forEach((b, i) => {
  b.onclick = () => reiter(b.id.slice(2), true);
  b.onkeydown = e => { const s = {ArrowLeft: -1, ArrowRight: 1}[e.key]; if (s) { const n = knoepfe[(i + s + knoepfe.length) % knoepfe.length]; n.focus(); n.click(); } };
});
reiter(knoepfe.some(b => "#k-" + location.hash.slice(1) === "#" + b.id) ? location.hash.slice(1) : "uebersicht");

const tabelle = (ziel, kopf, zeilen, rechts = []) => {
  const t = el("table", {}, el("div", {class: "t"}, ziel)), k = el("tr", {}, t);
  kopf.forEach((h, i) => el("th", rechts.includes(i) ? {class: "z"} : {}, k, h));
  zeilen.forEach(z => { const r = el("tr", {}, t); z.forEach((c, i) => {
    const d = el("td", rechts.includes(i) ? {class: "z"} : {}, r);
    if (c && c.farbe) { el("span", {class: "s", style: `background:var(--${c.farbe})`}, d); d.append(c.text); }
    else if (c && c.zahl !== undefined) { d.textContent = c.zahl == null ? "–" : c.punkte ? proz(c.zahl).replace("%", "Punkte") : proz(c.zahl); if (c.bunt && c.zahl) d.classList.add(c.zahl > 0 ? "gut" : "schlecht"); }
    else d.textContent = c;
  }); });
};

/* Gespeicherte Tage */
if (D.archiv.length) {
  const A = D.archiv, von = document.getElementById("t-von"), bis = document.getElementById("t-bis"), tag = document.getElementById("t-tag");
  A.forEach((a, i) => [von, bis, tag].forEach(s => el("option", {value: i}, s, datum(a.tag))));
  bis.value = tag.value = A.length - 1; von.value = 0;
  let ids = ["insider", "fonds", "aktivisten", "spy", "welt"];
  const wert = (a, id) => a.depots[id]?.wert ?? null;
  const teil = () => A.slice(+von.value, +bis.value + 1).filter(a => wert(a, "spy") != null);
  const z = graph("g-tage", () => { const t = teil(); return t.length ? ausschnitt(t.map(a => a.tag), ids.map(id => ({id, name: NAMEN[id], werte: t.map(a => wert(a, id))})), "") : {tage: [], linien: []}; }, {titel: "Gespeicherte Depotwerte im gewählten Zeitraum"});
  const neu = () => {
    const t = teil(), s = document.getElementById("t-summe"), da = t.length > 1;
    document.getElementById("g-tage").hidden = !da; document.getElementById("t-leer").hidden = da; s.textContent = "";
    if (da) z();
    const plus = id => { const w = t.map(a => wert(a, id)).filter(x => x != null); return w.length > 1 ? w.at(-1) / w[0] - 1 : null; }, markt = da ? plus("spy") : null;
    tabelle(s, ["Depot", "Am Anfang", "Am Ende", "Veränderung", "Gegen S&P 500"], Object.keys(NAMEN).map(id => ({id, p: plus(id)})).sort((a, b) => (b.p ?? -9) - (a.p ?? -9)).map(({id, p}) => [
      {farbe: id, text: NAMEN[id]}, ...[t[0], t.at(-1)].map(a => a && wert(a, id) != null ? geld(wert(a, id)) : "–"), {zahl: p}, id === "spy" || p == null ? "–" : {zahl: p - markt, bunt: true, punkte: true}]), [1, 2, 3, 4]);
  };
  von.onchange = () => { if (+von.value > +bis.value) bis.value = von.value; neu(); };
  bis.onchange = () => { if (+von.value > +bis.value) von.value = bis.value; neu(); };
  wahl("t-gruppe", [["Kopieren", ["insider", "fonds", "aktivisten", "spy", "welt"]], ["Strategien", ["trend", "dual", "branchen", "spy", "welt"]]], g => { ids = g; neu(); });
  const zeige = () => {
    const i = +tag.value, a = A[i], v = A[i - 1], d = document.getElementById("t-detail");
    d.textContent = "";
    el("p", {}, d, `Gespeichert um ${a.zeit} Uhr mit Kursen bis ${datum(a.kurse_bis)}.`);
    tabelle(d, ["Depot", "Wert", "Seit dem Tag davor", "Steckte drin"], Object.keys(NAMEN).filter(id => a.depots[id]).map(id => {
      const w = wert(a, id), vw = v ? wert(v, id) : null, n = a.depots[id].aktien.map(t => D.klarnamen[t] || t);
      return [{farbe: id, text: NAMEN[id]}, w == null ? "–" : geld(w), {zahl: w != null && vw ? w / vw - 1 : null, bunt: true}, n.slice(0, 8).join(", ") + (n.length > 8 ? ` und ${n.length - 8} weitere` : "")];
    }), [1, 2]);
    el("h3", {}, d, "Neu gekauft");
    a.kaeufe.length ? tabelle(d, ["Depot", "Aktie", "Firma"], a.kaeufe.map(k => [NAMEN[k.quelle], k.ticker, k.firma])) : el("p", {}, d, "Nichts Neues an diesem Tag.");
    el("h3", {}, d, "News an diesem Tag");
    a.news.length ? tabelle(d, ["Art", "Aktie", "Firma", "Warum"], a.news.map(n => [n.art, n.ticker || "–", n.firma, n.text])) : el("p", {}, d, "Nichts Neues an diesem Tag.");
  };
  tag.onchange = zeige; neu(); zeige();
}

/* News */
{
  const ziel = document.getElementById("n-liste"), arten = [...new Set(D.news.map(n => n.art))];
  let art = "", alle = false;
  const zeige = () => {
    ziel.textContent = "";
    const l = D.news.filter(n => !art || n.art === art);
    if (!l.length) el("p", {}, ziel, "Noch keine Einträge.");
    l.slice(0, alle ? 250 : 25).forEach(n => {
      const m = el("div", {class: "meldung"}, ziel), k = el("div", {}, m);
      el("b", {}, k, (n.ticker ? n.ticker + " · " : "") + n.firma + " ");
      if (n.gefunden === D.heute) el("span", {class: "neu"}, k, "neu");
      el("p", {}, m, n.text);
      const s = el("small", {}, m, `${n.art} · ${datum(n.tag)}`);
      if (/^https:\/\/www\.sec\.gov\//.test(n.link)) el("a", {href: n.link, target: "_blank", rel: "noopener"}, s, "Quelle");
      el("a", {href: "https://news.google.com/search?hl=de&gl=DE&ceid=DE:de&q=" + encodeURIComponent('"' + n.firma.replace(/,? (Inc|Corp|Ltd|PLC|PBC|N\.V|Co)\b\.?.*$/i, "") + '" Aktie'), target: "_blank", rel: "noopener"}, s, "Nachrichten suchen");
    });
    if (!alle && l.length > 25) { const b = el("button", {type: "button", style: "margin-top:14px"}, ziel, `Alle ${l.length} anzeigen`); b.onclick = () => { alle = true; zeige(); }; }
  };
  wahl("w-news", [["Alle", ""], ...arten.map(a => [a, a])], a => { art = a; alle = false; zeige(); });
  zeige();
}
if (D.ipo.length) {
  let nr = 0;
  const s = document.getElementById("w-ipo");
  D.ipo.forEach((x, i) => el("option", {value: i}, s, x.ticker + " · " + x.firma));
  const z = graph("g-ipo", () => ausschnitt(D.ipo[nr].tage, [{id: "einzel", name: D.ipo[nr].ticker, werte: D.ipo[nr].werte}, {id: "spy", name: NAMEN.spy, werte: D.ipo[nr].spy}], ""), {titel: "Aktie nach dem Börsengang gegen den S&P 500"});
  s.onchange = () => { nr = +s.value; z(); };
}
/* Offen gelassener Tab holt sich die neue Fassung, sobald man zurueckkommt. */
const geladen = Date.now();
document.addEventListener("visibilitychange", () => { if (!document.hidden && Date.now() - geladen > 6 * 36e5) location.reload(); });
</script></body></html>
'''


def seite_schreiben(stand, w, ipo):
    e = html.escape
    daten = lambda name: stand.get(name, {}).get("daten")
    meldung = lambda z: f'<a href="{e(z["link"])}" target="_blank" rel="noopener">Meldung</a>' if z["link"].startswith("https://www.sec.gov/") else ""
    strich = lambda n: f'<span class="s" style="background:var(--{n})"></span>'
    aus, tage, reiter = [], w["tage"], []

    def inhalt(z):
        """Was im Depot steckt. Der S&P-500-Anteil bei Insidern und Aktivisten ist nur der Rest und steht hinten."""
        namen = [KLARNAMEN.get(t, t) for t in z["aktien"] if t != "SPY" or len(z["aktien"]) == 1]
        text = ", ".join(namen[:8]) + (f" und {len(namen) - 8} weitere" if len(namen) > 8 else "")
        return e(text + (", Rest S&P 500" if "SPY" in z["aktien"] and len(z["aktien"]) > 1 else ""))


    def neuer_reiter(kennung, titel):
        """Alles Folgende landet auf diesem Reiter."""
        aus.append(("</div>" if reiter else "") + f'<div class="reiter" id="r-{kennung}" role="tabpanel" aria-labelledby="k-{kennung}"{" hidden" if reiter else ""}>')
        reiter.append((kennung, titel))

    abschnitt = lambda titel, inhalt: aus.append(f"<section><h2>{titel}</h2>{inhalt}</section>")
    alter = (dt.date.today() - dt.date.fromisoformat(w["start"])).days
    laeuft = len(tage) > 1

    # Kopf
    rang = {z["id"]: z for z in w["rang"]}
    if laeuft:
        beste = max((z for z in w["rang"] if z["id"] not in ETF and z["rendite"] is not None), key=lambda z: z["rendite"], default=None)
        kopf = f"Der S&amp;P 500 steht bei {pz(rang['spy']['rendite'])}"
        if beste:
            kopf = f"Unser bestes Depot: {e(beste['name'])} mit {pz(beste['rendite'])}. Der S&amp;P 500 steht bei {pz(rang['spy']['rendite'])}"
    else:
        kopf = "Der Test ist startklar"
    aus.append(f'<h1>{kopf}</h1><div class="zeit"><i style="width:{min(100, max(1, alter / TESTDAUER * 100)):.1f}%"></i></div>'
               f'<p>Tag {min(alter, TESTDAUER)} von {TESTDAUER}, Ende am {tag_de(plus(w["start"], TESTDAUER))}. '
               f'Kurse bis {tag_de(w["vorlauf"]["tage"][-1])}, aktualisiert am {dt.datetime.now():%d.%m.%Y um %H:%M} Uhr.</p>')
    teilnamen = {"insider": "Insider", "fonds": "Fonds", "aktivisten": "Aktivisten", "strategien": "Strategien", "news": "News"}
    for name, titel in teilnamen.items():
        s = stand.get(name, {})
        if s.get("fehler"):
            alt = f" Du siehst den Stand vom {s['zeit']}." if s.get("daten") else ""
            aus.append(f'<p class="warn">{titel} ließ sich zuletzt nicht aktualisieren: {e(s["fehler"])}.{alt}</p>')

    aus.append("__REITER__")
    neuer_reiter("uebersicht", "Übersicht")
    # Test
    erklaerung = (f"Jedes Depot startet mit {usd(STARTGELD)} Spielgeld. Jeder Kauf und Verkauf kostet {str(KOSTEN_SEITE * 100).replace('.', ',')} %, "
                  "Dividenden sind eingerechnet, Steuern nicht.")
    if laeuft:
        abschnitt("Stand der Depots", f"<p>{erklaerung}</p>" + tabelle(
            ["Depot", "Wert", "Seit Start", "Gegen S&amp;P 500", "Größter Rückgang", "Steckt gerade drin"],
            [[strich(z["id"]) + e(z["name"]), usd(z["wert"]) if z["wert"] is not None else "–", pz(z["rendite"]),
              "–" if z["id"] == "spy" else pp(z["rendite"], z["markt"]), pz(z["tief"]),
              inhalt(z)]
             for z in sorted(w["rang"], key=lambda z: -(z["rendite"] if z["rendite"] is not None else -9))], (1, 2, 3, 4)))
        aus.append('<div class="leiste wahl" id="w-test" role="group" aria-label="Zeitraum" style="margin-top:22px"></div>')
        abschnitt("Kopieren: Insider, Fonds, Aktivisten", '<div id="g-kopieren"></div>')
        abschnitt("Nachgebaute Handelsstrategien", '<div id="g-strategien"></div><details id="t-test"><summary>Alle Werte als Tabelle</summary></details>')
    else:
        erster = f"Gekauft wurde zum Schlusskurs am {tag_de(tage[0])}. Ab dem nächsten Börsentag siehst du hier Linien." if tage else \
            "Gekauft wird zum Schlusskurs des nächsten Börsentags. Einen Börsentag später siehst du hier die ersten Linien."
        abschnitt("Unsere Depots gegen S&amp;P 500 und MSCI World", f'<p>{erklaerung}</p><p class="leer">{erster}</p>' + tabelle(
            ["Depot", "Wird gekauft"], [[strich(z["id"]) + e(z["name"]), inhalt(z)] for z in w["rang"]]))

    # Gespeicherte Tage
    archiv = [lesen(d, {}) for d in sorted(TAGE.glob("*.json"))]
    neuer_reiter("tage", "Tage")
    abschnitt("Gespeicherte Tage", f"<p>Jeden Tag wird festgehalten, was die Depots wert waren, was gekauft wurde und was in den News stand. Bisher gespeichert: {len(archiv)} {'Tag' if len(archiv) == 1 else 'Tage'}.</p>"
              '<div class="leiste"><label for="t-von">Von</label><select id="t-von"></select><label for="t-bis">bis</label><select id="t-bis"></select>'
              '<span class="wahl" id="t-gruppe" role="group" aria-label="Welche Depots"></span></div>'
              '<div id="g-tage"></div><p class="leer" id="t-leer" hidden>Für einen Graphen braucht es zwei gespeicherte Tage mit Kursen. Die Depots kaufen zum ersten Schlusskurs nach dem Teststart, danach füllt er sich von selbst.</p>'
              '<h3>Ergebnis in diesem Zeitraum</h3><div id="t-summe"></div>')
    abschnitt("Ein Tag im Detail", '<div class="leiste"><label for="t-tag">Tag</label><select id="t-tag"></select></div><div id="t-detail"></div>')

    # News
    meldungen = sorted(lesen(NEWS, []), key=lambda n: (n["gefunden"], n["gross"], n["tag"]), reverse=True)
    heute = dt.date.today().isoformat()
    neue = sum(n["gefunden"] == heute for n in meldungen)
    neuer_reiter("news", "News")
    hinweis = (daten("news") or {}).get("hinweis")
    abschnitt("Was gerade auffällt", (f'<p class="warn">{e(hinweis)}</p>' if hinweis else "")
              + "<p>Große Börsengänge, Übernahmeangebote, Abspaltungen, hohe Insiderkäufe und Aktien, die in mehreren unserer Quellen zugleich auftauchen. "
              "Das sind Hinweise zum Nachlesen. Unsere Depots kaufen danach nichts.</p>"
              '<div class="leiste wahl" id="w-news" role="group" aria-label="Art"></div><div id="n-liste"></div>')
    if ipo:
        abschnitt("Große Börsengänge und was daraus wurde", "<p>Zum Ausgabepreis kommt man als Privatanleger selten zum Zug. Ehrlicher ist deshalb die Rechnung ab dem ersten Schlusskurs.</p>"
                  '<div class="leiste"><label for="w-ipo">Aktie</label><select id="w-ipo"></select></div><div id="g-ipo"></div>'
                  + tabelle(["Aktie", "Firma", "Erster Tag", "Volumen", "Ausgabepreis", "Erster Schluss", "Jetzt", "Ab Ausgabepreis", "Ab erstem Schluss", "Gegen S&amp;P 500"],
                            [[f'<b>{e(x["ticker"])}</b>', e(x["firma"]), tag_de(x["tag"]), usd(x["volumen"])]
                             + [f"{p:.2f} $".replace(".", ",") for p in (x["preis"], x["erster"], x["jetzt"])]
                             + [pz(x["seit_preis"]), pz(x["seit_start"]), pp(x["seit_start"], x["markt"])] for x in ipo], tuple(range(3, 10))))

    neuer_reiter("kaeufe", "Käufe")
    # Kaeufe
    for quelle, titel, regel in (
            ("insider", "Käufe: Insider", f"Freie Käufe an der Börse durch Vorstände und Aufsichtsräte ab {usd(MIN_KAUF_USD)}, "
             "mit mindestens zwei Käufern oder dem Chef bzw. Finanzchef."),
            ("aktivisten", "Käufe: Aktivisten", "Bekannte Aktivisten, die neu mehr als 5 % einer Firma gemeldet haben.")):
        k = [s for s in w["kaeufe"] if s["quelle"] == quelle]
        fertig = [s for s in k if s["rendite"] is not None]
        bilanz = f" Bisher schlagen {sum(s['rendite'] > s['markt'] for s in fertig)} von {len(fertig)} Käufen den S&amp;P 500." if fertig else ""
        liste = tabelle(["Aktie", "Firma", "Gekauft", "Rendite", "S&amp;P 500 in der Zeit", "Unterschied", ""],
                        [[f'<b>{e(s["ticker"])}</b>', e(s["firma"]),
                          "kein Kurs gefunden" if s["ohne"] else tag_de(s["kauf"]) + (" (wieder verkauft)" if s["zu"] else "") if s["kauf"] else "beim nächsten Schlusskurs",
                          pz(s["rendite"]), pz(s["markt"]), pp(s["rendite"], s["markt"]), meldung(s)]
                         for s in sorted(k, key=lambda s: -(s["rendite"] if s["rendite"] is not None else -9))], (3, 4, 5))
        alle = daten(quelle) or []
        rest = [z for z in alle if not z["signal"]][:30]
        if quelle == "insider":
            mehr = tabelle(["Aktie", "Firma", "Gemeldet", "Summe", "Käufer", ""],
                           [[e(z["ticker"]), e(z["firma"]), tag_de(z["datum"]), usd(z["summe"]),
                             e(", ".join(z["personen"][:3])) + (" (alle am selben Tag zum selben Preis)" if z["paket"] else ""), meldung(z)] for z in rest], (3,))
        else:
            mehr = tabelle(["Aktie", "Firma", "Gemeldet", "Wer", "Anteil", "Im Text", ""],
                           [[e(z["ticker"] or "?"), e(z["firma"]), tag_de(z["datum"]), e(z["wer"]), f'{z["anteil"]:.1f} %'.replace(".", ","),
                             e("; ".join(z["absicht"])) or "–", meldung(z)] for z in rest], (4,))
        abschnitt(titel, f"<p>{regel} Jede Aktie wird {HALTEDAUER} Tage gehalten und macht höchstens 10 % des Depots aus, der Rest liegt im S&amp;P 500.{bilanz}</p>{liste}"
                  f"<details><summary>Gefunden, aber nicht gekauft</summary>{mehr}</details>")

    # Fonds
    f = daten("fonds")
    if f:
        fav = tabelle(["Aktie", "Firma", "Fonds", "Anteil im jeweiligen Depot", "Neu dabei", "Aufgestockt"],
                      [[f'<b>{e(z["ticker"] or "?")}</b>', e(z["firma"]), len(z["fonds"]), e(", ".join(f"{n} {g * 100:.0f} %" for n, g in z["fonds"])),
                        e(", ".join(z["neu"])) or "–", e(", ".join(z["mehr"])) or "–"] for z in f["zeilen"]], (2,))
        abschnitt("Käufe: Fonds-Favoriten", f"<p>Aktien, die mindestens {MIN_FONDS} der {len(f['klone'])} Fonds unter ihren zehn größten Positionen haben, alle gleich gewichtet. "
                  f"Bestände vom {tag_de(f['bis'])}. Fonds melden nur vierteljährlich und bis zu 45 Tage später.</p>{fav}")
    neuer_reiter("fonds", "Fonds")
    if w["fonds"]:
        abschnitt("Welcher Fonds läuft gut?", "<p>Jeder Fonds ist mit seinen zehn größten Aktien nachgebaut und wird immer erst nach der Veröffentlichung umgeschichtet. "
                  "Links vom Teststart ist zurückgerechnet, rechts davon läuft der echte Test.</p>"
                  '<div class="leiste"><label for="w-fonds">Fonds</label><select id="w-fonds"></select></div><div id="g-fonds"></div>'
                  "<h3>Alle im Vergleich</h3>" + tabelle(
                      ["Fonds", "Seit Teststart", "Gegen S&amp;P 500", "Zurückgerechnet ab", "Rendite", "Gegen S&amp;P 500", "Größte Positionen"],
                      [[e(z["name"]), pz(z["rendite"]), pp(z["rendite"], z["markt"]), tag_de(z["seit"]), pz(z["zurueck"]), pp(z["zurueck"], z["zurueck_markt"]), e(", ".join(z["top"]))]
                       for z in sorted(w["fonds"], key=lambda z: -(z["zurueck"] if z["zurueck"] is not None else -9))], (1, 2, 4, 5)))

    # Rueckblick
    neuer_reiter("rueckblick", "Rückblick")
    s = daten("strategien")
    if s:
        g = s["grenzen"]
        monat = lambda m: m[5:] + "/" + m[:4]
        abschnitt("Strategien im langen Rückblick", f"<p>So hätten sich {usd(STARTGELD)} entwickelt, nach Handelskosten und vor Steuern.</p>"
                  '<div class="leiste wahl" id="w-rueck" role="group" aria-label="Zeitraum"></div><div id="g-rueck"></div>'
                  "<h3>Nach Steuern</h3><p>Netto pro Jahr heißt nach Handelskosten und vereinfachter deutscher Steuer ohne Freibetrag. Nur wer in beiden Hälften vorne liegt, ist einen Test wert.</p>"
                  + tabelle(["Strategie", "Netto pro Jahr", "Größter Rückgang", f"{monat(g[0])} bis {monat(g[1])}", f"{monat(g[1])} bis {monat(g[2])}", "Wechsel pro Jahr", "Besser als Liegenlassen"],
                            [[e(z["name"]), pz(z["netto"]), pz(z["rueckgang"], 0), pz(z["haelfte1"]), pz(z["haelfte2"]), f'{z["wechsel"]:.1f}'.replace(".", ","),
                              "–" if z["id"] == "spy" else f'in {z["besser"]} von 2 Hälften'] for z in s["zeilen"]], (1, 2, 3, 4, 5)))
    aus.append("</div>")
    aus.append("<footer>Alles in US-Dollar. S&amp;P 500 ist der ETF SPY, MSCI World der ETF URTH. Sechs Monate sind kurz: Ein paar Punkte Unterschied können Zufall sein. Börsengänge und Meldungen von der US-Börsenaufsicht SEC, Kurse von Yahoo Finance. "
               "Nur zur Information, keine Kaufempfehlung.</footer>")
    paket = dict(namen=DEPOTS, startgeld=STARTGELD, start=w["start"], test=dict(tage=tage, linien=w["linien"]),
                 fonds=[dict(name=z["name"], werte=z["werte"]) for z in w["fonds"]], vorlauf=w["vorlauf"],
                 rueck=dict(monate=s["monate"], linien=s["linien"]) if s else None,
                 archiv=archiv, news=meldungen[:250], heute=heute, klarnamen=KLARNAMEN,
                 ipo=[{k: x[k] for k in ("firma", "ticker", "tage", "werte", "spy")} for x in ipo])
    knoepfe = "".join(f'<button type="button" role="tab" id="k-{k}" aria-controls="r-{k}" aria-selected="{"true" if i == 0 else "false"}">{t}'
                      + (f' <span class="neu">{neue}</span>' if k == "news" and neue else "") + "</button>" for i, (k, t) in enumerate(reiter))
    inhalt_html = "\n".join(aus).replace("__REITER__", f'<div class="tabs" role="tablist" aria-label="Bereiche">{knoepfe}</div>')
    SEITE.write_text(VORLAGE.replace("__INHALT__", inhalt_html).replace("__DATEN__", json.dumps(paket, ensure_ascii=False).replace("<", "\\u003c")),
                     encoding="utf-8")


# ---------------------------------------------------------------- Taeglicher Start unter Windows
AUFGABE = "Aktien-Scout"


def aufgabe_befehl(python, skript):
    q = lambda s: "'" + str(s).replace("'", "''") + "'"
    ohne_fenster = Path(python).with_name("pythonw.exe")
    return "; ".join([
        "$ErrorActionPreference = 'Stop'", "$ProgressPreference = 'SilentlyContinue'",
        f"$a = New-ScheduledTaskAction -Execute {q(ohne_fenster if ohne_fenster.exists() else python)} "
        f"-Argument {q(chr(34) + str(skript) + chr(34) + ' --kein-browser')} -WorkingDirectory {q(Path(skript).parent)}",
        "$t = New-ScheduledTaskTrigger -Daily -At '08:00'",
        "$s = New-ScheduledTaskSettingsSet -StartWhenAvailable -AllowStartIfOnBatteries -DontStopIfGoingOnBatteries "
        "-RunOnlyIfNetworkAvailable -ExecutionTimeLimit (New-TimeSpan -Hours 2)",
        f"Register-ScheduledTask -TaskName {q(AUFGABE)} -Action $a -Trigger $t -Settings $s -Force | Out-Null",
        f"(Get-ScheduledTaskInfo -TaskName {q(AUFGABE)}).NextRunTime.ToString('dd.MM.yyyy HH:mm')"])


def powershell(befehl):
    code = base64.b64encode(befehl.encode("utf-16-le")).decode()
    r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-EncodedCommand", code], capture_output=True, text=True, errors="replace")
    if r.returncode:
        raise RuntimeError((r.stderr or r.stdout).strip()[:600])
    return r.stdout.strip()


def automatik(an):
    if os.name != "nt":
        raise RuntimeError("Das geht nur unter Windows")
    if an:
        kontakt()                                       # im Hintergrund kann niemand gefragt werden
        try:
            wann = powershell(aufgabe_befehl(sys.executable, Path(__file__).resolve()))
        except RuntimeError as e:
            raise RuntimeError(f"Windows hat die Aufgabe nicht angelegt. Oeffne PowerShell mit Rechtsklick als Administrator und versuche es noch einmal.\n{e}")
        print("Eingerichtet. Naechster Start:", wann, "Uhr")
        print("Ist der PC dann aus, holt Windows den Start beim naechsten Einschalten nach.")
        print("Skript und Ordner bitte nicht verschieben, sonst diesen Befehl noch einmal ausfuehren.")
    else:
        powershell(f"Unregister-ScheduledTask -TaskName '{AUFGABE}' -Confirm:$false -ErrorAction Stop")
        print("Abgeschaltet. Die gesammelten Daten bleiben erhalten.")


# ---------------------------------------------------------------- Ablauf
def aufraeumen():
    """Alte Zwischenspeicher loeschen und einmal im Monat die gesammelten Daten sichern."""
    grenze = time.time() - 45 * 86400
    for datei in CACHE.glob("f4_*.json"):
        if datei.stat().st_mtime < grenze:
            datei.unlink()
    for datei in (JOURNAL, SIGNALE):
        kopie = ORDNER / "sicherung" / f"{datei.stem}_{dt.date.today():%Y-%m}.json"
        if datei.exists() and not kopie.exists():
            kopie.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(datei, kopie)


def sammeln(namen, tage):
    ablauf = {"insider": lambda: insider(tage or 7), "fonds": fonds,
              "aktivisten": lambda: aktivisten(tage or 30), "strategien": strategien, "news": lambda: news(stand)}
    stand, tag = lesen(STAND, {}), signaltag()
    for name in namen:
        try:
            wert = ablauf[name]()
            journal_ergaenzen(ziele_aus(name, wert, tag), tag)
            stand[name] = dict(zeit=f"{dt.datetime.now():%d.%m.%Y, %H:%M} Uhr", daten=wert)
        except Exception as e:
            print(f"  FEHLER bei {name}: {e}")
            stand[name] = dict(stand.get(name, {}), fehler=str(e))
        schreiben(STAND, stand)
    return stand


def main():
    if sys.stdout is None or sys.stderr is None:        # im Hintergrund gestartet: Ausgaben in eine Datei
        ORDNER.mkdir(parents=True, exist_ok=True)
        sys.stdout = sys.stderr = open(ORDNER / "protokoll.txt", "w", encoding="utf-8", buffering=1)
        print(f"Start {dt.datetime.now():%d.%m.%Y %H:%M}")
    for strom in (sys.stdout, sys.stderr):
        if hasattr(strom, "reconfigure"):
            strom.reconfigure(encoding="utf-8", errors="replace")
    teile = ["insider", "fonds", "aktivisten", "strategien", "news"]
    p = argparse.ArgumentParser(description="Sammelt Aktien-Signale und verfolgt sie mit Spielgeld. Kauft nichts.")
    p.add_argument("was", nargs="?", default="alles", choices=["alles", *teile, "seite", "automatik", "automatik-aus", "fonds-dazu", "fonds-weg", "github"])
    p.add_argument("fonds", nargs="*", help="nur fuer fonds-dazu und fonds-weg: SEC-Nummer und Name")
    p.add_argument("--tage", type=int, help="Zeitraum fuer insider (7) und aktivisten (30)")
    p.add_argument("--kein-browser", action="store_true", help="Seite nicht automatisch oeffnen")
    a = p.parse_args()
    try:
        if a.was.startswith("automatik"):
            return automatik(a.was == "automatik")
        if a.was == "github":
            return github_ordner()
        kontakt()
        if a.was.startswith("fonds-"):
            dazu = a.was == "fonds-dazu"
            if not a.fonds or not a.fonds[0].isdigit() or (dazu and len(a.fonds) < 2):
                p.error('so geht es: fonds-dazu 1167483 "Tiger Global"   oder   fonds-weg 1167483')
            return fonds_aendern(int(a.fonds[0]), " ".join(a.fonds[1:]) if dazu else None)
        stand = sammeln(teile if a.was == "alles" else [] if a.was == "seite" else [a.was], a.tage)
        w = auswerten(stand)
        tag_speichern(w)
        try:
            ipo = ipo_verlauf((stand.get("news", {}).get("daten") or {}).get("ipos", []))
        except Exception as e:
            print("  Boersengaenge uebersprungen:", e)
            ipo = []
        seite_schreiben(stand, w, ipo)
        aufraeumen()
    except KeyboardInterrupt:
        sys.exit("\nAbgebrochen. Bereits Geladenes bleibt gespeichert.")
    except Exception as e:
        sys.exit(f"FEHLER: {e}")
    print("\nFertig:", SEITE)
    if not a.kein_browser:
        webbrowser.open(SEITE.as_uri())


if __name__ == "__main__":
    main()
