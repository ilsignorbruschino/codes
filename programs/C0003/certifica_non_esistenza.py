#!/usr/bin/env python3
"""
Certificato della non esistenza di codici di Lehmer (Definizione 2.4 di arXiv:2509.20981): ogni
risposta UNSAT di conferma_non_esistenza.py viene rifatta con una prova, e la prova viene
controllata da programmi indipendenti dal solutore.

conferma_non_esistenza.py prova, livello per livello, tutti i codici di W(<=2) con L(s_i) = e_i
(i "cubi") e nel suo file di stato registra il livello K in cui ognuno smette di estendersi. Per
ogni cubo questo programma:
  1. scrive la CNF del cubo su W(<=K) con la funzione cnf() di conferma_non_esistenza.py,
     importata senza modifiche, e sposta prima della riga "p cnf" la riga di commento che
     riempie l'intestazione (vedi commento_in_testa);
  2. la fa risolvere a kissat, che deve rispondere UNSAT e scrivere una prova DRAT;
  3. fa controllare la prova DRAT a drat-trim, che ne ricava una prova LRAT;
  4. fa controllare la prova LRAT a cake_lpr, un controllore formalmente verificato (CakeML).
Registra l'impronta sha256 della CNF e delle prove, le dimensioni, i tempi e la memoria.

Perche' basta. Se il gruppo avesse un codice di Lehmer, la sua restrizione a W(<=K), con le
coordinate permutate in modo che L(s_i) = e_i, soddisferebbe (a)-(c) e su W(<=2) coinciderebbe
con uno dei cubi: la CNF di quel cubo sarebbe soddisfacibile a ogni livello K con
3 <= K <= l(w0). Quindi, se per ogni cubo la CNF di uno di questi livelli e' insoddisfacibile, il
gruppo non ha codici di Lehmer. Il livello letto dallo stato e' solo un'indicazione, ma deve essere
un intero tra 3 e l(w0): fuori da questo intervallo la CNF non avrebbe senso, e il programma
rifiuta lo stato. Dentro l'intervallo va bene qualunque livello: se e' troppo basso, kissat
risponde SAT e il cubo non viene certificato.

Di cosa ci si fida: di conferma_non_esistenza.py, che costruisce il gruppo, elenca i cubi e scrive
le CNF (va rivisto a mano), di cake_lpr e della parte di controllo di questo programma. Non di
kissat ne' di drat-trim: se sbagliassero, la prova LRAT non supererebbe cake_lpr.

Un cubo puo' morire senza CNF: se un elemento non ha nessun vettore ammissibile,
conferma_non_esistenza.py lo dice senza scrivere la CNF (sarebbe una CNF con la clausola vuota).
Questi cubi sono contati a parte.

Ripresa. Rilanciato con lo stesso stato, il programma rifa' solo i cubi non certificati, e alla
fine dice quanti cubi certificati vengono da un'esecuzione precedente: per quelli si fida delle
righe dello stato (le prove sono state cancellate, restano le impronte). Per un certificato tutto
da zero si usa un --stato nuovo.

Uso, dopo conferma_non_esistenza.py (che scrive lo stato conferma_<tipo>.jsonl):
  python3 certifica_non_esistenza.py --tipo F4 --kissat K --drat-trim D --cake-lpr L
  python3 certifica_non_esistenza.py --tipo E7 --da-stato conferma_E7_v2.jsonl --processi 16 \\
      --cartella-tmp /tmp/$USER --kissat K --drat-trim D --cake-lpr L
Per riguardare a mano un cubo (CNF e prove restano nella cartella indicata; il cubo viene rifatto
anche se lo stato lo da' gia' per certificato):
  python3 certifica_non_esistenza.py --tipo F4 --solo 0 --tieni cubi_F4 --stato prova_F4.jsonl ...
"""

import argparse
import contextlib
import hashlib
import json
import math
import multiprocessing as mp
import os
import platform
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict, deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from concurrent.futures.process import BrokenProcessPool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import conferma_non_esistenza as C  # noqa: E402  (stesso gruppo, stessi cubi, stesse CNF)

GB = 2 ** 30
ESITI = ("CERTIFICATO", "SENZA CNF", "ERRORE")
IMPRONTE = ("cnf_sha256", "drat_sha256", "lrat_sha256")


# ---------------------------------------------------------------------------
# File e programmi esterni
# ---------------------------------------------------------------------------

def impronta(percorso, algoritmo="sha256"):
    h = hashlib.new(algoritmo)
    with open(percorso, "rb") as f:
        for blocco in iter(lambda: f.read(1 << 24), b""):
            h.update(blocco)
    return h.hexdigest()


def commento_in_testa(percorso):
    """La CNF di conferma_non_esistenza.py comincia con la riga 'p cnf V C' seguita da una riga di
    commento che riempie i 96 byte riservati. Le due righe vengono scambiate, negli stessi 96 byte.
    Serve per drat-trim: quando la prova e' binaria, una riga di commento dopo 'p cnf' viene letta
    come una sfilza di clausole vuote, la formula risulta 'trivial UNSAT' e drat-trim stampa
    's VERIFIED' senza controllare la prova. Un commento prima di 'p cnf' invece lo leggono bene
    tutti (kissat, drat-trim, cake_lpr)."""
    with open(percorso, "r+b") as f:
        testa = f.read(C.Scrittore.RISERVA)
        p, c, resto = testa.split(b"\n", 2)
        if not p.startswith(b"p cnf ") or c.strip() != b"c" or resto:
            raise RuntimeError(f"intestazione inattesa in {percorso}: {testa!r}")
        f.seek(0)
        f.write(c + b"\n" + p + b"\n")


def esegui(cmd, uscita):
    """Lancia cmd con stdout e stderr nel file uscita. Restituisce (codice di uscita, secondi,
    picco di memoria in GB)."""
    t0 = time.time()
    with open(uscita, "wb") as f:
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT,
                             preexec_fn=C.muori_con_il_padre)
        _, stato, uso = os.wait4(p.pid, 0)
    p.returncode = codice = os.waitstatus_to_exitcode(stato)
    picco = uso.ru_maxrss * (1 if sys.platform == "darwin" else 1024) / GB
    return codice, time.time() - t0, picco


def righe(uscita):
    """Le righe non vuote di un'uscita (drat-trim mette dei '\\r' all'inizio delle righe)."""
    with open(uscita, "rb") as f:
        for riga in f:
            for pezzo in riga.decode(errors="replace").split("\r"):
                if pezzo.strip():
                    yield pezzo.strip()


def strumento(percorso, opzione):
    if not percorso or not os.path.isfile(percorso) or not os.access(percorso, os.X_OK):
        raise SystemExit(f"programma non trovato: indicalo con {opzione} /percorso")
    return os.path.abspath(percorso)


class Memoria:
    """Memoria condivisa tra i processi, in GB. Prima di lanciare kissat, drat-trim o cake_lpr un
    processo prenota una stima della memoria che useranno, e la restituisce alla fine: cosi' i
    programmi pesanti dei cubi grandi non partono tutti insieme. Una richiesta piu' grande del
    totale aspetta che la memoria sia tutta libera."""

    def __init__(self, gb):
        ctx = mp.get_context("fork")
        self.totale = gb
        self.libera = ctx.Value("d", gb, lock=False)
        self.cond = ctx.Condition()

    @contextlib.contextmanager
    def prenota(self, gb):
        gb = min(gb, self.totale)
        with self.cond:
            while self.libera.value < gb - 1e-9:
                self.cond.wait()
            self.libera.value -= gb
        try:
            yield
        finally:
            with self.cond:
                self.libera.value += gb
                self.cond.notify_all()


def ram_gb():
    return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / GB


# Stime della memoria (GB), misurate su E7 a W(<=7..9) e arrotondate per eccesso. cake_lpr usa
# tutto lo heap che gli si da', e lo heap deve essere circa 12-17 volte la CNF (W(<=8): 2 GB per
# 117 MB di CNF; W(<=9): 6 GB per 440 MB): si parte da 20 volte.
def stima_kissat(cnf_gb):
    return 9 * cnf_gb + 0.3


def stima_drat_trim(cnf_gb, drat_gb):
    return 5 * cnf_gb + 4 * drat_gb + 0.3


def heap_iniziale(cnf_gb):
    return max(OPZ.heap_cake, 1024 * math.ceil(20 * cnf_gb))


def livello_valido(K, lw0):
    """Per cnf() un livello ha senso solo se e' un intero tra 3 e l(w0). Con un K negativo, per
    esempio, la base K + 1 dei vettori e gli indici della lista dei livelli perdono significato:
    la CNF diventa un'altra formula, che puo' essere insoddisfacibile anche per un cubo che si
    estende."""
    return type(K) is int and 3 <= K <= lw0


# ---------------------------------------------------------------------------
# Il lavoro su un cubo
# ---------------------------------------------------------------------------

G = CUBI = OPZ = MEMORIA = None   # impostati in main prima di creare i processi (fork)


def certifica(arg):
    """CNF del cubo i su W(<=K), kissat con prova DRAT, drat-trim, cake_lpr. Restituisce il
    record da scrivere nello stato."""
    i, K = arg
    t0 = time.time()
    cartella = tempfile.mkdtemp(prefix=f"cubo{i}_", dir=OPZ.cartella)
    cnf, drat, lrat, uscita = (os.path.join(cartella, n) for n in
                               ("cubo.cnf", "prova.drat", "prova.lrat", "uscita.txt"))
    r = {"i": i, "K": K}

    def fine(esito, motivo=None):
        r["esito"] = esito
        if motivo:
            r["motivo"] = motivo
        r["s"] = round(time.time() - t0, 1)
        return r

    try:
        try:
            nv, nc = C.cnf(G, CUBI[i], K, cnf)[:2]           # la decodifica non serve: si libera
        except C.SenzaVettori as e:
            return fine("SENZA CNF", f"nessun vettore ammissibile per {G.scrivi(e.args[0])}")
        commento_in_testa(cnf)
        r.update(variabili=nv, clausole=nc, cnf_byte=os.path.getsize(cnf), cnf_sha256=impronta(cnf))
        cnf_gb = r["cnf_byte"] / GB

        # 1. kissat: deve dire UNSAT; scrive la prova DRAT in formato binario
        with MEMORIA.prenota(stima_kissat(cnf_gb)):
            codice, t, mem = esegui([OPZ.kissat, *OPZ.opzioni_kissat.split(), cnf, drat], uscita)
        r.update(kissat_s=round(t, 1), kissat_gb=round(mem, 2))
        riga_s = next((x for x in righe(uscita) if x.startswith("s ")), "nessuna riga 's'")
        if codice != 20 or riga_s != "s UNSATISFIABLE":
            return fine("ERRORE", f"kissat: uscita {codice}, {riga_s}")
        r.update(drat_byte=os.path.getsize(drat), drat_sha256=impronta(drat))

        # 2. drat-trim: controlla la prova DRAT e scrive la prova LRAT (binaria, -C). Il suo
        #    codice di uscita non conta (in molti errori esce con 0): conta la riga 's VERIFIED'.
        #    La riga 'c parsing input formula' riporta i numeri della riga 'p cnf': e' solo un
        #    controllo di coerenza.
        cmd = [OPZ.drat_trim, cnf, drat, "-t", "1000000000", "-L", lrat, "-C"]
        if not OPZ.tieni:
            cmd.append("-D")                                 # cancella la prova DRAT dopo averla letta
        with MEMORIA.prenota(stima_drat_trim(cnf_gb, r["drat_byte"] / GB)):
            codice, t, mem = esegui(cmd, uscita)
        r.update(drat_trim_s=round(t, 1), drat_trim_gb=round(mem, 2))
        letta, verificata, problemi, ultime = None, False, [], deque(maxlen=4)
        for x in righe(uscita):
            ultime.append(x)
            if x.startswith("c parsing input formula with"):
                letta = x
            elif x == "s VERIFIED":
                verificata = True
            elif (x.startswith("s ") or x == "c trivial UNSAT" or "early EOF" in x
                  or "illegal literal" in x or "MEMOUT" in x or "ERROR" in x):
                problemi.append(x)
        attesa = f"c parsing input formula with {nv} variables and {nc} clauses"
        if letta != attesa or not verificata or problemi:
            altre = [x for x in ultime if x not in problemi]
            return fine("ERRORE", f"drat-trim: {letta}; " + " | ".join(problemi[:3] + altre)[-600:])
        r.update(lrat_byte=os.path.getsize(lrat), lrat_sha256=impronta(lrat))

        # 3. cake_lpr: controlla la prova LRAT sulla CNF. Deve stampare solo 's VERIFIED UNSAT'.
        #    Se heap o stack di CakeML non bastano, riprova con il doppio.
        heap, stack, tentativi = heap_iniziale(cnf_gb), OPZ.stack_cake, 0
        while True:
            tentativi += 1
            with MEMORIA.prenota(heap / 1024 + 0.3):
                codice, t, mem = esegui([OPZ.cake_lpr, f"--CML_HEAP_SIZE={heap}",
                                         f"--CML_STACK_SIZE={stack}", cnf, lrat], uscita)
            esito = list(righe(uscita))
            testo = " ".join(esito)
            if "heap space exhausted" in testo and heap < OPZ.memoria_max_cake:
                heap = min(2 * heap, OPZ.memoria_max_cake)
            elif "stack space exhausted" in testo and stack < OPZ.memoria_max_cake:
                stack = min(2 * stack, OPZ.memoria_max_cake)
            else:
                break
        r.update(cake_lpr_s=round(t, 1), cake_lpr_gb=round(mem, 2), cake_heap_mib=heap,
                 cake_stack_mib=stack, cake_tentativi=tentativi)
        if esito != ["s VERIFIED UNSAT"]:
            return fine("ERRORE", f"cake_lpr: uscita {codice}: " + " | ".join(esito[-4:])[-500:])
        return fine("CERTIFICATO")
    except Exception as e:                                   # noqa: BLE001
        return fine("ERRORE", repr(e))
    finally:
        if OPZ.tieni:
            for f, est in ((cnf, "cnf"), (drat, "drat"), (lrat, "lrat")):
                if os.path.exists(f):
                    shutil.move(f, os.path.join(OPZ.tieni, f"cubo{i}_K{K}.{est}"))
        shutil.rmtree(cartella, ignore_errors=True)


# ---------------------------------------------------------------------------
# Stati su file
# ---------------------------------------------------------------------------

def leggi_stato_conferma(percorso):
    """Dallo stato di conferma_non_esistenza.py: l'intestazione e, per ogni cubo, il livello K in
    cui e' risultato UNSAT e i secondi che ci sono voluti. I valori vengono controllati in main."""
    with open(percorso) as f:
        testo = f.read().splitlines()
    morte = {}
    for riga in testo[1:]:
        try:
            e = json.loads(riga)
        except json.JSONDecodeError:                         # riga troncata da un'interruzione
            break
        if e["esito"] == "UNSAT":
            if e["i"] in morte:
                raise SystemExit(f"{percorso}: il cubo {e['i']} risulta UNSAT due volte")
            morte[e["i"]] = (e["K"], e["t"])
    return json.loads(testo[0]), morte


class Registro:
    """Lo stato di questo programma: l'intestazione, poi una riga JSON per cubo. Rilanciato,
    il programma rifa' solo i cubi non certificati (anche quelli finiti con un errore)."""

    def __init__(self, percorso, intestazione):
        self.percorso, self.esiti = percorso, {}
        tenute = []
        if os.path.exists(percorso):
            with open(percorso) as f:
                testo = f.read().splitlines()
            if not testo or json.loads(testo[0]) != intestazione:
                raise SystemExit(f"{percorso} e' lo stato di un altro certificato (altri cubi, "
                                 f"altri programmi, un'altra versione o altre opzioni): cambia --stato")
            for riga in testo[1:]:
                try:
                    e = json.loads(riga)
                except json.JSONDecodeError:
                    break
                tenute.append(riga)
                self.esiti[e["i"]] = e
        with open(percorso + ".tmp", "w") as f:
            f.write(json.dumps(intestazione) + "\n" + "".join(x + "\n" for x in tenute))
        os.replace(percorso + ".tmp", percorso)
        self.f = open(percorso, "a")

    def righe_non_valide(self, ncubi, lw0):
        """Cubi con una riga che questo programma non puo' aver scritto: indice fuori dall'elenco,
        esito sconosciuto, livello non valido, certificato senza impronte."""
        return [i for i, r in self.esiti.items()
                if not (type(i) is int and 0 <= i < ncubi) or r.get("esito") not in ESITI
                or (r["esito"] != "ERRORE" and not livello_valido(r.get("K"), lw0))
                or (r["esito"] == "CERTIFICATO" and not all(r.get(c) for c in IMPRONTE))]

    def scrivi(self, r):
        self.esiti[r["i"]] = r
        self.f.write(json.dumps(r) + "\n")
        self.f.flush()


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def descrivi(r):
    if r["esito"] == "CERTIFICATO":
        return (f"CERTIFICATO in {r['s']:.1f} s (kissat {r['kissat_s']:.1f} s; DRAT "
                f"{r['drat_byte'] / GB:.2f} GB, drat-trim {r['drat_trim_s']:.1f} s; LRAT "
                f"{r['lrat_byte'] / GB:.2f} GB, cake_lpr {r['cake_lpr_s']:.1f} s)")
    return f"{r['esito']}: {r.get('motivo', '')}"


def ferma(pool):
    """Uscita anomala (processo morto, SIGTERM, errore): uccide subito i processi di lavoro (su
    Linux muoiono con loro anche i programmi che hanno lanciato) e cancella i lavori in coda,
    invece di aspettare che finiscano."""
    for processo in list((getattr(pool, "_processes", None) or {}).values()):
        processo.kill()
    pool.shutdown(wait=False, cancel_futures=True)


def main():
    global G, CUBI, OPZ, MEMORIA
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", required=True)
    p.add_argument("--da-stato", default=None,
                   help="stato di conferma_non_esistenza.py (default conferma_<tipo>.jsonl)")
    p.add_argument("--stato", default=None,
                   help="stato di questo programma, per riprendere (default certificato_<tipo>.jsonl)")
    p.add_argument("--processi", type=int, default=os.cpu_count())
    p.add_argument("--kissat", default=None,
                   help="percorso di kissat (default: lo stesso di conferma_non_esistenza.py)")
    p.add_argument("--opzioni-kissat", default="-q")
    p.add_argument("--drat-trim", required=True, help="percorso di drat-trim")
    p.add_argument("--cake-lpr", required=True, help="percorso di cake_lpr")
    p.add_argument("--memoria", type=float, default=None,
                   help="GB che kissat, drat-trim e cake_lpr possono usare insieme "
                        "(default 3/4 della RAM della macchina)")
    p.add_argument("--heap-cake", type=int, default=2048,
                   help="heap minimo di cake_lpr (MiB); di solito si parte da 20 volte la CNF")
    p.add_argument("--stack-cake", type=int, default=4096, help="stack iniziale di cake_lpr (MiB)")
    p.add_argument("--memoria-max-cake", type=int, default=262144,
                   help="limite per heap e stack di cake_lpr quando raddoppiano (MiB)")
    p.add_argument("--cartella-tmp", default=None, help="dove scrivere CNF e prove temporanee")
    p.add_argument("--solo", default=None,
                   help="certifica solo questi cubi (indici separati da virgole): per le prove")
    p.add_argument("--tieni", default=None,
                   help="cartella dove lasciare CNF e prove invece di cancellarle (con --solo); "
                        "i cubi scelti vengono rifatti anche se lo stato li da' gia' per certificati")
    a = p.parse_args()
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))

    C.cartan(a.tipo)                                         # tipo sconosciuto: esce con un messaggio
    lw0 = len(C.poincare(C.gradi(a.tipo))) - 1
    a.kissat = C.trova_solutore(a.kissat)
    a.drat_trim = strumento(a.drat_trim, "--drat-trim")
    a.cake_lpr = strumento(a.cake_lpr, "--cake-lpr")
    if a.tieni:
        if not a.solo:
            raise SystemExit("--tieni va usato con --solo: le prove possono pesare molti GB")
        os.makedirs(a.tieni, exist_ok=True)
        a.tieni = os.path.abspath(a.tieni)
    a.da_stato = a.da_stato or f"conferma_{a.tipo}.jsonl"
    testa_conferma, morte = leggi_stato_conferma(a.da_stato)
    if not morte:
        raise SystemExit(f"{a.da_stato}: nessun cubo risulta UNSAT")
    sbagliati = [(i, K) for i, (K, _t) in morte.items() if type(i) is not int or not livello_valido(K, lw0)]
    if sbagliati:
        raise SystemExit(f"{a.da_stato}: livelli non validi (devono essere interi tra 3 e {lw0}), per "
                         "esempio " + ", ".join(f"cubo {i!r}: K = {K!r}" for i, K in sbagliati[:5]))
    a.memoria = a.memoria or round(0.75 * ram_gb())
    a.cartella = tempfile.mkdtemp(prefix="certifica_", dir=a.cartella_tmp)
    OPZ, MEMORIA = a, Memoria(a.memoria)
    t0 = time.time()
    try:
        G = C.Gruppo(a.tipo, max(K for K, _ in morte.values()))
        CUBI = C.codici_livello2(G)
        attesa = {"tipo": a.tipo, "codici2": len(CUBI),
                  "impronta": hashlib.sha256(json.dumps(CUBI).encode()).hexdigest()[:16]}
        if testa_conferma != attesa:
            raise SystemExit(f"{a.da_stato} non viene da conferma_non_esistenza.py su questi cubi: "
                             f"intestazione {testa_conferma}, attesa {attesa}")
        estranei = sorted(i for i in morte if not 0 <= i < len(CUBI))
        if estranei:
            raise SystemExit(f"{a.da_stato}: cubi fuori dall'elenco 0..{len(CUBI) - 1}: {estranei[:5]}")
        mancanti = [i for i in range(len(CUBI)) if i not in morte]
        if mancanti and not a.solo:
            raise SystemExit(f"{a.da_stato}: {len(mancanti)} cubi non risultano UNSAT (per esempio "
                             f"{mancanti[:5]}): lo stato e' incompleto, o il gruppo ha codici")

        programmi = {"kissat": a.kissat, "drat-trim": a.drat_trim, "cake_lpr": a.cake_lpr}
        sha = {n: impronta(x) for n, x in programmi.items()}
        intestazione = dict(attesa, certifica_md5=impronta(os.path.abspath(__file__), "md5"),
                            conferma_md5=impronta(C.__file__, "md5"),
                            opzioni_kissat=a.opzioni_kissat, kissat_sha256=sha["kissat"],
                            drat_trim_sha256=sha["drat-trim"], cake_lpr_sha256=sha["cake_lpr"])
        registro = Registro(a.stato or f"certificato_{a.tipo}.jsonl", intestazione)
        cattivi = registro.righe_non_valide(len(CUBI), lw0)
        if cattivi:
            raise SystemExit(f"{registro.percorso}: righe che questo programma non puo' aver scritto "
                             f"(cubi {cattivi[:5]}): cambia --stato")
        versione = subprocess.run([a.kissat, "--version"], stdout=subprocess.PIPE,
                                  text=True).stdout.strip()

        print("=" * 78)
        print(f" Certificato per {a.tipo}: una prova controllata per ogni UNSAT di "
              "conferma_non_esistenza.py")
        print("=" * 78)
        print(f"  certifica_non_esistenza.py md5 {intestazione['certifica_md5']}")
        print(f"  conferma_non_esistenza.py  md5 {intestazione['conferma_md5']} ({C.__file__})")
        print(f"  kissat {versione} {a.opzioni_kissat}: {a.kissat}  sha256 {sha['kissat'][:16]}")
        print(f"  drat-trim: {a.drat_trim}  sha256 {sha['drat-trim'][:16]}")
        print(f"  cake_lpr:  {a.cake_lpr}  sha256 {sha['cake_lpr'][:16]}")
        print(f"  {platform.node()}, {platform.platform()}, Python {platform.python_version()}, "
              f"{a.processi} processi, memoria per i programmi esterni {a.memoria:.0f} GB su "
              f"{ram_gb():.0f}; stato {registro.percorso}")
        print(f"  {a.da_stato}: {len(CUBI)} cubi su W(<=2), gli stessi ricalcolati qui "
              f"(impronta {attesa['impronta']})")
        per_livello = Counter(K for K, _ in morte.values())
        print("  livelli in cui muoiono: " + ", ".join(f"W(<={K}) {n}" for K, n in
                                                     sorted(per_livello.items())), flush=True)

        if a.solo:
            scelti = sorted({int(x) for x in a.solo.split(",")})
            for i in scelti:
                if i not in morte:
                    raise SystemExit(f"il cubo {i} non risulta UNSAT in {a.da_stato}")
        else:
            scelti = list(range(len(CUBI)))
        fatti = {i for i, r in registro.esiti.items() if r["esito"] in ("CERTIFICATO", "SENZA CNF")}
        gia = fatti & set(scelti)
        if gia:
            print(f"  {len(gia)} cubi gia' certificati nello stato"
                  + (": con --tieni vengono rifatti" if a.tieni else ": non vengono rifatti"), flush=True)
        da_fare = sorted((i for i in scelti if a.tieni or i not in fatti), key=lambda i: -morte[i][1])
        passo = max(1, len(da_fare) // 20)
        rifatti = set()
        pool = ProcessPoolExecutor(max_workers=a.processi, mp_context=mp.get_context("fork"))
        finito = False
        try:
            futuri = [pool.submit(certifica, (i, morte[i][0])) for i in da_fare]
            for n, futuro in enumerate(as_completed(futuri), 1):
                try:
                    r = futuro.result()
                except BrokenProcessPool:
                    raise SystemExit("\n ERRORE: un processo di lavoro e' morto all'improvviso (per esempio "
                                     "ucciso per mancanza di memoria).\n Rilanciando lo stesso comando si "
                                     "riprende dallo stato.") from None
                registro.scrivi(r)
                if r["esito"] in ("CERTIFICATO", "SENZA CNF"):
                    rifatti.add(r["i"])
                if r["esito"] == "ERRORE" or r["s"] >= 30 or len(da_fare) <= 120 or n % passo == 0:
                    print(f"    W(<={r['K']}) cubo {r['i']:>5}: {descrivi(r)}   ({n}/{len(da_fare)})",
                          flush=True)
            finito = True
        finally:
            if finito:
                pool.shutdown(wait=True)
            else:
                ferma(pool)

        esiti = {i: registro.esiti.get(i) for i in scelti}
        certi = [r for r in esiti.values() if r and r["esito"] == "CERTIFICATO"]
        senza = [r for r in esiti.values() if r and r["esito"] == "SENZA CNF"]
        errori = [i for i, r in esiti.items() if r and r["esito"] == "ERRORE"]
        ripresi = sum(1 for r in certi + senza if r["i"] not in rifatti)
        print("\n  Per livello (cubi certificati con prova / senza CNF; tempi sommati sui cubi):")
        riepilogo = defaultdict(list)
        for r in certi + senza:
            riepilogo[r["K"]].append(r)
        for K in sorted(riepilogo):
            rs = [r for r in riepilogo[K] if r["esito"] == "CERTIFICATO"]
            s = (lambda c: sum(r[c] for r in rs) / 3600)
            m = (lambda c: max((r[c] for r in rs), default=0))
            print(f"    W(<={K}): {len(rs)} / {len(riepilogo[K]) - len(rs)};  kissat {s('kissat_s'):.2f} h, "
                  f"drat-trim {s('drat_trim_s'):.2f} h, cake_lpr {s('cake_lpr_s'):.2f} h;  "
                  f"DRAT max {m('drat_byte') / GB:.2f} GB, LRAT max {m('lrat_byte') / GB:.2f} GB;  "
                  f"memoria max: kissat {m('kissat_gb'):.1f}, drat-trim {m('drat_trim_gb'):.1f}, "
                  f"cake_lpr {m('cake_lpr_gb'):.1f} GB")

        print("\n" + "=" * 78)
        print(" RISPOSTA")
        print("=" * 78)
        completi = len(certi) + len(senza) == len(scelti)
        provenienza = (f" Di questi, {ripresi} vengono da un'esecuzione precedente (righe dello stato "
                       f"{registro.percorso});\n per un certificato tutto da zero si rilancia con un "
                       "--stato nuovo." if ripresi else
                       " Tutti certificati in questa esecuzione, da uno stato vuoto o senza riprese.")
        if completi and not a.solo:
            print(f" CERTIFICATO: per ognuno dei {len(CUBI)} codici di W(<=2) la CNF del livello in cui")
            print(" muore e' insoddisfacibile:")
            print(f"   {len(certi)} con una prova DRAT di kissat, controllata da drat-trim e, come prova")
            print("   LRAT, da cake_lpr (controllore formalmente verificato);")
            print(f"   {len(senza)} senza CNF (un elemento senza vettori ammissibili).")
            print(provenienza)
            print(f" Quindi {a.tipo} non ha codici di Lehmer.")
        elif completi:
            print(f" Certificati tutti i {len(scelti)} cubi scelti con --solo ({len(senza)} senza CNF):")
            print(" nessuna conclusione sul gruppo, perche' i cubi non sono tutti.")
            print(provenienza)
        else:
            print(f" NON CERTIFICATO: {len(errori)} cubi con errore, "
                  f"{len(scelti) - len(certi) - len(senza) - len(errori)} non fatti. Rilanciando lo "
                  "stesso comando si rifanno solo quelli.")
            for i in errori[:10]:
                print(f"   cubo {i}: {esiti[i].get('motivo', '')}")
        print(f"\n Tempo totale {(time.time() - t0) / 60:.1f} min.")
        return 0 if completi else 1
    finally:
        shutil.rmtree(a.cartella, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
