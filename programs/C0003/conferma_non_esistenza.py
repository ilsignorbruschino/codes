#!/usr/bin/env python3
"""
Conferma indipendente della non esistenza di codici di Lehmer (Definizione 2.4 di
arXiv:2509.20981) per un gruppo di Coxeter finito: i gruppi di Weyl (A, B, C, D, E, F4, G2) e
H3, H4. Pensata per F4, H4 ed E7.

Non usa niente di lehmer_profondo.py, lehmer_archi.py, lehmer_finestra.py ne' di Sage: solo
Python 3 standard e un solutore SAT esterno (kissat per default; va bene ogni solutore DIMACS
che esce con 10 = SAT / 20 = UNSAT e stampa le righe "v", per esempio CaDiCaL).

Criterio usato. L : W(<=K) -> N^n soddisfa
  (a) |L(w)| = l(w) per ogni w;
  (b) L e' iniettiva;
  (c) per ogni w e ogni j con L(w)_j > 0, L(w) - e_j = L(u) per una copertura inferiore u di w
      nell'ordine di Bruhat.
Un codice della Definizione 2.4 soddisfa (a)-(c): l'immagine e' un ideale, quindi L(w) - e_j
e' L(u) per qualche u; L(u) <= L(w) implica u <= w, e l(u) = l(w) - 1, quindi u e' una
copertura. Anche la restrizione di un codice a W(<=K) soddisfa (a)-(c), perche' le coperture
di un elemento di W(<=K) stanno in W(<=K). Quindi se nessuna L su W(<=K) soddisfa (a)-(c), il
gruppo non ha codici di Lehmer.

Le tre parti, ognuna diversa da lehmer_profondo.py:
  1. Il gruppo. Un elemento w e' dato dalle immagini w(alpha_1), ..., w(alpha_n) delle radici
     semplici (matrice di Cartan, numerazione di Bourbaki come in Sage); l(w s_i) = l(w) + 1 se
     e solo se w(alpha_i) > 0, e cosi' W(<=K) si costruisce livello per livello. Le coordinate
     sono numeri a + b*phi con a, b interi e phi = (1 + sqrt 5)/2, calcolati esattamente: per i
     gruppi di Weyl b = 0, per H3 e H4 serve phi (2 cos(pi/5) = phi). Il numero di elementi di
     ogni livello viene confrontato con il polinomio di Poincare' (gradi del gruppo).
     Coperture inferiori: si toglie una lettera da una parola ridotta di w; se il prodotto ha
     lunghezza l(w) - 1 e' una copertura, e cosi' si ottengono tutte (scambio forte: se u = w t
     con t riflessione e l(u) < l(w), u si ottiene togliendo una lettera; viceversa, togliere una
     lettera moltiplica w a destra per una riflessione).
  2. I cubi. Permutando le coordinate si puo' supporre L(s_i) = e_i. Il programma elenca TUTTI i
     codici possibili su W(<=2) e li prova tutti, senza ridurre per simmetria. Come controllo, a
     ogni livello verifica che i codici vivi siano chiusi per l'inversione w -> w^{-1} (che manda
     codici in codici: lunghezza e ordine di Bruhat non cambiano) e conta le classi, da confrontare
     con lehmer_profondo.py (--confronta).
  3. La codifica, sui vettori invece che sugli archi. Variabili x(w, v) per i vettori v
     ammissibili per w; esattamente un vettore per elemento; al massimo un elemento per vettore in
     ogni livello (iniettivita': vettori di livelli diversi hanno somme diverse); per (c) la
     clausola  -x(w,v) OR x(u_1, v - e_j) OR ...  sulle coperture u di w. Un vettore v e'
     ammissibile per w se ogni v - e_j (con v_j > 0) e' ammissibile per qualche copertura di w:
     e' una condizione necessaria per (c), quindi non scarta nessun codice.
Si procede per livelli: un codice di W(<=2) che non si estende a W(<=K) non si estende a nessun
livello piu' alto, quindi a W(<=K+1) si prova solo chi e' ancora vivo. Ogni risposta SAT viene
decodificata e controllata direttamente con (a)-(c), senza la CNF.

Uso:
  python3 conferma_non_esistenza.py --tipo F4                      # pochi secondi
  python3 conferma_non_esistenza.py --tipo H4 --fino 12            # meno di un minuto
  python3 conferma_non_esistenza.py --tipo E7 --fino 12 --processi 16 --confronta e7_profondo.log
                                                                   # su un server, circa 4 ore
Controllo della codifica su codici noti (deve accettarli tutti):
  python3 conferma_non_esistenza.py --tipo E6 --fino 12 --controlla codice_E6_l36_estensione.json
"""

import argparse
import hashlib
import json
import multiprocessing as mp
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# Numeri a + b*phi, con phi = (1 + sqrt 5)/2
# ---------------------------------------------------------------------------
# Una coordinata e' una coppia di interi (a, b), che sta per a + b*phi. Per i gruppi di Weyl b e'
# sempre 0; per H3 e H4 serve phi. Con phi^2 = phi + 1 i conti restano esatti, senza decimali.

def prodotto(x, y):
    """(a + b phi)(c + d phi) = (ac + bd) + (ad + bc + bd) phi, perche' phi^2 = phi + 1."""
    (a, b), (c, d) = x, y
    return (a * c + b * d, a * d + b * c + b * d)


def segno(x):
    """Segno di a + b phi con soli interi: 2(a + b phi) = p + q sqrt(5), con p = 2a + b, q = b."""
    a, b = x
    p, q = 2 * a + b, b
    if p >= 0 and q >= 0:
        return 0 if p == q == 0 else 1
    if p <= 0 and q <= 0:
        return -1
    # segni opposti: decide il confronto tra p^2 e 5 q^2 (mai uguali, perche' sqrt 5 e' irrazionale)
    return 1 if (p > 0) == (p * p > 5 * q * q) else -1


def positiva(r):
    """Una radice ha le coordinate tutte >= 0 o tutte <= 0: e' positiva se la loro somma e' > 0."""
    return segno((sum(c[0] for c in r), sum(c[1] for c in r))) > 0


def meno_multiplo(u, c, v):
    """u - c v, coordinata per coordinata (u, v vettori di coppie, c una coppia)."""
    risultato = []
    for x, y in zip(u, v):
        z = prodotto(c, y)
        risultato.append((x[0] - z[0], x[1] - z[1]))
    return tuple(risultato)


# ---------------------------------------------------------------------------
# Il gruppo
# ---------------------------------------------------------------------------

def cartan(tipo):
    """Matrice di Cartan, s_i(alpha_j) = alpha_j - a_ij alpha_i, con la numerazione di Bourbaki
    (quella di Sage); le voci sono coppie (a, b) = a + b phi. Per il gruppo conta solo l'ordine
    m_ij di s_i s_j: a_ij a_ji = 0, 1, 2, 3 per m = 2, 3, 4, 6, e a_ij = a_ji = -phi per m = 5
    (-phi = -2 cos(pi/5), come nella rappresentazione geometrica)."""
    lettera, n = tipo[0], int(tipo[1:])
    A = [[(2 * (i == j), 0) for j in range(n)] for i in range(n)]

    def lato(i, j, m=3):
        if m == 5:
            A[i - 1][j - 1] = A[j - 1][i - 1] = (0, -1)
        else:
            A[i - 1][j - 1] = (-1, 0)
            A[j - 1][i - 1] = ({3: -1, 4: -2, 6: -3}[m], 0)

    if lettera == "A" and n >= 1:
        for i in range(1, n):
            lato(i, i + 1)
    elif lettera in "BC" and n >= 2:
        for i in range(1, n - 1):
            lato(i, i + 1)
        lato(n - 1, n, 4)
    elif lettera == "D" and n >= 4:
        for i in range(1, n - 1):
            lato(i, i + 1)
        lato(n - 2, n)
    elif tipo in ("E6", "E7", "E8"):
        lato(1, 3)
        lato(2, 4)
        for i in range(3, n):
            lato(i, i + 1)
    elif tipo == "F4":
        lato(1, 2)
        lato(2, 3, 4)
        lato(3, 4)
    elif tipo == "G2":
        lato(1, 2, 6)
    elif tipo in ("H3", "H4"):                       # in Sage il 5 e' sull'ultimo lato
        for i in range(1, n - 1):
            lato(i, i + 1)
        lato(n - 1, n, 5)
    else:
        raise SystemExit(f"tipo {tipo} non previsto (A, B, C, D, E, F4, G2, H3, H4)")
    return A


def gradi(tipo):
    lettera, n = tipo[0], int(tipo[1:])
    if lettera == "A":
        return list(range(2, n + 2))
    if lettera in "BC":
        return list(range(2, 2 * n + 1, 2))
    if lettera == "D":
        return sorted(list(range(2, 2 * n - 1, 2)) + [n])
    return {"E6": [2, 5, 6, 8, 9, 12], "E7": [2, 6, 8, 10, 12, 14, 18],
            "E8": [2, 8, 12, 14, 18, 20, 24, 30], "F4": [2, 6, 8, 12], "G2": [2, 6],
            "H3": [2, 6, 10], "H4": [2, 12, 20, 30]}[tipo]


def poincare(d):
    """Coefficienti di prod_i (1 + q + ... + q^(d_i - 1)): numero di elementi per lunghezza."""
    p = [1]
    for g in d:
        q = [0] * (len(p) + g - 1)
        for i, c in enumerate(p):
            for j in range(g):
                q[i + j] += c
        p = q
    return p


class Gruppo:
    """W(<=K), elementi numerati per livelli (id interi: 0 e' l'identita')."""

    def __init__(self, tipo, K):
        self.tipo, self.A = tipo, cartan(tipo)
        n = self.n = len(self.A)
        e = tuple(tuple((int(i == j), 0) for j in range(n)) for i in range(n))
        livelli, parola = [[e]], {e: ()}
        for k in range(K):
            nuovo = {}
            for w in livelli[k]:
                for i in range(n):
                    if positiva(w[i]):                   # w(alpha_i) > 0: l(w s_i) = l(w) + 1
                        v = self.per(w, i)
                        if v not in nuovo:
                            nuovo[v] = parola[w] + (i,)
            if not nuovo:
                break
            livelli.append(list(nuovo))
            parola.update(nuovo)
        self.K = len(livelli) - 1
        attesi = poincare(gradi(tipo))
        self.lw0 = len(attesi) - 1
        if [len(l) for l in livelli] != attesi[:self.K + 1]:
            raise RuntimeError(f"elementi per livello {[len(l) for l in livelli]} diversi dal "
                               f"polinomio di Poincare' {attesi[:self.K + 1]}")
        self.elementi = [w for l in livelli for w in l]
        self.id = {w: x for x, w in enumerate(self.elementi)}
        self.inizio = [0]
        for l in livelli:
            self.inizio.append(self.inizio[-1] + len(l))
        self.lung = [k for k, l in enumerate(livelli) for _ in l]
        self.parola = [parola[w] for w in self.elementi]
        self.cop = [[]] + [self.coperture(x) for x in range(1, len(self.elementi))]

    def per(self, w, i):
        """w s_i: (w s_i)(alpha_j) = w(alpha_j - a_ij alpha_i) = w(alpha_j) - a_ij w(alpha_i)."""
        a, wi = self.A[i], w[i]
        return tuple(wj if a[j] == (0, 0) else meno_multiplo(wj, a[j], wi)
                     for j, wj in enumerate(w))

    def coperture(self, x):
        """Coperture inferiori di x: si toglie una lettera alla parola ridotta di x e si tengono i
        prodotti di lunghezza l(x) - 1."""
        p = self.parola[x]
        prefissi = [self.elementi[0]]
        for i in p[:-1]:
            prefissi.append(self.per(prefissi[-1], i))
        cop = set()
        for t in range(len(p)):
            u = prefissi[t]
            for i in p[t + 1:]:
                u = self.per(u, i)
            y = self.id.get(u)
            if y is not None and self.lung[y] == len(p) - 1:
                cop.add(y)
        return sorted(cop)

    def da_parola(self, p):
        """id dell'elemento s_p1 s_p2 ... (lettere da 0); errore se la parola non e' ridotta."""
        w = self.elementi[0]
        for i in p:
            if not positiva(w[i]):
                raise ValueError("parola non ridotta: " + " ".join(str(i + 1) for i in p))
            w = self.per(w, i)
        return self.id[w]

    def inverso(self, x):
        return self.da_parola(self.parola[x][::-1])

    def scrivi(self, x):
        return " ".join(str(i + 1) for i in self.parola[x]) or "e"


# ---------------------------------------------------------------------------
# Vettori, codici su W(<=2), verifica diretta
# ---------------------------------------------------------------------------

def unita(n, i):
    return tuple(int(j == i) for j in range(n))


def giu(v, j):
    return v[:j] + (v[j] - 1,) + v[j + 1:]


def su(v, j):
    return v[:j] + (v[j] + 1,) + v[j + 1:]


def codici_livello2(G):
    """Tutti i codici su W(<=2) con L(e) = 0 e L(s_i) = e_i, come tuple di vettori nell'ordine
    degli elementi di lunghezza 2."""
    n = G.n
    L1 = {x: unita(n, G.parola[x][0]) for x in range(G.inizio[1], G.inizio[2])}
    vettori = sorted({su(unita(n, i), j) for i in range(n) for j in range(n)}, reverse=True)
    scelte = []
    for x in range(G.inizio[2], G.inizio[3]):
        D = {L1[u] for u in G.cop[x]}
        scelte.append([v for v in vettori if all(v[j] == 0 or giu(v, j) in D for j in range(n))])
    codici, usati, presi = [], set(), []

    def scegli(t):
        if t == len(scelte):
            codici.append(tuple(presi))
            return
        for v in scelte[t]:
            if v not in usati:
                usati.add(v)
                presi.append(v)
                scegli(t + 1)
                presi.pop()
                usati.discard(v)

    scegli(0)
    return codici


def inversione(G, codici):
    """Per ogni codice su W(<=2), l'indice del codice w -> L(w^{-1})."""
    liv2 = list(range(G.inizio[2], G.inizio[3]))
    pos = {x: t for t, x in enumerate(liv2)}
    inv = [pos[G.inverso(x)] for x in liv2]
    indice = {c: i for i, c in enumerate(codici)}
    risultato = []
    for c in codici:
        immagine = tuple(c[inv[t]] for t in range(len(liv2)))
        if immagine not in indice:
            raise RuntimeError("l'inversione manda un codice di W(<=2) fuori dall'elenco")
        risultato.append(indice[immagine])
    return risultato


def codice_completo(G, cubo, K, valori=None):
    """Lista per id di W(<=K): livelli 0 e 1 fissi, livello 2 dal cubo, il resto da valori."""
    n = G.n
    L = [(0,) * n] + [unita(n, G.parola[x][0]) for x in range(G.inizio[1], G.inizio[2])]
    L += list(cubo)
    if K >= 3:
        L += [valori[x] for x in range(G.inizio[3], G.inizio[K + 1])]
    return L


def verifica(G, L, K):
    """(a), (b), (c) direttamente sulla lista L (per id). None se va tutto bene."""
    n, dove = G.n, {}
    for x in range(G.inizio[K + 1]):
        v = L[x]
        if len(v) != n or min(v) < 0 or sum(v) != G.lung[x]:
            return f"(a) falsa per w = {G.scrivi(x)}: L(w) = {v}"
        if v in dove:
            return f"(b) falsa: L({G.scrivi(x)}) = L({G.scrivi(dove[v])}) = {v}"
        dove[v] = x
    for x in range(1, G.inizio[K + 1]):
        cop = set(G.cop[x])
        for j in range(n):
            if L[x][j] and dove.get(giu(L[x], j)) not in cop:
                return f"(c) falsa per w = {G.scrivi(x)}, j = {j + 1}: L(w) = {L[x]}"
    return None


# ---------------------------------------------------------------------------
# La CNF sui vettori
# ---------------------------------------------------------------------------

class SenzaVettori(Exception):
    """Un elemento non ha nessun vettore ammissibile: il cubo non si estende."""


class Scrittore:
    """DIMACS scritto mentre si generano le clausole. I primi 96 byte sono riservati: alla fine ci
    va l'intestazione 'p cnf V C', seguita da una riga di commento che riempie lo spazio."""
    RISERVA = 96

    def __init__(self, percorso):
        self.f = open(percorso, "w")
        self.f.write("c" + " " * (self.RISERVA - 2) + "\n")
        self.buf, self.nc = [], 0

    def __call__(self, lits):
        self.buf.append(" ".join(map(str, lits)) + " 0\n")
        self.nc += 1
        if len(self.buf) >= 50000:
            self.f.writelines(self.buf)
            self.buf.clear()

    def chiudi(self, nv):
        self.f.writelines(self.buf)
        testa = f"p cnf {nv} {self.nc}\n"
        self.f.seek(0)
        self.f.write(testa + "c" + " " * (self.RISERVA - len(testa) - 2) + "\n")
        self.f.close()


def cnf(G, cubo, K, percorso, imposto=None):
    """Scrive in percorso la CNF di 'esiste L su W(<=K) con (a)-(c) che coincide con cubo su
    W(<=2)'. imposto: codice (lista per id) da imporre con clausole unitarie (--controlla).
    Restituisce (variabili, clausole, decodifica); decodifica(vere) da' il codice letto da un
    modello, come lista per id di W(<=K).
    Dentro la funzione un vettore v di N^n (coordinate <= K) e' l'intero sum_j v_j B^j con
    B = K + 1: v + e_j e v - e_j sono v + B^j e v - B^j, e v_j = (v // B^j) % B.
    K deve essere un intero tra 3 e G.K: fuori da li' la base B e gli indici dei livelli perdono
    significato e la formula non sarebbe quella di (a)-(c)."""
    if type(K) is not int or not 3 <= K <= G.K:
        raise ValueError(f"cnf(): il livello K = {K!r} deve essere un intero tra 3 e {G.K}")
    n, B = G.n, K + 1
    P = [B ** j for j in range(n)]
    M = B ** n

    def intero(v):
        return sum(c * p for c, p in zip(v, P))

    def vettore(v):
        return tuple((v // p) % B for p in P)

    amm = {x: (intero(cubo[t]),) for t, x in enumerate(range(G.inizio[2], G.inizio[3]))}
    for x in range(G.inizio[3], G.inizio[K + 1]):
        D = set()
        for u in G.cop[x]:
            D.update(amm[u])
        C, visti = [], set()
        for d in D:
            for p in P:
                v = d + p
                if v not in visti:
                    visti.add(v)
                    if all((v // q) % B == 0 or v - q in D for q in P):
                        C.append(v)
        if not C:
            raise SenzaVettori(x)
        amm[x] = sorted(C)
    if imposto is not None:
        for x in range(G.inizio[3], G.inizio[K + 1]):
            if intero(imposto[x]) not in set(amm[x]):
                raise SenzaVettori(x)

    var, nv = {}, 0                                          # x(w, v) ha chiave w * M + v
    for x in range(G.inizio[3], G.inizio[K + 1]):
        for v in amm[x]:
            nv += 1
            var[x * M + v] = nv
    clausola = Scrittore(percorso)

    def al_piu_uno(lits):
        nonlocal nv
        if len(lits) <= 5:                                   # a coppie
            for a in range(len(lits)):
                for b in range(a + 1, len(lits)):
                    clausola((-lits[a], -lits[b]))
            return
        s = list(range(nv + 1, nv + len(lits)))              # contatore sequenziale (Sinz)
        nv += len(lits) - 1
        clausola((-lits[0], s[0]))
        for i in range(1, len(lits) - 1):
            clausola((-lits[i], s[i]))
            clausola((-s[i - 1], s[i]))
            clausola((-lits[i], -s[i - 1]))
        clausola((-lits[-1], -s[-1]))

    for x in range(G.inizio[3], G.inizio[K + 1]):           # esattamente un vettore per elemento
        lits = [var[x * M + v] for v in amm[x]]
        clausola(lits)
        al_piu_uno(lits)
    for k in range(3, K + 1):                                # (b) iniettivita' in ogni livello
        per_vettore = defaultdict(list)
        for x in range(G.inizio[k], G.inizio[k + 1]):
            for v in amm[x]:
                per_vettore[v].append(var[x * M + v])
        for lits in per_vettore.values():
            al_piu_uno(lits)
    # (c): al livello 3 vale gia' per costruzione (ogni v - e_j e' il codice fisso di una copertura)
    for x in range(G.inizio[min(K, 3) + 1], G.inizio[K + 1]):
        cop = G.cop[x]
        for v in amm[x]:
            vx = var[x * M + v]
            for q in P:
                if (v // q) % B:
                    d = v - q
                    clausola([-vx] + [f for f in (var.get(u * M + d) for u in cop) if f])
    if imposto is not None:
        for x in range(G.inizio[3], G.inizio[K + 1]):
            clausola((var[x * M + intero(imposto[x])],))
    clausola.chiudi(nv)

    def decodifica(vere):
        valori = {}
        for x in range(G.inizio[3], G.inizio[K + 1]):
            scelti = [v for v in amm[x] if var[x * M + v] in vere]
            if len(scelti) != 1:
                raise ValueError(f"{len(scelti)} vettori per {G.scrivi(x)} nel modello")
            valori[x] = vettore(scelti[0])
        return codice_completo(G, cubo, K, valori)

    return nv, clausola.nc, decodifica


# ---------------------------------------------------------------------------
# Solutore e lavoro di un processo
# ---------------------------------------------------------------------------

G = CUBI = OPZ = None          # impostati in main prima di creare i processi (fork)


def muori_con_il_padre():
    """Linux: il solutore riceve SIGKILL se muore il processo che lo ha lanciato."""
    try:
        import ctypes
        ctypes.CDLL("libc.so.6").prctl(1, signal.SIGKILL)   # PR_SET_PDEATHSIG
    except Exception:
        pass


def risolvi(percorso):
    """Esito del solutore sul DIMACS in percorso, che poi viene cancellato."""
    try:
        r = subprocess.run([OPZ.solutore, *OPZ.opzioni, percorso], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, preexec_fn=muori_con_il_padre)
    finally:
        os.remove(percorso)
    if r.returncode == 20:
        return "UNSAT", None
    if r.returncode == 10:
        vere = {int(t) for riga in r.stdout.split(b"\n") if riga.startswith(b"v ")
                for t in riga.split()[1:] if int(t) > 0}
        return "SAT", vere
    raise RuntimeError(f"il solutore e' uscito con il codice {r.returncode}: "
                       + r.stderr.decode(errors="replace")[-2000:])


def prova(arg):
    """Il cubo i si estende a W(<=K)? Restituisce (i, K, esito, secondi, dettagli)."""
    i, K = arg
    t0 = time.time()
    percorso = os.path.join(OPZ.cartella, f"cubo{i}_K{K}.cnf")
    try:
        try:
            nv, nc, decodifica = cnf(G, CUBI[i], K, percorso)
        except SenzaVettori as e:
            return i, K, "UNSAT", time.time() - t0, f"nessun vettore ammissibile per {G.scrivi(e.args[0])}"
        esito, vere = risolvi(percorso)
        if esito == "SAT":
            errore = verifica(G, decodifica(vere), K)
            if errore:
                return i, K, "ERRORE", time.time() - t0, "il codice trovato non e' valido: " + errore
        return i, K, esito, time.time() - t0, f"{nv / 1e6:.2f} M variabili, {nc / 1e6:.2f} M clausole"
    except Exception as e:                                   # noqa: BLE001
        return i, K, "ERRORE", time.time() - t0, repr(e)
    finally:
        if os.path.exists(percorso):
            os.remove(percorso)


# ---------------------------------------------------------------------------
# Stato su file (per riprendere)
# ---------------------------------------------------------------------------

class Stato:
    def __init__(self, percorso, intestazione):
        self.percorso, self.esiti = percorso, defaultdict(dict)
        righe = []
        if os.path.exists(percorso):
            with open(percorso) as f:
                testo = f.read().splitlines()
            if not testo or json.loads(testo[0]) != intestazione:
                raise SystemExit(f"{percorso} e' lo stato di un'altra ricerca: cambia --stato")
            for riga in testo[1:]:
                try:
                    e = json.loads(riga)
                except json.JSONDecodeError:                 # riga troncata da un'interruzione
                    break
                righe.append(riga)
                self.esiti[e["K"]][e["i"]] = e["esito"]
        with open(percorso + ".tmp", "w") as f:
            f.write(json.dumps(intestazione) + "\n" + "".join(r + "\n" for r in righe))
        os.replace(percorso + ".tmp", percorso)
        self.f = open(percorso, "a")

    def scrivi(self, K, i, esito, t):
        self.esiti[K][i] = esito
        self.f.write(json.dumps({"K": K, "i": i, "esito": esito, "t": round(t, 2)}) + "\n")
        self.f.flush()


def leggi_profondo(percorso):
    """Dal log di lehmer_profondo.py: (codici su W(<=2), classi) e, per livello, le classi vive."""
    with open(percorso, errors="replace") as f:
        testo = f.read()
    m = re.search(r"codici su W\(<=2\): (\d+); gruppo di simmetrie di ordine (\d+): (\d+) classi",
                  testo)
    testa = (int(m.group(1)), int(m.group(2)), int(m.group(3))) if m else None
    livelli = {}
    for K, _u, s, d, r in re.findall(r"W\(<=(\d+)\): (\d+) UNSAT, (\d+) SAT, (\d+) divisi, "
                                     r"(\d+) rinviati", testo):
        livelli[int(K)] = int(s) if int(d) + int(r) == 0 else None
    return testa, livelli


# ---------------------------------------------------------------------------
# Controllo su codici noti
# ---------------------------------------------------------------------------

def controlla(G, file, Kmax, indice_cubi):
    """La codifica deve accettare un codice valido: lo si impone con clausole unitarie."""
    with open(file) as f:
        dati = json.load(f)
    parole = {k: ([] if k == "e" else [int(t) - 1 for t in k.split()]) for k in dati}
    K = min(Kmax, max(map(len, parole.values())))
    L = [None] * G.inizio[K + 1]
    for k, p in parole.items():
        if len(p) <= K:
            try:
                L[G.da_parola(p)] = tuple(dati[k])
            except (ValueError, KeyError, IndexError):
                return f"{file}: '{k}' non e' una parola ridotta di {G.tipo}"
    if any(v is None for v in L):
        return f"{file}: non copre tutto W(<={K})"
    pi = {}                                                  # L(s_i) = e_{pi[i]}
    for x in range(G.inizio[1], G.inizio[2]):
        v = L[x]
        if sorted(v) != [0] * (G.n - 1) + [1]:
            return f"{file}: L(s) non e' un vettore unitario per s = {G.scrivi(x)}"
        pi[G.parola[x][0]] = v.index(1)
    L = [tuple(v[pi[i]] for i in range(G.n)) for v in L]     # ora L(s_i) = e_i
    errore = verifica(G, L, K)
    if errore:
        return f"{file}: non e' un codice su W(<={K}): {errore}"
    cubo = tuple(L[G.inizio[2]:G.inizio[3]])
    if cubo not in indice_cubi:
        return f"{file}: la restrizione a W(<=2) non e' nell'elenco dei codici di W(<=2)"
    t0 = time.time()
    try:
        nv, nc, _decodifica = cnf(G, cubo, K, os.path.join(OPZ.cartella, "controllo.cnf"),
                                  imposto=L)
    except SenzaVettori as e:
        return (f"{file}: RIFIUTATO, L({G.scrivi(e.args[0])}) = {L[e.args[0]]} non e' tra i "
                f"vettori ammissibili")
    esito, _ = risolvi(os.path.join(OPZ.cartella, "controllo.cnf"))
    if esito != "SAT":
        return f"{file}: RIFIUTATO su W(<={K}): la CNF con il codice imposto e' {esito}"
    return (f"{file}: accettato su W(<={K}) (cubo {indice_cubi[cubo]}, {nv} variabili, "
            f"{nc} clausole, {time.time() - t0:.1f} s)")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def trova_solutore(scelto):
    candidati = ([scelto] if scelto else []) + [
        os.path.expanduser("~/solver/kissat-rel-4.0.4/build/kissat"), shutil.which("kissat") or ""]
    for c in candidati:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    raise SystemExit("solutore non trovato: indicalo con --solutore /percorso/kissat")


def main():
    global G, CUBI, OPZ
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", default="E7")
    p.add_argument("--fino", type=int, default=None,
                   help="ultimo livello K (default l(w0); obbligatorio se il gruppo e' grande)")
    p.add_argument("--processi", type=int, default=os.cpu_count())
    p.add_argument("--solutore", default=None, help="percorso del solutore (default kissat)")
    p.add_argument("--opzioni-solutore", default="-q")
    p.add_argument("--cartella-cnf", default=None, help="dove scrivere i DIMACS temporanei")
    p.add_argument("--stato", default=None, help="file di stato (default conferma_<tipo>.jsonl)")
    p.add_argument("--confronta", default=None, help="log di lehmer_profondo.py da confrontare")
    p.add_argument("--controlla", nargs="+", default=None,
                   help="codici noti (.json): la codifica deve accettarli; poi esce")
    a = p.parse_args()
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))

    lw0 = len(poincare(gradi(a.tipo))) - 1
    if a.fino is None:
        if sum(poincare(gradi(a.tipo))) > 200000:
            raise SystemExit(f"{a.tipo} e' grande: indica --fino")
        a.fino = lw0
    a.solutore = trova_solutore(a.solutore)
    a.opzioni = a.opzioni_solutore.split()
    a.cartella = tempfile.mkdtemp(prefix="conferma_", dir=a.cartella_cnf)
    OPZ = a
    t0 = time.time()
    try:
        G = Gruppo(a.tipo, a.fino)
        CUBI = codici_livello2(G)
        inv = inversione(G, CUBI)
        classi2 = len({min(i, inv[i]) for i in range(len(CUBI))})
        print("=" * 78)
        print(f" Conferma indipendente per {a.tipo}: codici di Lehmer su W(<=K), K fino a {G.K}")
        print(f" solutore {a.solutore} {a.opzioni_solutore}, {a.processi} processi")
        print("=" * 78)
        print(f"  W(<={G.K}): {G.inizio[-1]} elementi, livelli uguali al polinomio di Poincare' "
              f"(gradi {', '.join(map(str, gradi(a.tipo)))}); {sum(map(len, G.cop))} coperture "
              f"({time.time() - t0:.1f} s)")
        print(f"  codici su W(<=2) con L(s_i) = e_i: {len(CUBI)}, tutti da provare; classi per "
              f"l'inversione: {classi2}", flush=True)
        testa, profondo = (None, {})
        if a.confronta:
            testa, profondo = leggi_profondo(a.confronta)
            if testa:
                print(f"  lehmer_profondo: {testa[0]} codici su W(<=2), {testa[2]} classi "
                      f"(simmetrie di ordine {testa[1]}) -> "
                      + ("uguali" if (testa[0], testa[2]) == (len(CUBI), classi2) else "DIVERSI"),
                      flush=True)

        if a.controlla:
            indice = {c: i for i, c in enumerate(CUBI)}
            esiti = [controlla(G, f, G.K, indice) for f in a.controlla]
            for e in esiti:
                print("  " + e)
            print("\n Tutti accettati." if all(" accettato " in e for e in esiti)
                  else "\n ATTENZIONE: almeno un codice non e' stato accettato.")
            return

        impronta = hashlib.sha256(json.dumps(CUBI).encode()).hexdigest()[:16]
        stato = Stato(a.stato or f"conferma_{a.tipo}.jsonl",
                      {"tipo": a.tipo, "codici2": len(CUBI), "impronta": impronta})
        vivi, morti_a = list(range(len(CUBI))), None
        with mp.get_context("fork").Pool(a.processi) as pool:
            for K in range(3, G.K + 1):
                fatti = stato.esiti[K]
                da_fare = [i for i in vivi if i not in fatti]
                t1, tmax, n_fatti = time.time(), 0.0, 0
                passo = max(1, len(da_fare) // 20)
                if fatti:
                    print(f"  W(<={K}): {len(vivi) - len(da_fare)} codici gia' risolti nello "
                          "stato", flush=True)
                for i, _K, esito, t, info in pool.imap_unordered(prova, [(i, K) for i in da_fare]):
                    if esito == "ERRORE":
                        raise RuntimeError(f"cubo {i}, W(<={K}): {info}")
                    stato.scrivi(K, i, esito, t)
                    n_fatti += 1
                    tmax = max(tmax, t)
                    if t >= 30 or len(da_fare) <= 100 or n_fatti % passo == 0:
                        print(f"    W(<={K}) codice {i:>5}: {esito:<5} in {t:7.1f} s   "
                              f"({n_fatti}/{len(da_fare)})" + (f"  {info}" if info else ""),
                              flush=True)
                sat = sorted(i for i in vivi if fatti[i] == "SAT")
                insieme = set(sat)
                chiuso = all(inv[i] in insieme for i in sat)
                classi = len({min(i, inv[i]) for i in sat})
                confronto = ""
                if K in profondo:
                    confronto = (f"; lehmer_profondo {profondo[K]} -> "
                                 + ("uguale" if profondo[K] == classi else "DIVERSO")
                                 if profondo[K] is not None else "; lehmer_profondo: non confrontabile")
                print(f"  W(<={K}): {len(vivi) - len(sat)} UNSAT, {len(sat)} SAT su {len(vivi)} "
                      f"codici; classi vive {classi}; chiuso per l'inversione: "
                      f"{'si' if chiuso else 'NO'}{confronto}   ({time.time() - t1:.1f} s, "
                      f"il piu' lento {tmax:.1f} s)", flush=True)
                if not chiuso:
                    raise RuntimeError("i codici vivi non sono chiusi per l'inversione: errore")
                vivi = sat
                if not vivi:
                    morti_a = K
                    break
        print("\n" + "=" * 78)
        print(" RISPOSTA")
        print("=" * 78)
        if morti_a is not None:
            print(f" CONFERMATO: nessuno dei {len(CUBI)} codici di W(<=2) si estende a W(<={morti_a}),")
            print(f" quindi W(<={morti_a}) non ha codici e {a.tipo} non ha codici di Lehmer.")
        elif G.K == lw0:
            print(f" {a.tipo} HA codici di Lehmer: {len(vivi)} codici di W(<=2) si estendono a tutto "
                  f"il gruppo (ognuno controllato con (a)-(c)).")
        else:
            print(f" Arrivati a W(<={G.K}) con {len(vivi)} codici vivi: nessuna conclusione.")
        print(f"\n Tempo totale {(time.time() - t0) / 60:.1f} min.")
    finally:
        shutil.rmtree(a.cartella, ignore_errors=True)


if __name__ == "__main__":
    main()
