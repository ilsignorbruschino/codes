#!/usr/bin/env sage-python
"""
Verifica indipendente (via SAT) dell'esistenza di codici di Lehmer nel senso della
Definizione 2.4 di arXiv:2509.20981 (Sentinelli–Zatti, "A weak Lehmer code for type F4").

Definizione 2.4. Sia (W,S) un sistema di Coxeter con r = |S|. Una mappa L: W -> N^r
iniettiva e rank-preserving (|L(w)| = l(w)) e' un codice di Lehmer se Im(L) e' un ideale
d'ordine di N^r e L^{-1}: Im(L) -> (W, Bruhat) preserva l'ordine.

Restrizione per lunghezza. Se L e' un codice di Lehmer di W, la sua restrizione a
W(<=K) = {w : l(w) <= K} soddisfa le stesse condizioni (l'immagine e' Im(L) intersecato
con i vettori di grado <= K, che e' ancora un ideale). Quindi:
    "nessun codice su W(<=K)"  ==>  "nessun codice su W".
Al contrario, "esiste un codice su W(<=K)" NON implica nulla su W.

Codifica SAT:
  - variabili x[w,m] per w in W(<=K) e m in N^r con |m| = l(w) (solo le coppie ammissibili,
    vedi sotto);
  - ogni w riceve esattamente un m;                             (funzione)
  - ogni m e' usato da al piu' un w;                            (iniettivita')
  - se x[w,m] e m_j > 0, allora m - e_j e' il codice di qualche v con l(v) = l(w)-1
    e v <= w in Bruhat.                                         (ideale + monotonia)
L'ultima condizione sulle sole coperture m - e_j < m basta: per induzione sul grado
l'immagine e' un ideale, e ogni relazione x <= y in N^r e' una catena di coperture che
resta dentro l'ideale, quindi la monotonia segue per transitivita' dell'ordine di Bruhat.
Le coperture di Bruhat sono calcolate con bruhat_lower_covers di Sage e controllate con
bruhat_le (su tutti gli elementi, o su un campione per i gruppi grandi).

Normalizzazione: L(s_i) = e_i. E' lecita perche' i |S| elementi di lunghezza 1 devono
andare iniettivamente sui |S| vettori unitari, e permutare le coordinate preserva tutte
le condizioni. Con --senza-normalizzazione la si omette.

Potature (tutte condizioni NECESSARIE, quindi non cambiano la risposta; si disattivano
con --senza-potature per controllarlo):
  (P1) supporto: se m_j > 0 allora s_j <= w. Infatti e_j <= m sta nell'immagine (ideale),
       e L^{-1}(e_j) = s_j <= w per monotonia. Vale solo con la normalizzazione.
  (P2) scatola per ranghi: la scatola [0,m] sta nell'immagine e L^{-1} la manda
       iniettivamente, preservando il rango, dentro [e,w]. Quindi per ogni t:
       #{m' <= m : |m'| = t} <= #{v <= w : l(v) = t}.

Ogni modello trovato viene decodificato e ricontrollato direttamente sulla definizione
(tutte le coppie, non solo le coperture).

Uso:
  sage verifica_sat_lehmer.py                              # suite completa (controlli + F4)
  sage verifica_sat_lehmer.py --tipo F4 --lunghezza 9
  sage verifica_sat_lehmer.py --tipo E6 --incrementale 8   # prova K = 2, 3, ..., 8
  sage verifica_sat_lehmer.py --tipo B3 --solver cbc
"""

from sage.all import CoxeterGroup, CartanType, SAT

import argparse
import itertools
import random
import resource
import time


# ---------------------------------------------------------------------------
# Gruppo, livelli e coperture di Bruhat
# ---------------------------------------------------------------------------

def gruppo(tipo):
    ct = CartanType([tipo[0], int(tipo[1:])])
    try:
        return CoxeterGroup(ct, implementation="permutation")
    except Exception:
        return CoxeterGroup(ct, implementation="matrix")


def livelli(W, K):
    """Elementi di lunghezza <= K raggruppati per lunghezza, generati in ampiezza
    (moltiplicando a destra per le riflessioni semplici che allungano), senza
    enumerare tutto W. liv[1] e' nell'ordine di W.index_set()."""
    S = W.simple_reflections()
    I = list(W.index_set())
    if K is None:
        K = W.long_element().length()
    liv = [[W.one()]]
    for k in range(1, K + 1):
        visti, nuovo = set(), []
        for w in liv[-1]:
            for i in I:
                if not w.has_right_descent(i):
                    u = w * S[i]
                    if u not in visti:
                        visti.add(u)
                        nuovo.append(u)
        if not nuovo:
            break
        liv.append(nuovo)
    return liv


def coperture_inferiori(liv, campione=None, seme=0):
    """cop[k][i] = indici (in liv[k-1]) delle coperture inferiori di liv[k][i] in Bruhat.

    Calcolate con bruhat_lower_covers e confrontate con bruhat_le: su tutti gli elementi
    se campione e' None, altrimenti su `campione` elementi casuali per livello.
    """
    rnd = random.Random(seme)
    cop = [[]]
    for k in range(1, len(liv)):
        pos = {v: j for j, v in enumerate(liv[k - 1])}
        riga = [sorted(pos[v] for v in w.bruhat_lower_covers()) for w in liv[k]]
        da_controllare = (range(len(liv[k])) if campione is None
                          else rnd.sample(range(len(liv[k])), min(campione, len(liv[k]))))
        for i in da_controllare:
            w = liv[k][i]
            assert riga[i] == [j for j, v in enumerate(liv[k - 1]) if v.bruhat_le(w)]
        cop.append(riga)
    return cop


def intervalli(liv, cop):
    """Intervalli inferiori [e,w] come bitmask sugli indici globali, piu' le maschere
    dei livelli: v <= w  <=>  il bit di v e' acceso in low[k][i]."""
    offset = list(itertools.accumulate([0] + [len(l) for l in liv]))
    low = [[1]]
    for k in range(1, len(liv)):
        riga = []
        for i in range(len(liv[k])):
            mask = 1 << (offset[k] + i)
            for j in cop[k][i]:
                mask |= low[k - 1][j]
            riga.append(mask)
        low.append(riga)
    maschere = [((1 << len(liv[k])) - 1) << offset[k] for k in range(len(liv))]
    return low, maschere, offset


def monomi(grado, r):
    """Tutti i vettori di N^r di grado dato."""
    return [tuple(b - a - 1 for a, b in zip((-1,) + c, c + (grado + r - 1,)))
            for c in itertools.combinations(range(grado + r - 1), r - 1)]


def ranghi_scatola(m):
    """Coefficienti di prod_j [m_j + 1]_q: numero di m' <= m per ogni grado."""
    coeff = [1]
    for a in m:
        nuovo = [0] * (len(coeff) + a)
        for t, c in enumerate(coeff):
            for s in range(a + 1):
                nuovo[t + s] += c
        coeff = nuovo
    return coeff


# ---------------------------------------------------------------------------
# Coppie ammissibili (w, m)
# ---------------------------------------------------------------------------

def ammissibili(liv, low, maschere, offset, r, normalizza, potature):
    """amm[k][i] = lista dei monomi m ammessi per liv[k][i]."""
    mon = [monomi(k, r) for k in range(len(liv))]
    if not potature:
        return [[list(mon[k]) for _ in liv[k]] for k in range(len(liv))]
    scatole = [{m: ranghi_scatola(m) for m in mon[k]} for k in range(len(liv))]
    # bit globale di s_j: con la normalizzazione L(s_j) = e_j, s_j = liv[1][j]
    bit_s = [1 << (offset[1] + j) for j in range(len(liv[1]))] if len(liv) > 1 else []
    amm = []
    for k in range(len(liv)):
        riga = []
        for i in range(len(liv[k])):
            L = low[k][i]
            ranghi_w = [(L & maschere[t]).bit_count() for t in range(k + 1)]
            ok = []
            for m in mon[k]:
                if normalizza and any(m[j] and not (L & bit_s[j]) for j in range(r)):
                    continue                                             # (P1)
                if any(b > c for b, c in zip(scatole[k][m], ranghi_w)):
                    continue                                             # (P2)
                ok.append(m)
            riga.append(ok)
        amm.append(riga)
    return amm


# ---------------------------------------------------------------------------
# Codifica CNF
# ---------------------------------------------------------------------------

class CNF:
    def __init__(self):
        self.nvars = 0
        self.clausole = []

    def nuova(self):
        self.nvars += 1
        return self.nvars

    def aggiungi(self, c):
        self.clausole.append(list(c))

    def falso(self):
        v = self.nuova()
        self.aggiungi([v])
        self.aggiungi([-v])

    def al_piu_uno(self, lits):
        """Codifica sequenziale di Sinz: al piu' uno tra lits."""
        n = len(lits)
        if n <= 6:
            for a, b in itertools.combinations(lits, 2):
                self.aggiungi((-a, -b))
            return
        s = [self.nuova() for _ in range(n - 1)]
        self.aggiungi((-lits[0], s[0]))
        for i in range(1, n - 1):
            self.aggiungi((-lits[i], s[i]))
            self.aggiungi((-s[i - 1], s[i]))
            self.aggiungi((-lits[i], -s[i - 1]))
        self.aggiungi((-lits[n - 1], -s[n - 2]))


def codifica(liv, cop, amm, r, normalizza):
    cnf = CNF()
    x = {}                                   # (k, i, m) -> variabile
    per_monomio = {}                         # m -> variabili che lo usano
    for k in range(len(liv)):
        for i in range(len(liv[k])):
            for m in amm[k][i]:
                v = x[(k, i, m)] = cnf.nuova()
                per_monomio.setdefault(m, []).append(v)

    for k in range(len(liv)):
        for i in range(len(liv[k])):
            lits = [x[(k, i, m)] for m in amm[k][i]]
            if not lits:                     # nessun monomio possibile: insoddisfacibile
                cnf.falso()
                continue
            cnf.aggiungi(lits)               # almeno uno
            cnf.al_piu_uno(lits)             # al piu' uno
            if k == 0:
                continue
            for m in amm[k][i]:
                for j in range(r):
                    if m[j] == 0:
                        continue
                    c = m[:j] + (m[j] - 1,) + m[j + 1:]
                    cnf.aggiungi([-x[(k, i, m)]]
                                 + [x[(k - 1, v, c)] for v in cop[k][i] if (k - 1, v, c) in x])
    for lits in per_monomio.values():        # iniettivita'
        cnf.al_piu_uno(lits)

    if normalizza and len(liv) > 1:
        # i |S| elementi di lunghezza 1 vanno sui vettori unitari (una biiezione qualsiasi)
        assert len(liv[1]) == r
        for i in range(r):
            m = tuple(int(t == i) for t in range(r))
            if (1, i, m) in x:
                cnf.aggiungi([x[(1, i, m)]])
            else:
                cnf.falso()
    return cnf, x


# ---------------------------------------------------------------------------
# Risoluzione e verifica del modello
# ---------------------------------------------------------------------------

def risolvi(cnf, solver):
    """Restituisce l'insieme delle variabili vere, oppure None se insoddisfacibile."""
    if solver == "picosat":
        import pycosat                       # picosat in memoria, senza file DIMACS
        sol = pycosat.solve(cnf.clausole)
        return None if sol == "UNSAT" else {v for v in sol if v > 0}
    S = SAT(solver=solver)
    for c in cnf.clausole:
        S.add_clause(tuple(c))
    sol = S()
    return None if sol is False else {v for v in range(1, len(sol)) if sol[v]}


def risolvi_milp(liv, cop, amm, r, normalizza):
    """Stesso problema come programma lineare intero 0/1 (CBC), senza passare dalla CNF."""
    from sage.numerical.mip import MixedIntegerLinearProgram, MIPSolverException
    p = MixedIntegerLinearProgram(solver="Coin", maximization=False)
    X = p.new_variable(binary=True)
    chiavi = {(k, i, m) for k in range(len(liv)) for i in range(len(liv[k])) for m in amm[k][i]}
    per_monomio = {}
    for (k, i, m) in chiavi:
        per_monomio.setdefault(m, []).append((k, i, m))
    for k in range(len(liv)):
        for i in range(len(liv[k])):
            p.add_constraint(p.sum(X[(k, i, m)] for m in amm[k][i]) == 1)
            if k == 0:
                continue
            for m in amm[k][i]:
                for j in range(r):
                    if m[j] > 0:
                        c = m[:j] + (m[j] - 1,) + m[j + 1:]
                        p.add_constraint(X[(k, i, m)] <= p.sum(
                            X[(k - 1, v, c)] for v in cop[k][i] if (k - 1, v, c) in chiavi))
    for lista in per_monomio.values():
        p.add_constraint(p.sum(X[t] for t in lista) <= 1)
    if normalizza and len(liv) > 1:
        for i in range(r):
            p.add_constraint(X[(1, i, tuple(int(t == i) for t in range(r)))] == 1)
    p.set_objective(None)
    try:
        p.solve()
    except MIPSolverException as e:
        if "infeasible" in str(e).lower():
            return None, len(chiavi), p.number_of_constraints()
        raise
    phi = {(k, i): m for (k, i, m), val in p.get_values(X).items() if val > 0.5}
    return phi, len(chiavi), p.number_of_constraints()


def verifica_codice(liv, low, offset, phi, r, campione=2000, seme=0):
    """Controllo diretto della Definizione 2.4 sul codice trovato, su tutte le coppie.

    L'ordine di Bruhat e' letto dagli intervalli [e,w]; in piu' un campione di coppie
    confrontabili viene ricontrollato con bruhat_le.
    """
    elementi = [(k, i) for k in range(len(liv)) for i in range(len(liv[k]))]
    assert set(phi) == set(elementi), "non e' una funzione su tutto W(<=K)"
    immagine = set(phi.values())
    assert len(immagine) == len(elementi), "non iniettiva"
    assert all(sum(phi[(k, i)]) == k for (k, i) in elementi), "non rank-preserving"
    for m in immagine:
        for j in range(r):
            if m[j] > 0:
                assert m[:j] + (m[j] - 1,) + m[j + 1:] in immagine, "l'immagine non e' un ideale"
    confrontabili = []
    for a in elementi:
        pa = phi[a]
        for b in elementi:
            if b[0] >= a[0] and all(p <= q for p, q in zip(pa, phi[b])):
                assert low[b[0]][b[1]] >> (offset[a[0]] + a[1]) & 1, "l'inversa non e' monotona"
                confrontabili.append((a, b))
    rnd = random.Random(seme)
    for a, b in rnd.sample(confrontabili, min(campione, len(confrontabili))):
        assert liv[a[0]][a[1]].bruhat_le(liv[b[0]][b[1]]), "l'inversa non e' monotona"
    return True


def prepara(tipo, K, campione_bruhat):
    W = gruppo(tipo)
    liv = livelli(W, K)
    cop = coperture_inferiori(liv, campione_bruhat)
    low, maschere, offset = intervalli(liv, cop)
    return W, liv, cop, low, maschere, offset


def esegui(tipo, K, solver, normalizza=True, potature=True, campione_bruhat=None,
           preparato=None, verboso=True):
    t0 = time.perf_counter()
    W, liv, cop, low, maschere, offset = preparato or prepara(tipo, K, campione_bruhat)
    if K is not None:
        liv, cop, low = liv[:K + 1], cop[:K + 1], low[:K + 1]
    K = len(liv) - 1
    r = W.rank()
    amm = ammissibili(liv, low, maschere, offset, r, normalizza, potature)
    if solver == "cbc":
        t1 = time.perf_counter()
        phi, nvars, nclausole = risolvi_milp(liv, cop, amm, r, normalizza)
        t2 = time.perf_counter()
        sat = phi is not None
    else:
        cnf, x = codifica(liv, cop, amm, r, normalizza)
        nvars, nclausole = cnf.nvars, len(cnf.clausole)
        t1 = time.perf_counter()
        vere = risolvi(cnf, solver)
        t2 = time.perf_counter()
        del cnf
        sat = vere is not None
        if sat:
            phi = {(k, i): m for (k, i, m), v in x.items() if v in vere}
    if sat:
        verifica_codice(liv, low, offset, phi, r)
    risultato = dict(tipo=tipo, K=K, ordine_W=W.cardinality(), elementi=sum(map(len, liv)),
                     normalizzato=normalizza, potature=potature, solver=solver,
                     variabili=nvars, clausole=nclausole, sat=sat,
                     t_costruzione=t1 - t0, t_solver=t2 - t1,
                     memoria_gb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**30)
    if verboso:
        stampa(risultato)
    return risultato


def stampa(r):
    esito = "SAT (codice trovato e verificato)" if r["sat"] else "UNSAT (nessun codice)"
    print(f"{r['tipo']:>3}  l<={r['K']:<2}  elementi {r['elementi']:>5}/{r['ordine_W']:<5}  "
          f"{'norm' if r['normalizzato'] else 'libero'} {'pot' if r['potature'] else 'nopot'}  "
          f"{r['solver']:<7}  var {r['variabili']:>8}  clausole {r['clausole']:>9}  "
          f"costr {r['t_costruzione']:6.1f}s  solver {r['t_solver']:7.1f}s  "
          f"mem {r['memoria_gb']:4.1f}GB  {esito}", flush=True)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

SUITE = [
    # (tipo, K, solver, normalizza, potature, esito atteso)
    # controlli positivi: il codice deve esistere (gruppo intero)
    ("A3", None, "picosat", True, True, True),
    ("B3", None, "picosat", True, True, True),
    ("D4", None, "picosat", True, True, True),
    ("B4", None, "picosat", True, True, True),
    # F4: fino a lunghezza 8 deve esistere, fino a 9 no
    ("F4", 8, "picosat", True, True, True),
    ("F4", 9, "picosat", True, True, False),
    # le potature non cambiano la risposta
    ("B4", None, "picosat", True, False, True),
    ("F4", 8, "picosat", True, False, True),
    ("F4", 9, "picosat", True, False, False),
    # stessa domanda come programma lineare intero (CBC), solo sui casi piccoli
    ("A3", None, "cbc", True, True, True),
    ("B3", None, "cbc", True, True, True),
]


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tipo", help="tipo di Coxeter, es. F4, E6, B3, D4")
    p.add_argument("--lunghezza", type=int, default=None,
                   help="restringe a W(<=K); default: tutto il gruppo")
    p.add_argument("--incrementale", type=int, metavar="KMAX", default=None,
                   help="prova K = 2, ..., KMAX e si ferma al primo UNSAT")
    p.add_argument("--solver", default="picosat",
                   help="picosat (incluso in Sage), cbc (MILP), kissat/glucose se installati")
    p.add_argument("--senza-normalizzazione", action="store_true",
                   help="non fissare L(s_i) = e_i (disattiva anche la potatura P1)")
    p.add_argument("--senza-potature", action="store_true",
                   help="disattiva le potature P1 e P2")
    p.add_argument("--campione-bruhat", type=int, default=None,
                   help="controlla le coperture con bruhat_le solo su N elementi per livello "
                        "(default: tutti; per E6 conviene ~200)")
    a = p.parse_args()
    norm, pot = not a.senza_normalizzazione, not a.senza_potature

    if a.tipo and a.incrementale:
        t0 = time.perf_counter()
        preparato = prepara(a.tipo, a.incrementale, a.campione_bruhat)
        print(f"preparazione di {a.tipo} fino a lunghezza {a.incrementale}: "
              f"{time.perf_counter() - t0:.1f}s", flush=True)
        for K in range(2, a.incrementale + 1):
            r = esegui(a.tipo, K, a.solver, norm, pot, preparato=preparato)
            if not r["sat"]:
                print(f"\n{a.tipo}: nessun codice di Lehmer gia' su W(<={K}), "
                      f"quindi nessun codice su {a.tipo}.")
                return
        print(f"\n{a.tipo}: esiste un codice su W(<={a.incrementale}); "
              "questo NON dice nulla sul gruppo intero.")
        return

    if a.tipo:
        esegui(a.tipo, a.lunghezza, a.solver, norm, pot, a.campione_bruhat)
        return

    errori = 0
    for tipo, K, solver, n, pt, atteso in SUITE:
        r = esegui(tipo, K, solver, n, pt)
        if r["sat"] != atteso:
            errori += 1
            print(f"   ^^^ ATTESO {'SAT' if atteso else 'UNSAT'}")
    print("\nTutti i risultati coincidono con le attese." if errori == 0
          else f"\n{errori} risultati diversi dalle attese!")


if __name__ == "__main__":
    main()
