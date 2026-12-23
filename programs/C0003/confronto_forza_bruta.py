"""
Controllo esaustivo della codifica di conferma_non_esistenza.py su gruppi piccoli.

Per ogni cubo e ogni K confronta:
  - i codici su W(<=K) che estendono il cubo, trovati a forza bruta direttamente da (a)-(c),
    con gruppo e coperture di Sage (indipendenti da conferma);
  - i modelli della CNF di conferma (cnf()), proiettati sulle variabili x(w, v), contati con
    pycosat e clausole di blocco.
Se la CNF escludesse un codice valido (UNSAT sbagliati), il conteggio SAT sarebbe piu' piccolo.
Controlla anche che codici_livello2() dia esattamente i codici di W(<=2) trovati a forza bruta,
e che le coperture di conferma siano quelle di Sage.
Oltre il tetto --cap si conta solo fino al tetto: il confronto vale se entrambe le parti lo
raggiungono. --guasta toglie apposta una copertura dalla CNF (prova di sensibilita': devono
comparire righe DIVERSI).
Uso (da questa cartella, con Sage):
  sage -python confronto_forza_bruta.py --tipo F4 --fino 9 --cap 100
  sage -python confronto_forza_bruta.py --tipo A3 --cap 200 --guasta
"""
import argparse
import os
import sys
import tempfile
import time

CARTELLA = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, CARTELLA)
import conferma_non_esistenza as C  # noqa: E402
import pycosat  # noqa: E402
from sage.all import CoxeterGroup  # noqa: E402


def gruppo_sage(tipo, K):
    W = CoxeterGroup([tipo[0], int(tipo[1:])])
    s = W.simple_reflections()
    I = list(W.index_set())
    livelli, visti = [[W.one()]], {W.one()}
    for k in range(K):
        nuovo = []
        for w in livelli[-1]:
            for i in I:
                v = w * s[i]
                if v not in visti and v.length() == k + 1:
                    visti.add(v)
                    nuovo.append(v)
        if not nuovo:
            break
        livelli.append(nuovo)
    return I, livelli


def su(v, j):
    return v[:j] + (v[j] + 1,) + v[j + 1:]


def giu(v, j):
    return v[:j] + (v[j] - 1,) + v[j + 1:]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--tipo", required=True)
    p.add_argument("--fino", type=int, default=None)
    p.add_argument("--cap", type=int, default=3000)
    p.add_argument("--max-cubi", type=int, default=None)
    p.add_argument("--guasta", action="store_true")
    a = p.parse_args()
    t0 = time.time()
    lw0 = len(C.poincare(C.gradi(a.tipo))) - 1
    K = min(a.fino or lw0, lw0)
    G = C.Gruppo(a.tipo, K)
    n = G.n
    I, livelli = gruppo_sage(a.tipo, K)

    # 1. Corrispondenza Sage -> conferma e coperture
    ids, copS = {}, {}
    for liv in livelli:
        for w in liv:
            x = G.da_parola([I.index(i) for i in w.reduced_word()])
            ids[w] = x
    assert len(set(ids.values())) == len(ids) == G.inizio[K + 1], "corrispondenza non biiettiva"
    for w, x in ids.items():
        assert G.lung[x] == w.length()
        copS[x] = sorted(ids[u] for u in w.bruhat_lower_covers())
    diverse = sum(copS[x] != G.cop[x] for x in copS)
    print(f"{a.tipo} W(<={K}): {len(ids)} elementi; coperture Sage = conferma: "
          f"{'si' if diverse == 0 else f'NO ({diverse} diverse)'}", flush=True)
    if a.guasta:                      # prova di sensibilita': la CNF perde una copertura
        x = G.inizio[4]
        print(f"  GUASTO VOLUTO: tolta la copertura {G.scrivi(G.cop[x][-1])} di {G.scrivi(x)} "
              f"dalla CNF (la forza bruta usa ancora quelle di Sage)", flush=True)
        G.cop[x] = G.cop[x][:-1]

    # 2. Codici di W(<=2) a forza bruta, da (a)-(c), con le coperture di Sage
    L = {0: (0,) * n}
    for x in range(G.inizio[1], G.inizio[2]):
        L[x] = C.unita(n, G.parola[x][0])
    liv2 = list(range(G.inizio[2], G.inizio[3]))
    tutti2 = []

    def candidati(x, usati):
        D = {L[u] for u in copS[x]}
        cand = sorted({su(d, j) for d in D for j in range(n)})
        return [v for v in cand if v not in usati
                and all(v[j] == 0 or giu(v, j) in D for j in range(n))]

    def rec2(t, usati):
        if t == len(liv2):
            tutti2.append(tuple(L[x] for x in liv2))
            return
        x = liv2[t]
        for v in candidati(x, usati):
            L[x] = v
            usati.add(v)
            rec2(t + 1, usati)
            usati.discard(v)
        L.pop(x, None)

    rec2(0, set())
    CUBI = C.codici_livello2(G)
    print(f"  codici di W(<=2): forza bruta {len(tutti2)}, codici_livello2 {len(CUBI)}, "
          f"insiemi uguali: {'si' if set(tutti2) == set(CUBI) and len(set(CUBI)) == len(CUBI) else 'NO'}",
          flush=True)

    # 3. Per ogni cubo e K: estensioni a forza bruta contro modelli della CNF
    cartella = tempfile.mkdtemp(prefix="fb_")
    cubi = list(range(len(CUBI)))[:a.max_cubi]
    confronti = uguali = troncati = 0
    for K1 in range(3, K + 1):
        elems = list(range(G.inizio[3], G.inizio[K1 + 1]))
        tot_bf = tot_sat = 0
        for ci in cubi:
            for t, x in enumerate(liv2):
                L[x] = CUBI[ci][t]
            # forza bruta
            trovati = set()
            usati = {k: set() for k in range(3, K1 + 1)}

            def rec(t):
                if len(trovati) >= a.cap:
                    return
                if t == len(elems):
                    trovati.add(tuple(L[x] for x in elems))
                    return
                x = elems[t]
                k = G.lung[x]
                for v in candidati(x, usati[k]):
                    L[x] = v
                    usati[k].add(v)
                    rec(t + 1)
                    usati[k].discard(v)
                L.pop(x, None)

            rec(0)
            # SAT
            percorso = os.path.join(cartella, "f.cnf")
            modelli = set()
            try:
                nv, nc, dec = C.cnf(G, CUBI[ci], K1, percorso)
            except C.SenzaVettori:
                dec = None
            if dec is not None:
                with open(percorso) as f:
                    clausole = [list(map(int, r.split()[:-1])) for r in f
                                if r.strip() and r[0] not in "cp"]
                assert len(clausole) == nc
                chiusura = dict(zip(dec.__code__.co_freevars,
                                    (c.cell_contents for c in dec.__closure__)))
                Nx = len(chiusura["var"])
                while len(modelli) < a.cap:
                    sol = pycosat.solve(clausole)
                    if sol == "UNSAT":
                        break
                    Lm = dec({l for l in sol if l > 0})
                    err = C.verifica(G, Lm, K1)
                    assert err is None, err
                    codice = tuple(Lm[x] for x in elems)
                    assert codice not in modelli
                    modelli.add(codice)
                    clausole.append([-l for l in sol if 0 < l <= Nx])
            confronti += 1
            if len(trovati) < a.cap and len(modelli) < a.cap:
                if trovati == modelli:
                    uguali += 1
                else:
                    print(f"  DIVERSI: cubo {ci}, W(<={K1}): forza bruta {len(trovati)}, "
                          f"CNF {len(modelli)}; mancano nella CNF {len(trovati - modelli)}, "
                          f"in piu' nella CNF {len(modelli - trovati)}", flush=True)
            elif len(trovati) >= a.cap and len(modelli) >= a.cap:
                troncati += 1
            else:
                print(f"  DIVERSI (troncato): cubo {ci}, W(<={K1}): forza bruta "
                      f"{len(trovati)}, CNF {len(modelli)}", flush=True)
            tot_bf += len(trovati)
            tot_sat += len(modelli)
        print(f"  W(<={K1}): {len(cubi)} cubi, codici trovati: forza bruta {tot_bf}, "
              f"CNF {tot_sat}  ({time.time() - t0:.0f} s)", flush=True)
    print(f"  confronti {confronti}: uguali {uguali}, troncati al tetto {a.cap} (contati >= tetto "
          f"da entrambe le parti) {troncati}, diversi {confronti - uguali - troncati}")


if __name__ == "__main__":
    main()
