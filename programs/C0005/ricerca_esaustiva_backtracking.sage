# Ricerca esaustiva di un CODICE DI LEHMER MONOTONO su un gruppo di Coxeter finito.
#
# Un codice di Lehmer monotono e' una biiezione  phi : W -> D  su un ideale d'ordine D di N^r (r = rango)
# che preserva la lunghezza (|phi(w)| = l(w)) e la cui inversa e' un morfismo di poset:
#        x <= phi(w)  (componente per componente)   ==>   phi^{-1}(x) <= w  (ordine di Bruhat).
# A meno di permutare le coordinate si puo' supporre phi(s_i) = e_i.
#
# Metodo: backtracking livello per livello. Agli elementi di lunghezza k si assegnano monomi distinti di
# grado k tali che ogni copertura inferiore m - e_j sia gia' il codice di un elemento <= w: questo garantisce
# che D sia un ideale d'ordine e la monotonia. Potature (tutte necessarie): la scatola [0, phi(w)] deve essere
# contenuta in phi([e,w]), quindi prod_j (phi(w)_j + 1) <= |[e,w]|; e ogni elemento del livello successivo
# deve avere almeno un candidato. La ricerca e' completa: "NON ESISTE" e' una dimostrazione.
#
# Uso in Sage:
#     load("monotone_lehmer_code_search.sage")
#     search(['B',3])        # codice trovato e verificato
#     search(['F',4])        # nessun codice (circa 5 milioni di nodi; qualche minuto)
#     search(['H',3])        # tipi non cristallografici: implementazione a matrici (senza chevie)
# Opzioni: timelimit (secondi), verbose.

import time
from sage.all import CoxeterGroup, CartanType

def make_group(cartan_type):
    ct = CartanType(cartan_type)
    if ct.is_crystallographic():
        try:
            return CoxeterGroup(ct, implementation='permutation')
        except Exception:
            pass
    return CoxeterGroup(ct, implementation='matrix')

def search(cartan_type, timelimit=3600, verbose=True):
    W = make_group(cartan_type)
    elems = list(W)
    for w in elems:
        try: w.set_immutable()
        except AttributeError: pass
    N = len(elems); r = W.rank()
    idx = {w: i for i, w in enumerate(elems)}
    length = [w.length() for w in elems]
    gens = [idx[s] for s in W.simple_reflections()]
    if verbose:
        print("%s: ordine %d, rango %d" % (cartan_type, N, r))
    # intervalli inferiori di Bruhat (come insiemi di indici), via sottoparole di una parola ridotta
    lower = [None] * N
    e = idx[W.one()]
    for x in range(N):
        word = elems[x].reduced_word()
        I = {e}
        for i in word:
            s = W.simple_reflection(i)
            new = set()
            for v in I:
                u = elems[v] * s
                try: u.set_immutable()
                except AttributeError: pass
                new.add(idx[u])
            I |= new
        lower[x] = I
    bylen = {}
    for x in range(N): bylen.setdefault(length[x], []).append(x)
    maxlen = max(length)
    if verbose:
        print("elementi per lunghezza:", [len(bylen[k]) for k in range(maxlen + 1)])
    phi = {e: (0,) * r}; code_of = {(0,) * r: e}
    for pos, w in enumerate(gens):                       # simmetria: phi(s_i) = e_i
        m = tuple(1 if t == pos else 0 for t in range(r)); phi[w] = m; code_of[m] = w
    nodes = [0]; best = [1]; t0 = time.time()

    def candidates(w, k):
        cands = set(); low = lower[w]
        for v in low:
            if length[v] == k - 1:
                m = phi[v]
                for i in range(r):
                    mm = list(m); mm[i] += 1; mm = tuple(mm)
                    if mm in code_of: continue
                    ok = True
                    for j in range(r):
                        if mm[j] > 0:
                            c = list(mm); c[j] -= 1; c = tuple(c)
                            if c not in code_of or code_of[c] not in low:
                                ok = False; break
                    if ok:
                        box = 1
                        for t in mm: box *= t + 1
                        if box <= len(low): cands.add(mm)
        return cands

    def level(k, order, pos):
        nodes[0] += 1
        if time.time() - t0 > timelimit: raise TimeoutError
        if pos == len(order):
            best[0] = max(best[0], k)
            if k == maxlen: return True
            for w2 in bylen[k + 1]:                      # forward check
                if not candidates(w2, k + 1): return False
            return start_level(k + 1)
        w = order[pos]
        for m in sorted(candidates(w, k)):
            phi[w] = m; code_of[m] = w
            if level(k, order, pos + 1): return True
            del phi[w]; del code_of[m]
        return False

    def start_level(k):
        ws = sorted(bylen[k], key=lambda w: len(candidates(w, k)))   # prima i piu' vincolati
        return level(k, ws, 0)

    try:
        ok = start_level(2) if maxlen >= 2 else True
    except TimeoutError:
        print("timeout dopo %d nodi; livello piu' profondo completato: %d" % (nodes[0], best[0]))
        return None
    if not ok:
        print("%s: NON ESISTE alcun codice di Lehmer monotono (nodi %d; livello piu' profondo completato: %d)"
              % (cartan_type, nodes[0], best[0]))
        return False
    # verifica completa del codice trovato
    D = set(phi.values()); assert len(D) == N
    leq = lambda a, b: all(x <= y for x, y in zip(a, b))
    assert all(sum(phi[w]) == length[w] for w in phi)
    assert all(all(tuple(m[t] - (1 if t == j else 0) for t in range(r)) in D for j in range(r) if m[j] > 0) for m in D)
    assert all(code_of[x] in lower[w] for w in phi for x in D if leq(x, phi[w]))
    print("%s: codice di Lehmer monotono TROVATO e verificato (nodi %d); elemento massimo dell'immagine: %s"
          % (cartan_type, nodes[0], max(D, key=sum)))
    if verbose:
        for k in range(maxlen + 1):
            print("  lunghezza %2d:" % k, sorted(phi[w] for w in bylen[k]))
    return phi
