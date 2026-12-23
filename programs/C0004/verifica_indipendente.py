#!/usr/bin/env python3
"""Verifica indipendente di un codice di Lehmer (Definizione 2.4 di arXiv:2509.20981).

    python3 verifica_indipendente.py codice_E6_l36_estensione.json --tipo E6

Non usa Sage ne' gli script della ricerca SAT. Il gruppo di Weyl e' costruito dalla matrice di
Cartan, come gruppo di permutazioni delle radici; l'ordine di Bruhat e' ricavato dalle riflessioni.
Basta Python 3, senza pacchetti esterni.

Il file e' un dizionario {parola ridotta: monomio}, nel formato salvato da lehmer_profondo.py e
lehmer_estendi.py. La parola ha gli indici separati da spazi, con la numerazione di Bourbaki (quella
di Sage), ed "e" e' l'identita'. Se le parole hanno lunghezza al piu' K, il file deve contenere
esattamente W(<=K); con K = l(w0) si verifica il gruppo intero.

Si controlla tutto, senza campioni:
  1. ogni parola e' ridotta e parole diverse danno elementi diversi, cioe' tutto W(<=K);
  2. L(w) ha r coordinate intere >= 0 e |L(w)| = l(w);
  3. L e' iniettiva;
  4. l'immagine e' un ideale d'ordine di N^r: se m sta nell'immagine e m_j > 0, anche m - e_j;
  5. L^-1 e' monotona: per ogni coppia con L(u) <= L(w), coordinata per coordinata, vale u <= w
     nell'ordine di Bruhat. Per ogni w si confrontano due insiemi, come maschere di bit:
        B(w) = {u : L(u) <= L(w)} = {w} U B(L^-1(L(w) - e_j)) per i j con L(w)_j > 0,
        I(w) = [e, w]             = {w} U I(v) per le coperture v = w t, t riflessione,
                                     l(v) = l(w) - 1,
     e si richiede B(w) contenuto in I(w). La prima formula vale perche' l'immagine e' un ideale
     (punto 4), la seconda perche' l'ordine di Bruhat e' graduato.
La somma delle |B(w)| conta le coppie (u, w) con L(u) <= L(w), u = w compreso: e' lo stesso numero
di "coppie confrontabili" stampato dagli script della ricerca.

Con --locale il punto 5 si sostituisce con il criterio locale, che non usa le maschere di bit
(per E7 servirebbero circa 0,5 TB):
  5'. per ogni w e ogni j con L(w)_j > 0, L^-1(L(w) - e_j) e' una copertura inferiore di w.
E' equivalente al punto 5, dati i punti 1-4. Se x <= L(w), si va da L(w) a x togliendo un e_j alla
volta; ogni vettore della catena sta nell'immagine (punto 4) e, per 5', la sua controimmagine e'
coperta dalla precedente: per transitivita' L^-1(x) <= w. Viceversa, 5 applicato a x = L(w) - e_j,
con l(L^-1(x)) = l(w) - 1, da' 5'. Il numero di coppie confrontabili e' allora la somma dei
prod_j (L(w)_j + 1): sotto L(w) ci sono prod_j (L(w)_j + 1) vettori, tutti nell'immagine.
"""
import argparse
import json
import sys
import time

conta_bit = getattr(int, "bit_count", None) or (lambda x: bin(x).count("1"))   # Python < 3.10


def diagramma(tipo):
    """Rango e archi (i, j, m_ij) del diagramma di Coxeter, numerati come in Bourbaki e in Sage."""
    serie, n = tipo[0].upper(), int(tipo[1:])
    if serie == "A" and n >= 1:
        archi = [(i, i + 1, 3) for i in range(1, n)]
    elif serie in "BC" and n >= 2:
        archi = [(i, i + 1, 3) for i in range(1, n - 1)] + [(n - 1, n, 4)]
    elif serie == "D" and n >= 4:
        archi = [(i, i + 1, 3) for i in range(1, n - 1)] + [(n - 2, n, 3)]
    elif serie == "E" and n in (6, 7, 8):
        archi = [(1, 3, 3), (2, 4, 3)] + [(i, i + 1, 3) for i in range(3, n)]
    elif tipo.upper() == "F4":
        archi = [(1, 2, 3), (2, 3, 4), (3, 4, 3)]
    elif tipo.upper() == "G2":
        archi = [(1, 2, 6)]
    else:
        sys.exit(f"tipo {tipo} non supportato: solo i gruppi di Weyl A, B, C, D, E, F4, G2")
    return n, archi


def radici(n, archi):
    """Radici in coordinate sulle radici semplici e riflessioni semplici come permutazioni."""
    A = [[2 * (i == j) for j in range(n)] for i in range(n)]      # A[i][j] = <a_i^v, a_j>
    for i, j, m in archi:
        A[i - 1][j - 1], A[j - 1][i - 1] = -1, {3: -1, 4: -2, 6: -3}[m]

    def rifletti(i, c):
        c = list(c)
        c[i] -= sum(A[i][j] * c[j] for j in range(n))
        return tuple(c)

    semplici = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    tutte, coda = set(semplici), list(semplici)
    while coda:
        c = coda.pop()
        for i in range(n):
            d = rifletti(i, c)
            if d not in tutte:
                tutte.add(d)
                coda.append(d)
    lista = sorted(tutte)
    pos = [all(x >= 0 for x in c) for c in lista]
    assert all(p or all(x <= 0 for x in c) for p, c in zip(pos, lista)), "radice ne' + ne' -"
    indice = {c: b for b, c in enumerate(lista)}
    gen = [tuple(indice[rifletti(i, c)] for c in lista) for i in range(n)]
    opposta = [indice[tuple(-x for x in c)] for c in lista]
    return pos, gen, opposta


def gruppo(gen, pos, K):
    """Elementi di lunghezza <= K+1 in ampiezza, quindi per lunghezza. destra[a][i] = a * s_(i+1)
    per gli elementi di lunghezza <= K."""
    e = tuple(range(len(pos)))
    elementi, livello, padre, lettera, destra = [e], [0], [None], [None], []
    indice = {e: 0}
    a = 0
    while a < len(elementi) and livello[a] <= K:
        w, riga = elementi[a], []
        for i, s in enumerate(gen):
            x = tuple(map(w.__getitem__, s))                     # (w s)(b) = w(s(b))
            b = indice.get(x)
            if b is None:
                b = len(elementi)
                indice[x] = b
                elementi.append(x)
                livello.append(livello[a] + 1)
                padre.append(a)
                lettera.append(i + 1)
            riga.append(b)
        destra.append(riga)
        a += 1
    positive = [b for b, p in enumerate(pos) if p]
    for a, w in enumerate(elementi):                       # lunghezza = numero di inversioni
        if sum(not pos[w[b]] for b in positive) != livello[a]:
            raise AssertionError("lunghezza diversa dal numero di inversioni")
    return elementi, livello, padre, lettera, destra, indice


def riflessioni(gen, opposta):
    """Le riflessioni (coniugate delle semplici) e, per ciascuna, la sua radice positiva."""
    T, coda = set(gen), list(gen)
    while coda:
        t = coda.pop()
        for s in gen:
            u = tuple(map(s.__getitem__, map(t.__getitem__, s)))     # s t s
            if u not in T:
                T.add(u)
                coda.append(u)
    T = sorted(T)
    beta = []
    for t in T:
        fisse = [b for b in range(len(t)) if t[b] == opposta[b]]   # t(b) = -b
        assert len(fisse) == 2, "non e' una riflessione"
        beta.append(fisse)
    return T, beta


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("file")
    p.add_argument("--tipo", default="E6")
    p.add_argument("--locale", action="store_true",
                   help="criterio locale al posto delle maschere di bit (equivalente; per E7)")
    a = p.parse_args()
    t0 = time.perf_counter()

    def errore(msg):
        print(f"ERRORE: {msg}")
        print(f"{a.file} NON e' un codice di Lehmer.")
        sys.exit(1)

    with open(a.file) as f:
        dati = json.load(f)
    if not isinstance(dati, dict) or not dati:
        errore("il file non e' un dizionario {parola: monomio}")
    parole = {}
    for parola in dati:
        try:
            parole[parola] = [] if parola == "e" else [int(x) for x in parola.split()]
        except ValueError:
            errore(f"parola illeggibile: {parola!r}")
    K = max(len(l) for l in parole.values())

    n, archi = diagramma(a.tipo)
    pos, gen, opposta = radici(n, archi)
    elementi, livello, padre, lettera, destra, indice = gruppo(gen, pos, K)
    T, beta = riflessioni(gen, opposta)
    npos = sum(pos)
    if len(T) != npos:
        raise AssertionError("le riflessioni non sono tante quante le radici positive")
    offset = [0] * (K + 3)
    for liv in livello:
        offset[liv + 1] += 1
    for k in range(1, K + 3):
        offset[k] += offset[k - 1]
    intero = offset[K + 2] == offset[K + 1]          # nessun elemento di lunghezza K+1
    print(f"{a.tipo}: {npos} radici positive, {offset[K + 1]} elementi di lunghezza <= {K}"
          + (f", cioe' tutto il gruppo (l(w0) = {K})" if intero else ""))
    if intero and K != npos:
        raise AssertionError("l(w0) diverso dal numero di radici positive")

    # 1-2. parole ridotte, tutto W(<=K), monomi ben fatti e rank-preserving
    codice, nome = {}, {}
    for parola, lettere in parole.items():
        x = 0
        for i in lettere:
            if not 1 <= i <= n:
                errore(f"indice {i} fuori da 1..{n} nella parola {parola!r}")
            y = destra[x][i - 1]
            if livello[y] != livello[x] + 1:
                errore(f"la parola {parola!r} non e' ridotta")
            x = y
        if x in codice:
            errore(f"le parole {nome[x]!r} e {parola!r} danno lo stesso elemento")
        m = dati[parola]
        if not (isinstance(m, list) and len(m) == n
                and all(type(c) is int and c >= 0 for c in m)):
            errore(f"monomio non valido per {parola!r}: {m!r}")
        if sum(m) != livello[x]:
            errore(f"|L({parola})| = {sum(m)}, ma la lunghezza e' {livello[x]}")
        codice[x], nome[x] = tuple(m), parola
    if len(codice) != offset[K + 1]:
        errore(f"mancano {offset[K + 1] - len(codice)} elementi di W(<={K})")

    # 3. iniettiva
    inversa = {}
    for x, m in codice.items():
        if m in inversa:
            errore(f"L({nome[inversa[m]]}) = L({nome[x]}) = {list(m)}")
        inversa[m] = x

    # 4. l'immagine e' un ideale
    def giu(m, j):
        return m[:j] + (m[j] - 1,) + m[j + 1:]

    for m, x in inversa.items():
        for j in range(n):
            if m[j] and giu(m, j) not in inversa:
                errore(f"l'immagine non e' un ideale: c'e' {list(m)} = L({nome[x]}), "
                       f"ma non {list(giu(m, j))}")

    # 5'. con --locale: L^-1(L(w) - e_j) e' una copertura inferiore di w
    coppie, coperture_tot = 1, 0
    if a.locale:
        bpos = [b1 if pos[b1] else b2 for b1, b2 in beta]          # la radice positiva di t
        for k in range(1, K + 1):
            for x in range(offset[k], offset[k + 1]):
                w = elementi[x]
                cop = set()
                for t, b in zip(T, bpos):
                    if not pos[w[b]]:                               # l(w t) < l(w)
                        v = indice[tuple(map(w.__getitem__, t))]
                        if livello[v] == k - 1:
                            cop.add(v)
                coperture_tot += len(cop)
                m = codice[x]
                for j in range(n):
                    if m[j]:
                        u = inversa[giu(m, j)]
                        if u not in cop:
                            errore(f"L({nome[u]}) = L({nome[x]}) - e_{j + 1}, ma {nome[u]!r} non "
                                   f"e' coperto da {nome[x]!r} nell'ordine di Bruhat")
        coppie = 0
        for m in codice.values():
            prodotto = 1
            for c in m:
                prodotto *= c + 1
            coppie += prodotto
        K_bit = 0                                                   # niente maschere di bit
    else:
        K_bit = K

    # 5. L^-1 monotona su tutte le coppie, un livello alla volta
    I_prec, B_prec = {0: 1}, {0: 1}
    for k in range(1, K_bit + 1):
        I_corr, B_corr = {}, {}
        for x in range(offset[k], offset[k + 1]):
            w = elementi[x]
            I, cop = 1 << x, set()
            for t, (b1, b2) in zip(T, beta):
                b = b1 if pos[b1] else b2                    # la radice positiva di t
                if not pos[w[b]]:                            # l(w t) < l(w)
                    v = indice[tuple(map(w.__getitem__, t))]
                    if livello[v] == k - 1:
                        cop.add(v)
                        I |= I_prec[v]
            coperture_tot += len(cop)
            m, B = codice[x], 1 << x
            for j in range(n):
                if m[j]:
                    u = inversa[giu(m, j)]
                    if u not in cop:
                        errore(f"L({nome[u]}) = L({nome[x]}) - e_{j + 1}, ma {nome[u]!r} non e' "
                               f"coperto da {nome[x]!r} nell'ordine di Bruhat")
                    B |= B_prec[u]
            fuori = B & ~I
            if fuori:
                u = (fuori & -fuori).bit_length() - 1
                errore(f"L({nome[u]}) <= L({nome[x]}), ma {nome[u]!r} non sta sotto "
                       f"{nome[x]!r} nell'ordine di Bruhat")
            coppie += conta_bit(B)
            I_corr[x], B_corr[x] = I, B
        I_prec, B_prec = I_corr, B_corr

    def num(x):
        return f"{x:,}".replace(",", ".")

    if a.locale:
        print("punto 5 controllato con il criterio locale (5'), senza maschere di bit")
    print(f"coperture di Bruhat in W(<={K}): {num(coperture_tot)}")
    print(f"coppie (u, w) con L(u) <= L(w), u = w compreso: {num(coppie)}")
    massimi = [max(m[j] for m in codice.values()) for j in range(n)]
    print(f"massimo di ogni coordinata: {massimi}")
    normalizzato = all(codice[destra[0][i]] == tuple(int(i == j) for j in range(n))
                       for i in range(n))
    print("L(s_i) = e_i per ogni i" if normalizzato else "L(s_i) != e_i per qualche i")
    if intero:
        w0 = offset[K + 1] - 1
        print(f"L(w0) = {list(codice[w0])}")
    print(f"OK: {a.file} e' un codice di Lehmer (Definizione 2.4) su "
          + (f"tutto {a.tipo}." if intero else f"W(<={K}) di {a.tipo}.")
          + f" Tempo {time.perf_counter() - t0:.1f} s.")


if __name__ == "__main__":
    main()
