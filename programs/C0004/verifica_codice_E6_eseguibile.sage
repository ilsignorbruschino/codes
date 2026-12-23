# Versione eseguibile del programma di Paolo (verifica_codice_E6_Paolo.txt).
# Unica differenza: le righe marcate AGGIUNTO, che leggono il codice dal file JSON
# (parola ridotta -> L(w)) e lo mettono in `dati` come lista di coppie (parola, L).
# Uso, da questa cartella:  sage verifica_codice_E6_eseguibile.sage
import json                                                            # AGGIUNTO
with open("codice_E6_l36_estensione.json") as f:                       # AGGIUNTO
    dati = [([] if p == "e" else [int(t) for t in p.split()], L)       # AGGIUNTO
            for p, L in json.load(f).items()]                          # AGGIUNTO

massimi = [[0,1,28,0,3,4],[0,1,34,0,0,0],[27,1,0,0,3,4],[0,1,32,0,1,0],[0,4,17,0,3,10],[0,29,5,0,0,0],[27,1,0,2,0,4],[33,1,0,0,0,0],[0,0,0,0,33,0],[0,1,23,5,0,4],[0,1,26,2,0,4],[0,33,0,0,0,0],[3,3,5,1,0,21],[4,3,5,0,0,21],[4,3,5,1,0,20],[16,4,0,0,3,10],[31,1,0,0,1,0],[0,0,5,0,27,0],[0,1,23,0,4,4],[0,3,17,2,0,10],[0,4,17,1,0,10],[0,4,17,2,0,9],[3,3,5,0,3,18],[4,2,5,0,3,18],[4,3,5,0,3,17],[4,3,5,2,0,18],[16,4,0,2,0,10],[22,1,0,5,0,4],[0,0,22,0,3,6],[0,1,5,0,25,0],[0,9,17,0,1,4],[22,1,0,0,4,4],[0,0,22,2,0,6],[0,1,17,0,8,4],[0,20,5,0,1,4],[3,1,5,17,0,4],[4,4,5,0,3,14],[16,9,0,0,1,4],[21,0,0,0,3,6],[0,1,5,0,19,4],[0,1,17,7,0,4],[0,4,13,2,0,10],[4,0,5,16,0,4],[4,0,5,17,0,3],[4,1,5,17,0,2],[4,4,5,2,0,14],[4,4,8,0,3,10],[16,1,0,0,8,4],[21,0,0,2,0,6],[0,1,5,0,21,1],[0,22,5,0,1,0],[4,1,5,14,0,4],[4,4,8,2,0,10],[4,14,5,0,1,4],[5,4,6,0,3,10],[16,1,0,7,0,4],[2,1,5,0,15,4],[4,1,5,0,13,4],[4,1,5,0,15,2],[5,4,6,2,0,10],[4,9,8,0,1,4],[4,1,8,0,8,4],[5,9,6,0,1,4],[6,4,2,0,3,10],[4,1,8,7,0,4],[5,1,6,0,8,4],[6,4,2,2,0,10],[5,1,6,7,0,4],[6,9,2,0,1,4],[6,1,2,0,8,4],[6,1,2,7,0,4]]

from itertools import product

W = CoxeterGroup(["E",6])

cod = {}
for w, L in dati:
    g = W.from_reduced_word(tuple(w))
    assert g.length() == len(w) == sum(L)   # parola ridotta, L conserva il rango
    assert g not in cod                      # L ben definita e iniettiva
    cod[g] = tuple(L)
assert len(cod) == W.cardinality()

inv = {v: g for g, v in cod.items()}
B = set(inv)
assert len(B) == len(cod)                    # L iniettiva

M = set()
for m in massimi:
    M.update(product(*[range(t+1) for t in m]))
print("ideale d'ordine:", M == B)            # deve essere True

ok = True
for v in B:                                  # L^{-1} conserva l'ordine: bastano le coperture
    for i in range(6):
        if v[i] > 0:
            u = v[:i] + (v[i]-1,) + v[i+1:]
            if not inv[u].bruhat_le(inv[v]):
                ok = False
                print("violazione:", u, v)
                break
    if not ok:
        break
print("L^{-1} monotona:", ok)