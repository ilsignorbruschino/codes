# codes

Programs for mathematics, available to download.

website: https://ilsignorbruschino.github.io/codes/

| Code | Program |
|---|---|
| C0001 | Search for a quasi-strong Lehmer code of a finite Coxeter group |
| C0002 | The programs used for types E6 and E7 |
| C0003 | Non-existence in types F4, H4 and E7: independent search and certified proofs |
| C0004 | Verification of a quasi-strong Lehmer code of type E6 |
| C0005 | Exhaustive search by backtracking of a quasi-strong Lehmer code |
| C0006 | Non-existence in types F4 and H4 with a single formula |

These programs accompany the paper P. Sentinelli, A. Zatti, *A weak Lehmer code for type F4*,
[arXiv:2509.20981](https://arxiv.org/abs/2509.20981). The code of type E6 is the list L0001 of
[lists](https://ilsignorbruschino.github.io/lists/).

## How to add a program

1. Put the files in a new folder of `programs/`, for example `programs/C0007/`.
2. Create a page in the folder `_codes/` with the same code, for example `_codes/C0007.md`:

```markdown
---
code: C0007
title: 'Title of the program'
keywords: [keyword1, keyword2]
language: 'Python'
requires: 'Python 3'
download: /programs/C0007/program.py
files:
  - path: /programs/C0007/program.py
    about: 'What the file does'
---
Short description. LaTeX formulas such as $x^2$ can be used.
```

After one or two minutes the new page appears on the website. `download` is the file of the main
button: with several files, it can be a zip archive. If the program has a DOI, add the line
`doi: 10.5281/zenodo.0000000`.

In titles use single quotes `'...'` if they contain the symbol `\`.

## Citation

See `CITATION.cff`, or the button "Cite this repository" on GitHub.

## Acknowledgements

The programs were written with the assistance of Claude (Anthropic), as described in the paper. The
computations for E6 and E7 were carried out on the servers of the Unité de Mathématiques Appliquées
(UMA) of ENSTA. We thank ENSTA and UMA for making these computing resources available.
