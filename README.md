# Exact Wigner–Weyl $\ell^4$-Duality, Universal Hermite–Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse

Companion verification repository (MIT License) for the manuscript by **Lluis Eriksson** (*Eriksson Lab*, `airr.science`).

## Contents
- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf`: Publication-grade LaTeX manuscript (0 overfull `\hbox`, 0 warnings).
- `verify_wigner_renyi_householder.py`: AST-audited zero-float, zero-complex, zero-`ast.Div` exact-$\mathbb{Q}$ and cyclotomic ($\mathbb{Q}(\zeta_3), \mathbb{Q}(\zeta_5), \mathbb{Q}(\zeta_9), \mathbb{Q}(\zeta_{12})$) verification suite (`C01–C16`) generating `MANIFEST.json`.
- `lean/WignerRenyiHermiteHouseholder.lean`: Standalone zero-import Lean 4.36.0 formalization (`32` constructive theorems, `-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`).
- `tests/test_adversarial.py`: Independent adversarial `pytest` suite (`35+` tests).
- `scripts/generate_figures.py` & `figures/*.png`: Reproducible 300-DPI STIX figures.

## Quick Verification
```bash
python3 verify_wigner_renyi_householder.py --write-manifest MANIFEST.json
pytest -q tests/test_adversarial.py
lean -DwarningAsError=true lean/WignerRenyiHermiteHouseholder.lean
```
