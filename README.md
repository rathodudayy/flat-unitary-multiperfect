# Complete Abundancy Bound for Flat Unitary Multiperfect Numbers

- **Author:** Udaybhansinh Rathod (ORCID: [0009-0005-5042-4586](https://orcid.org/0009-0005-5042-4586))
- **DOI:** [10.5281/zenodo.25867263](https://doi.org/10.5281/zenodo.25867263)
- **Portal:** [udayrathod.com/math](https://udayrathod.com/math)

This directory contains a complete, self-contained, elementary proof bounding the abundancy of **flat unitary multiperfect numbers**:

> **Theorem.** Every flat unitary multiperfect number $n = 2^a m$ ($a \ge 0$, $m \ge 1$ odd and squarefree, $\sigma^*(n) = kn$ for an integer $k \ge 1$) satisfies $k \le 2$. Moreover, $n = 1$ is the unique such number with $k = 1$, and the bound $k \le 2$ is sharp, witnessed by $6 = 2 \cdot 3$, $60 = 2^2 \cdot 3 \cdot 5$, and $87{,}360 = 2^6 \cdot 3 \cdot 5 \cdot 7 \cdot 13$.

Combined with S. W. Graham's 1989 classification of flat unitary $2$-perfect numbers (*The Fibonacci Quarterly* **27**(4), 317--322), this yields the **complete classification of all flat unitary multiperfect numbers for all $k \ge 1$**: $\{1, 6, 60, 87{,}360\}$.

## Files

- `FlatUnitaryMultiperfect.lean` -- 100% standalone Lean 4.36.0 formalization (2,984 lines, 149 declarations, zero external dependencies, zero `sorry`, zero `native_decide`, zero compiler warnings).
- `lean-toolchain` -- pins `leanprover/lean4:v4.36.0`.
- `flat_unitary_multiperfect.tex` -- pure-ASCII LaTeX short note formatted for arXiv / Zenodo.
- `FlatUnitaryMultiperfect.pdf` -- AMS-style typeset preprint with vector proof diagrams.

## Verification

With Lean 4.36.0 installed:

```bash
lean FlatUnitaryMultiperfect.lean
```

Expected output (exit code `0`, zero warnings):

```text
'FlatUnitaryMultiperfect.flat_unitary_abundancy_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlatUnitaryMultiperfect.flat_unitary_k_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlatUnitaryMultiperfect.flat_unitary_two_perfect_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlatUnitaryMultiperfect.flat_unitary_two_perfect_60' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlatUnitaryMultiperfect.flat_unitary_two_perfect_87360' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlatUnitaryMultiperfect.flat_unitary_abundancy_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Artifact Checksum

```text
FlatUnitaryMultiperfect.lean SHA-256: A8635354F0913E6F117268099C984CCB1E6E426C1D2846415905926953C80BD9
```
