# New quantum-error-correcting codes with minimum distance 5 arising from the Dumer–Zinoviev code by puncturing

Lean verification and generator-matrix data for the paper by Woo-Seok Jeong and Jon-Lark Kim.

## Table 8 generator matrices

[`matrices/generator_matrices/`](matrices/generator_matrices/) contains one headerless CSV for each of the 99 even lengths from 132 through 328. `H_n.csv` is the $10 \times n$ matrix $H_T$ over $\mathbb F_4$ in Proposition 3.2 and Appendix A. Its entries `0`, `1`, `2`, and `3` stand for $0$, $1$, $\omega$, and $\omega^2=1+\omega$, respectively. A column's position is the index into the corresponding array in [`retained_columns.json`](matrices/retained_columns.json). These arrays give the original zero-based parent coordinates in increasing order.

[`table8_masks.csv`](matrices/table8_masks.csv) records the hexadecimal masks from Table 8. Bit zero is the rightmost bit and represents parent coordinate zero. [`generate_matrices.py`](matrices/generate_matrices.py) constructs the field of equation (1), calculates the two power blocks for each column and selects the columns indicated by each mask. It checks each mask's weight and divisibility by the puncture generator, the rank-10 and Hermitian Gram conditions, and Hermitian orthogonality to the common witness. It also checks the first eight columns printed in the worked example at length 244.

Check the distributed CSV files with Python 3.10 or later, from the repository root. The script uses the Python standard library.

```sh
python matrices/generate_matrices.py --check
```

To regenerate the CSV files and the retained-column index from `table8_masks.csv`, run `python matrices/generate_matrices.py --write`.

## Lean verification

Install [Lean with Elan](https://lean-lang.org/install/manual/) and have Git and `lake` available in your terminal. From a fresh checkout or fork, run:

```sh
cd lean
lake exe cache get
lake build
```

The initial setup downloads the pinned Lean toolchain and Mathlib dependencies. Later builds can reuse the local cache. [`lean-toolchain`](lean/lean-toolchain) pins Lean `v4.29.0-rc6`, and [`lake-manifest.json`](lean/lake-manifest.json) locks the exact Mathlib commit and its dependency revisions. The Lake library declares the eight thematic modules below as its roots. `lake build` verifies all eight. The first build runs several finite certificates and can take a few minutes even with Mathlib cached.

| Manuscript result | Lean module | Key declarations |
| --- | --- | --- |
| Proposition 3.1 | [`HermitianPuncturing.lean`](lean/DumerZinovievDistanceFive/HermitianPuncturing.lean) | `Model.puncturing_preserves_distance` |
| Section 2.1 | [`ParentCode.lean`](lean/DumerZinovievDistanceFive/ParentCode.lean) | `parent_power_table`, `Model.parent_rank_and_distance`, `Model.parent_dual_distance` |
| Proposition 2.1 and the augmented rank | [`PunctureCode.lean`](lean/DumerZinovievDistanceFive/PunctureCode.lean) | `puncture_defining_roots`, `Model.puncture_bch_distances`, `Model.augmented_constraint_rank` |
| Proposition 3.2 and Appendix A | [`ExplicitConstruction.lean`](lean/DumerZinovievDistanceFive/ExplicitConstruction.lean) | `explicit_family`, `appendix_reconstruction` |
| Proposition 3.3 | [`WeightEnumerator.lean`](lean/DumerZinovievDistanceFive/WeightEnumerator.lean) | `analytic_interval` |
| Theorem 4.1 and Appendix B | [`MaximumPunctureWeight.lean`](lean/DumerZinovievDistanceFive/MaximumPunctureWeight.lean) | `maximum_puncture_weight`, `appendix_graph` |
| Propositions 3.2 and 3.3 on complex states | [`StabilizerCodes.lean`](lean/DumerZinovievDistanceFive/StabilizerCodes.lean) | `complex_explicit_family`, `complex_analytic_interval` |
| Section 5.3 and Table 6 | [`DimensionBounds.lean`](lean/DumerZinovievDistanceFive/DimensionBounds.lean) | `optimal_pure_dimension`, `table6_dimension_gains` |

The declaration names in the table are relative to each file's `DumerZinovievDistanceFive.<Module>` namespace. For example, the dimension result is `DumerZinovievDistanceFive.DimensionBounds.optimal_pure_dimension`.

Each theme can be built directly. For example, run `lake build DumerZinovievDistanceFive.ExplicitConstruction` from `lean/`. Each proof file imports only `Mathlib`. The prerequisite definitions and proofs appear inside the file before its theme results, so some of that material appears in multiple files. To use InfoView, open the `lean/` directory in VS Code after fetching the dependencies, then open any of the eight files. Some finite certificates use `native_decide`. Use `#print axioms` on the theorem of interest to inspect its axiom dependencies. The Table 6 check uses the manuscript's reference dimensions as inputs.
