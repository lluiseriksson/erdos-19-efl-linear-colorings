# Erdos Problem 19 (EFL): Constructive Linear-Space Kernels & Bitmask Coloring

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Pure%20Constructive-blue)]()
[![Zero-Float Exact Z/Q](https://img.shields.io/badge/Arithmetic-Zero%20Float%20Exact%20%E2%84%A4%2F%E2%84%9A-teal)]()
[![Pytest](https://img.shields.io/badge/Pytest-66%2F66%20Passed-brightgreen)]()

Pure constructive Lean 4.36.0 (`Init`-only) formalization and AST-pure zero-float exact verifier for **Erdős Problem 19 / Erdős–Faber–Lovász Conjecture (`Erdos19.erdos_19`)**: every linear hypergraph / linear space on $n$ vertices (edge-disjoint union of cliques with pairwise intersection $\le 1$) has chromatic index / block-intersection chromatic number $\chi \le n$.

## Core Theorems & Bridges to `lefttosolve`

1. **Constructive Pigeonhole & Degeneracy Coloring (`exists_free_color_lt`, `greedy_step_always_colors`, `maxUsedPlusOne_le_bound`):** Pure `Init`-only proof (zero `sorry`, zero `Classical.choice`) via decidable `findMissing` and `NoDup` subset cardinality (`length_le_of_subset_nodup`), guaranteeing a valid $< C$-coloring whenever every block in an ordering sees $< C$ earlier intersecting blocks.
2. **Projective Plane Non-Criticality (`projective_plane_max_degree_lt_n`):** Proves `(q + 1) * q < q^2 + q + 1` universally; every projective plane $\mathrm{PG}(2, q)$ has line-intersection degree $\Delta_{\mathrm{int}} = n - 1 < n$, strictly below the critical threshold $\deg_{\mathrm{int}} \ge n$.
3. **Large-Block Residual Budget & Pair Capacity (`two_mul_allPairs`, `large_block_degree_bound_of_residual`):** Derives exact $\binom{n}{2}$ quadratic bounds and neighbor budgets $|B|(n - |B|)$, covering the active `lefttosolve` regimes (`b.card >= n - 6` and `n = 11`, `|b| = 5`, remaining blocks $\le 4$).
4. **Degeneracy-vs-Chromatic & Ordering Dichotomy (`witness_ag23_valid_4_coloring`, `witness_lts_n11_k5_valid_8_coloring`, `witness_trap_small_first_fails_n7`, `witness_trap_descending_wins_n7`):**
   - `AG(2,3)` ($n=9$, degeneracy $9$, `degeneracy + 1 = 10 > 9`) admits a kernel-verified $4$-coloring.
   - `LTS n=11, |b|=5` has max block degree $19 > 11$ yet degeneracy $9$ and a descending $8$-coloring ($\le 11$).
   - Explicit $n=7$ trap (`16` blocks, one $K_4$ plus $12+3$ edges) forces **8 colors ($> 7$)** under small-first greedy ordering while size-descending greedy succeeds within **7 colors**.

## Verification (OVH Limburgo Compute)

```bash
lean -DwarningAsError=true lean/Erdos19EflLinearColorings.lean
/srv/venv/science/bin/python scripts/verify_erdos19_efl.py
/srv/venv/science/bin/pytest -q tests/test_adversarial.py
/srv/venv/science/bin/python scripts/generate_figures.py
pdflatex -interaction=nonstopmode -output-directory=paper paper/main.tex
```
