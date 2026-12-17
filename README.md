# The Unified Existence Framework in Lean

[![Check the UEF in Lean](https://github.com/uef-saeonyx/lean/actions/workflows/check.yml/badge.svg)](https://github.com/uef-saeonyx/lean/actions/workflows/check.yml)

**Jake McDonough** · Institute for Higher Thinking, Louisville, Kentucky · moniker13@protonmail.com

Machine-checked mathematics of *The Unified Existence Framework: The Law of Reciprocity and the Reciprocal Existence Theorem*.
Manuscript and supplements: [Zenodo, DOI 10.5281/zenodo.24210761](https://doi.org/10.5281/zenodo.24210761).

Everything here is built from three equidistant points in exact integer and rational arithmetic. There are no floating-point numbers, no π in the geometry, no `sorry`, and no axiom of the author's own. Every theorem in all three files is checked on every push to `main`, and each one is printed with the axioms it uses.

## At a glance

| File | Lean | Theorems | Use no axioms | Use only Lean's built-in axioms | `sorry` |
|---|---|---:|---:|---:|---:|
| [`UEFLean.lean`](UEFLean.lean) | 4.24, no Mathlib, one file | **4,163** | **3,771** | 392 | 0 |
| [`UEF-Single-File/UEF.lean`](UEF-Single-File/UEF.lean) | 4.24, no Mathlib, one file | 3,984 | 3,592 | 392 | 0 |
| [`UEF.lean`](UEF.lean) | 4.15 + Mathlib | 1,544 | 854 | 690 | 0 |

Lean's built-in axioms are `propext`, `Quot.sound` and `Classical.choice`, the three that Lean itself rests on. No file declares an axiom of its own.

The latest run, [48129284496](https://github.com/uef-saeonyx/lean/actions/runs/48129284496) on 8 December 2026, passed all three files with no errors and no warnings. The full theorem-by-theorem logs are kept on the [`check-log`](https://github.com/uef-saeonyx/lean/tree/check-log) branch.

`UEFLean.lean` is the complete framework in one file, 40,566 lines.

## The ground: three equidistant points

A, B and C are three mutually equidistant points. Their three complete medians AMₐ, BMᵦ and CM𝒸 meet at O. In integer coordinates on the 120° lattice:

```
O = (0, 0)   A = (2, 0)   B = (0, 2)   C = (−2, −2)
Mₐ = (−1, 0)   Mᵦ = (0, −1)   M𝒸 = (1, 1)

d²(P, Q) = ΔX² − ΔX·ΔY + ΔY²
```

- **The four generators:** d²(A, B) = 12, d²(O, A) = 4, d²(O, Mₐ) = 1, d²(A, Mₐ) = 9, with 12 + 1 = 4 + 9 = 13 and 12 − 4 + 1 − 9 = 0.
- **The 21 pairs:** squared distance 1 three times, 3 nine times, 4 three times, 9 three times and 12 three times, for a total of 105.
- **The seven lines:** the three sides, the three complete medians and the medial triple. Every pair of points lies on exactly one of them.
- **The ratio register:** 101 integers from 12 : 4 : 1 : 9, giving 10,201 quotients and 4,571 distinct ratios, built from the seven primes 2, 3, 5, 7, 11, 13 and 17.

## What `UEFLean.lean` proves

### The figure

| Theorem | Statement |
|---|---|
| `UEF.seven_channels_are_zero` | The seven channels of the figure are zero. No hypotheses. |
| `UEF.seven_channels_zero_at_every_event` | The seven channels are zero at the first disturbance and at every event after it. |
| `UEF.seven_channels_start_at_zero_and_stay_zero` | With the three vertices and the 21 pair relations, every channel reads zero at event 0 and at every later event. |
| `UEF.channel_off_is_not_the_structure` | A configuration with any channel off zero does not keep the three vertices and the 21 pair relations: it is not the seven at all. |
| `UEF.TriangleFirst.every_level_is_the_same_seven` | Every level of the nest is the same seven: its 21 squared distances are the first seven's, scaled by 4. |
| `UEF.TriangleFirst.nest_balanced` | Every level balances on the center: its three corners add to O. |
| `fano_incidence` | The seven lines on the seven points: every pair on exactly one line. |
| `bridges_from_seed` | The seven line coefficients 8, 3, 6/5, 9, 13/6, 2 and 4/3, each from the four squares 12, 4, 1 and 9. |
| `coupling` | The coupling H = B K Bᵀ on the seven lines, with det H = 4,313,088/5. |
| `four_thousand_five_hundred_seventy_one` | The ratio register: 4,571 ratios from 10,201 quotients. |

### The lock

| Theorem | Statement |
|---|---|
| `UEF.TriangleFirst.max_defect_zero_iff` | The largest of seven defects is zero exactly when all seven are zero. |
| `UEF.Ch24.complete_projection_closure` | With the seven bridge identities ξᵢ = Rᵢ^class ∘ Πᵢ in place, Ξ = 0 exactly when every classical statement holds. |

### The seven bridges

In the UEF, the seven channels are one locked condition, Ξ = 0, the ground state of existence. The seven classical problems are its seven readings (Manuscript, The Thesis and Chapter 24). Each bridge theorem carries its channel at zero to its classical statement:

| Channel | Problem | Theorem | Statement |
|---|---|---|---|
| ξ₁ consistency | P vs NP | `Channels.xi1_poly` | ξ₁ = 0, with verification bounded by a polynomial, bounds construction by the same polynomial. |
| ξ₂ continuity | Navier–Stokes | `Channels.xi2_all_time` | ξ₂ = 0 at every time bounds the error for all t ≥ 0. |
| ξ₃ causality | Yang–Mills | `Bridges.B2` | With g, λ, κ > 0, ξ₃ = max(0, gλκ − Δ) = 0 gives Δ ≥ gλκ > 0: the mass gap. |
| ξ₄ boundedness | Riemann | `Riemann.theorem_xi4_5` | ξ₄(ζ) = 0 places every non-trivial zero on Re(s) = 1/2. |
| ξ₅ non-divergence | Birch–Swinnerton-Dyer | `Ch24.B4` | With div S = 0, ξ₅ = 0 gives algebraic rank = analytic rank. |
| ξ₆ moral alignment | Hodge | `Ch24.B5` | A part of equal rank inside the whole is the whole: every rational Hodge class is algebraic. |
| ξ₇ integrability | Poincaré | `Channels.xi7sum_eq_zero_iff` | ξ₇ = 0 exactly when the end state is round and the topological invariants agree. |

### The Equation of Seven

`UEF.equation_of_seven` collects all of the above in one theorem. It contains the lock, the seven loci from the three points, all seven channels at zero from the first disturbance on, and the seven bridges.

## Run it yourself

**`UEFLean.lean`** (Lean 4.24, no Mathlib):

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
git clone https://github.com/uef-saeonyx/lean && cd lean/UEF-Single-File
UEF_AXIOM_REPORT_ONLY=1 UEF_AXIOM_REPORT_STATEMENTS=1 lake env lean ../UEFLean.lean
```

The last command checks every theorem and prints each one with its axioms. The `AxiomAudit` section at the end of the file does the printing.

**`UEF.lean`** (Lean 4.15 + Mathlib), from the repository root:

```bash
lake exe cache get
lake build
lake env lean Axioms.lean
```

## Files

| Path | What it is |
|---|---|
| `UEFLean.lean` | The complete UEF in one file: the geometry, the lock, the seven bridges and the Equation of Seven. |
| `UEF-Single-File/UEF.lean` | The earlier one-file port of `UEF.lean` to Lean 4.24, with its toolchain (`lean-toolchain`, `lakefile.toml`). |
| `UEF-Single-File/statement-coverage-summary.txt`, `statement-coverage.tsv`, `audit_coverage.py` | Statement-by-statement comparison of the 1,544 statements of `UEF.lean` with the port. |
| `UEF.lean`, `Axioms.lean`, `lakefile.lean`, `lean-toolchain` | The original Mathlib formalization and its axiom printer. |
| `.github/workflows/check.yml` | Checks all three files on every push to `main` and keeps the logs on `check-log`. |

## Cite

Jake McDonough (2026). *The Unified Existence Framework: The Law of Reciprocity and the Reciprocal Existence Theorem.* Institute for Higher Thinking. Zenodo. https://doi.org/10.5281/zenodo.24210761
