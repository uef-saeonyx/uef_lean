# Unified Existence Framework in Lean 4

This repository is a Lean 4 formalization of the Unified Existence Framework (UEF), built on Mathlib. The project includes a core library and a collection of companion files covering mathematical foundations and topics such as geometry, physics, computation, and number theory.

This is the Mathlib-backed Lake package. The separate [`_lean` repository](https://github.com/uef-saeonyx/_lean) contains a standalone Lean-core-only development; the two repositories have different source files and Lean toolchain versions.

## Source materials

The PDFs and Z3 SMT-verification materials formalized in this project are archived at [Zenodo](https://doi.org/10.5281/zenodo.24210761). This DOI refers to those source materials, not a release of this repository's Lean code.

## Project layout

- `UEF.lean` is the library entry point and default Lake target.
- `UEF*.lean` files contain related developments and extensions.
- `Axioms.lean` is checked separately by the GitHub Actions workflow.
- `CITATION.cff` contains citation metadata.

## Requirements

The project uses Lean `4.15.0` and Mathlib `v4.15.0` (see `lean-toolchain` and `lakefile.lean`). Install Lean with [elan](https://github.com/leanprover/elan), then from the repository root run:

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

The `Check the UEF in Lean` workflow runs these checks on pushes to `main` and can also be started manually. Its build log is retained as a workflow artifact.

To use the library from another Lean file:

```lean
import UEF

#check UEF.G1
```

## Citation

Please use the metadata in [`CITATION.cff`](CITATION.cff) when citing or referencing this formalization.

## License

The BSD-3-Clause license in [`LICENSE`](LICENSE) applies only to Lean source code authored in this repository. It does not cover third-party materials or other works.