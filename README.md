# Gabor Frame Counterexample

This repository contains a verification in Lean 4 of the main result from the preprint
*On the Existence Problem of Regular Gabor Frames* 
by Jaume de Dios Pont, Lukas Liehr, and Mitchell A. Taylor.

The public Lean entry points were human curated, and are deliberately light in terms of definitions:

- [Showcase_CZ.lean](Showcase_CZ.lean): the continuous Zak (`C_Z`) TFAE for
  finite-index multiwindow Gabor systems where the windows are in the CZ class (Theorem 1.2).
- [Showcase_Schwartz.lean](Showcase_Schwartz.lean): the same TFAE for
  finite-index multiwindow Gabor systems where the windows are in the Schwartz class.

The Schwartz showcase shows a slightly weaker theorem (i.e. does not show that
the existence of CZ frames implies the density bound), with the advantage of
depending on many less definitions. 

The top-level Lean folders are

- `SchwartzGaborFrames/` contains the project proof library. The finite-index
  criterion proof lives in `SchwartzGaborFrames/Project/FiniteIndexCriterion/`,
  with source notes in `SchwartzGaborFrames/ProofSketch/`.
- `Comparator/`: standalone challenge files, solution files, and
  [comparator](https://github.com/leanprover/comparator) configs.
- `BridgeLemmas/`: adapter lemmas connecting the comparator-facing definitions to
  the internal proof library.
- `Visualization/` Contains the python code to generate Figure 1.

## Build

Use Lake from the repository root:

```bash
lake build Showcase_CZ
lake build Showcase_Schwartz
lake build
```

The default targets in `lakefile.toml` are `Showcase_CZ` and
`Showcase_Schwartz`.

## Comparator Checks

The repository includes comparator setups for both public proof surfaces:

- [Comparator/config_cz.json](Comparator/config_cz.json)
- [Comparator/config_schwartz.json](Comparator/config_schwartz.json)

The challenge files import only Mathlib and restate the public theorem types.


Run both active comparator checks with:

```bash
./scripts/run_local_comparator.sh
```

If the comparator tools are not installed locally, use:

```bash
./scripts/setup_local_comparator_linux.sh
```

See [Comparator.md](Comparator.md) for the short comparator setup note.
