/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import Mathlib
import SchwartzGaborFrames.Project.MainDefinitions
import SchwartzGaborFrames.Project.MainAux
import SchwartzGaborFrames.Project.GeneralNegativeTheorem

/-!
# Project/MainTheorem

This is the human-facing end of the project.

The statements below use only Mathlib plus the theorem-surface vocabulary from
`Project/MainDefinitions`. The proof implementation is hidden in `Project/MainAux`.
In particular, if the proof terms in this file are replaced by axioms with the same statements,
the resulting comparator file compiles from `Mathlib + MainDefinitions` alone.

Mathematical correspondence with the sketch:

- `counterexampleLattice hq` is the lattice
  `Λ_q = ℤ^d × (ℤ^(d - 1) × q⁻¹ℤ)`.
- `phaseDensity (counterexampleLattice hq)` is the sketch density `D(Λ_q)`.
- `counterexampleFamily hq g` is the one-window Gabor family `G(g, Λ_q)`.

So `main_counterexample` is exactly the theorem stated in
`SchwartzGaborFrames/ProofSketch/Parts/01_Introduction.tex`, with the density claim split into
the exact identity `D(Λ_q) = q` and the immediate corollary `D(Λ_q) > 1`.
-/

namespace SchwartzGaborFrames
namespace Project

open scoped Real Complex MeasureTheory ENNReal

/-! ## Public Theorems -/

/-
`hqd : q ≤ d` and `hq2 : 2 ≤ q` are the sketch hypotheses `q ∈ {2, …, d}` written in Lean form.
-/

/--
This is item `(3)` of the sketch theorem for a fixed Schwartz window `g`.

The proof is exactly the last paragraph of
`SchwartzGaborFrames/ProofSketch/Parts/10_Conclusion.tex`: a frame hypothesis produces a smooth
twisted-periodic nowhere-vanishing map, and the topological obstruction rules out the existence of
such a map.
-/
theorem no_schwartz_gabor_frame_lambdaQ {d q : ℕ} (hqd : q ≤ d) (hq2 : 2 ≤ q)
    (g : SchwartzWindow d) :
    let hq : 0 < q := by omega
    ¬ IsFrame (counterexampleFamily (d := d) (q := q) hq g) := by
  simpa using MainAux.no_schwartz_gabor_frame_lambdaQ (d := d) (q := q) hqd hq2 g

/--
This is the formal package of the main theorem from
`SchwartzGaborFrames/ProofSketch/Parts/01_Introduction.tex`.

The four conjuncts are:

1. `Λ_q` is rational.
2. `D(Λ_q) = q`.
3. `D(Λ_q) > 1`.
4. no Schwartz window generates a Gabor frame over `Λ_q`.
-/
theorem main_counterexample {d q : ℕ} (hqd : q ≤ d) (hq2 : 2 ≤ q) :
    let hq : 0 < q := by omega
    IsRationalPhaseLattice (counterexampleLattice (d := d) (q := q) hq)
      ∧ phaseDensity (counterexampleLattice (d := d) (q := q) hq) = (q : ℝ)
      ∧ 1 < phaseDensity (counterexampleLattice (d := d) (q := q) hq)
      ∧ ∀ g : SchwartzWindow d, ¬ IsFrame (counterexampleFamily (d := d) (q := q) hq g) := by
  simpa using MainAux.main_counterexample (d := d) (q := q) hqd hq2

/--
The first concrete instance from
`SchwartzGaborFrames/ProofSketch/Parts/11_The_Smallest_Concrete_Example.tex`, namely `d = 2`,
`q = 2`.
-/
theorem first_concrete_example :
    let hq : 0 < (2 : ℕ) := by omega
    IsRationalPhaseLattice (counterexampleLattice (d := 2) (q := 2) hq)
      ∧ phaseDensity (counterexampleLattice (d := 2) (q := 2) hq) = (2 : ℝ)
      ∧ 1 < phaseDensity (counterexampleLattice (d := 2) (q := 2) hq)
      ∧ ∀ g : SchwartzWindow 2, ¬ IsFrame (counterexampleFamily (d := 2) (q := 2) hq g) := by
  simpa using MainAux.first_concrete_example

/--
Compressed existential corollary: there exists a rational lattice of density `> 1` for which no
Schwartz window generates a Gabor frame.

This is the short “punchline” form of the explicit theorem above. The witness is the concrete
example `Λ₂`.
-/
theorem exists_counterexample :
    ∃ d q : ℕ, ∃ hq : 0 < q,
      IsRationalPhaseLattice (counterexampleLattice (d := d) (q := q) hq)
        ∧ 1 < phaseDensity (counterexampleLattice (d := d) (q := q) hq)
        ∧ ∀ g : SchwartzWindow d, ¬ IsFrame (counterexampleFamily (d := d) (q := q) hq g) := by
  simpa using MainAux.exists_counterexample

/-! ## Finite-index negative direction surface -/

/-- General negative direction after rational finite-index reduction.

This is the theorem-surface version of the direction
`r * N ≤ d → no C_Z multiwindow frame` from
`SchwartzGaborFrames/ProofSketch/FiniteIndexCriterion.tex`. The rational-dilation and
finite-index data are bundled in `RationalDilationReduction`; the positive direction is
deliberately not part of this statement. -/
theorem no_cz_multiwindow_frame_of_index_le {d r N : ℕ}
    (hzero : CommonZeroTheorem d) (hcard : r * N ≤ d)
    (R : RationalDilationReduction d N) :
    ∀ g : Fin r → Common.CZWindow d, ¬ Common.IsFrame (R.sourceFamily g) :=
  RationalDilationReduction.no_cz_multiwindow_frame_of_index_le hzero hcard R

/-- Explicit `q = 2` one-window `C_Z` obstruction once the standard finite-index system has
been constructed. -/
theorem main_no_cz_onewindow_frame_lambdaQ_two_from_system {d : ℕ}
    (hzero : CommonZeroTheorem d) (hd : 1 < d) (S : FiniteIndexCZSystem d 1 2) :
    ¬ Common.IsFrame (shiftedStandardCZMultiGaborFamily S.shifted) :=
  Project.no_cz_onewindow_frame_lambdaQ_two_from_system hzero hd S

end Project
end SchwartzGaborFrames
