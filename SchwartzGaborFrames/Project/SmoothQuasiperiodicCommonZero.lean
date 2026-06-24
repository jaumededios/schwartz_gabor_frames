/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.TopologicalObstruction
import SchwartzGaborFrames.Project.QuasiperiodicCommonZero

/-!
# Project/SmoothQuasiperiodicCommonZero

Smooth scalar-family common-zero obstruction.

This is not the final `C_Z` common-zero theorem, whose input functions are only continuous.  It is
the proved smooth bridge: a finite scalar Zak-quasiperiodic family with at most `d` components is
converted into a padded twisted-periodic vector map and contradicted by
`no_smooth_nonvanishing_twistedPeriodic`.
-/

namespace SchwartzGaborFrames
namespace Project

open Common
open scoped Real Complex

/-- Smoothness of the padded vector map used in the smooth common-zero bridge. -/
theorem paddedQuasiperiodicVector_contDiff {d : ℕ} {ι : Type} [Fintype ι]
    (s : ι → PhaseSpace d → ℂ) (hsmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞)) (s i)) :
    ContDiff ℝ ((⊤ : ℕ∞)) (paddedQuasiperiodicVector s) := by
  change ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => fun j : Fin d =>
    if h : (j : ℕ) < Fintype.card ι then s ((Fintype.equivFin ι).symm ⟨j, h⟩) p
    else 0)
  exact contDiff_pi.2 fun j => by
    by_cases hj : (j : ℕ) < Fintype.card ι
    · simpa [hj] using hsmooth ((Fintype.equivFin ι).symm ⟨j, hj⟩)
    · simpa [hj] using contDiff_const

/-- Smooth version of the scalar quasiperiodic common-zero theorem.  The finite family is padded by
zeros to a `ComplexCoord d`-valued twisted-periodic map, so the existing topological obstruction
applies as soon as the family has no common zero. -/
theorem exists_common_zero_of_contDiff_zakQuasiperiodic
    {d : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι]
    (hcard : Fintype.card ι ≤ d)
    (s : ι → PhaseSpace d → ℂ)
    (hsmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞)) (s i))
    (hquasi : ∀ i, IsZakQuasiperiodic (s i)) :
    ∃ p : PhaseSpace d, ∀ i, s i p = 0 := by
  by_contra hno
  exact no_smooth_nonvanishing_twistedPeriodic hd (paddedQuasiperiodicVector s)
    (paddedQuasiperiodicVector_contDiff s hsmooth)
    (paddedQuasiperiodicVector_twistedPeriodic s hquasi)
    (paddedQuasiperiodicVector_nonzero_of_no_common_zero hcard s hno)

end Project
end SchwartzGaborFrames
