/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.QuasiperiodicCommonZero
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Project/ContinuousTwistedApproximation

Approximation facts for continuous twisted-periodic maps.

The theorem in this file is deliberately not the equivariant smoothing theorem needed to close the
continuous common-zero target: mathlib's ambient smooth approximation preserves nonvanishing after
the compact lower-bound argument, but it does not preserve the twisted-periodicity law.  The missing
upgrade is therefore exactly an equivariant/line-bundle smoothing step, not a generic approximation
step.
-/

namespace SchwartzGaborFrames
namespace Project

open Common
open scoped Real Complex

/-- A continuous nonvanishing twisted-periodic map admits a smooth nonvanishing ambient
approximation.

This is useful for isolating the remaining common-zero gap: the produced smooth map is not claimed
to be twisted-periodic. -/
theorem exists_contDiff_nonzero_approx_of_continuous_twisted_nonzero {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d} (hcont : Continuous F)
    (hperiod : IsTwistedPeriodic F) (hnonzero : ∀ p, F p ≠ 0) :
    ∃ G : PhaseSpace d → ComplexCoord d,
      ContDiff ℝ ((⊤ : ℕ∞)) G ∧ (∀ p, G p ≠ 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ p, dist (G p) (F p) < ε / 2 ∧ ε ≤ ‖F p‖ := by
  obtain ⟨ε, hεpos, hεle⟩ :=
    exists_pos_le_norm_of_continuous_twisted_nonzero hcont hperiod hnonzero
  let δ : PhaseSpace d → ℝ := fun _ => ε / 2
  have hδcont : Continuous δ := continuous_const
  have hδpos : ∀ p, 0 < δ p := by
    intro p
    exact half_pos hεpos
  obtain ⟨G, hGsmooth, hGapprox, _hGsupp⟩ :=
    hcont.exists_contDiff_approx (⊤ : ℕ∞) hδcont hδpos
  refine ⟨G, hGsmooth, ?_, ε, hεpos, ?_⟩
  · intro p hp
    have hdist : dist (G p) (F p) < ε / 2 := hGapprox p
    have hnormF : ε ≤ ‖F p‖ := hεle p
    have hdist0 : dist (G p) (F p) = ‖F p‖ := by
      rw [hp]
      simp [dist_eq_norm, norm_neg]
    linarith
  · intro p
    exact ⟨hGapprox p, hεle p⟩

end Project
end SchwartzGaborFrames
