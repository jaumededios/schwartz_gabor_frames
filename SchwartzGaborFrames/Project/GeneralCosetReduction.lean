/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.FiniteIndexPhaseLattices
import SchwartzGaborFrames.Common.CZWindows
import SchwartzGaborFrames.Common.Frames
import SchwartzGaborFrames.Project.QuasiperiodicCommonZero

/-!
# Project/GeneralCosetReduction

Standard-lattice finite-index version of the negative direction.

Given representatives `γ_j` for `Λ / H`, a `Fin r` family of `C_Z` windows over `Λ` produces the
finite scalar family `Z(π(γ_j) g_ℓ)`. A frame hypothesis gives a positive finite Zak energy
everywhere; the common-zero theorem gives a point where every scalar representative vanishes.

The analytic bridge from the frame hypothesis to positivity is carried as a field of
`FiniteIndexCZSystem`. No axiom is introduced here.
-/

namespace SchwartzGaborFrames
namespace Project

open Common
open scoped Real Complex MeasureTheory ENNReal

/-- The concrete Gabor family indexed by windows, coset representatives, and the standard lattice.

This is the direct `Λ`-indexed shape. The proof below uses the equivalent standard-lattice family
built from shifted `C_Z` windows. -/
noncomputable def finiteIndexCZMultiGaborFamily {d r N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (g : Fin r → CZWindow d) :
    Fin r × Fin N × StandardPhaseIndex d → SignalSpace d :=
  fun i =>
    let p := Λ.phasePoint i.2.1 i.2.2
    timeFreqShiftL2 p.1 p.2 (g i.1).toSignal

/-- The standard-lattice multiwindow family built from the shifted representatives
`π(γ_j)g_ℓ`. -/
noncomputable def shiftedStandardCZMultiGaborFamily {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) :
    Fin r × Fin N × StandardPhaseIndex d → SignalSpace d :=
  fun i =>
    let p := standardPhasePoint i.2.2
    timeFreqShiftL2 p.1 p.2 (shifted (i.1, i.2.1)).toSignal

/-- Complete axiom-free data needed for the standard finite-index no-frame contradiction. -/
structure FiniteIndexCZSystem (d r N : ℕ) where
  lattice : FiniteIndexOverStandard d N
  windows : Fin r → CZWindow d
  shifted : Fin r × Fin N → CZWindow d
  shiftData :
    ∀ i : Fin r × Fin N,
      CZWindow.ShiftData (lattice.reps i.2).1 (lattice.reps i.2).2 (windows i.1)
  positiveEnergy_of_frame :
    IsFrame (shiftedStandardCZMultiGaborFamily shifted) →
      ∀ p : PhaseSpace d, 0 < ∑ i : Fin r × Fin N, ‖(shifted i).Z p‖ ^ 2

namespace FiniteIndexCZSystem

variable {d r N : ℕ} (S : FiniteIndexCZSystem d r N)

/-- The scalar Zak representatives `Z(π(γ_j) g_ℓ)` used in the common-zero contradiction. -/
noncomputable def shiftedZakRepresentatives :
    Fin r × Fin N → PhaseSpace d → ℂ :=
  fun i => (S.shifted i).Z

/-- The finite Zak energy attached to all shifted representatives. -/
noncomputable def zakEnergyRaw : PhaseSpace d → ℝ :=
  fun p => ∑ i : Fin r × Fin N, ‖S.shiftedZakRepresentatives i p‖ ^ 2

/-- Negative direction over the standard phase lattice `H = ℤ^d × ℤ^d`. -/
theorem no_frame_of_card_le
    (hzero : CommonZeroTheorem d) (hcard : r * N ≤ d) :
    ¬ IsFrame (shiftedStandardCZMultiGaborFamily S.shifted) := by
  intro hFrame
  have hcard' : Fintype.card (Fin r × Fin N) ≤ d := by
    simpa using hcard
  have hcont :
      ∀ i : Fin r × Fin N, Continuous (S.shiftedZakRepresentatives i) := by
    intro i
    exact (S.shifted i).continuous_Z
  have hquasi :
      ∀ i : Fin r × Fin N, IsZakQuasiperiodic (S.shiftedZakRepresentatives i) := by
    intro i
    exact (S.shifted i).quasiperiodic_Z
  obtain ⟨p, hp⟩ :=
    exists_common_zero_of_zakQuasiperiodic hzero hcard'
      S.shiftedZakRepresentatives hcont hquasi
  have hpos : 0 < S.zakEnergyRaw p := by
    simpa [zakEnergyRaw, shiftedZakRepresentatives] using S.positiveEnergy_of_frame hFrame p
  have hzero_energy : S.zakEnergyRaw p = 0 := by
    unfold zakEnergyRaw shiftedZakRepresentatives
    apply Finset.sum_eq_zero
    intro i _
    have hi : (S.shifted i).Z p = 0 := by
      simpa [shiftedZakRepresentatives] using hp i
    simp [hi]
  exact (ne_of_gt hpos) hzero_energy

end FiniteIndexCZSystem

end Project
end SchwartzGaborFrames
