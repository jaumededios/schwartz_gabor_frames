/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CZWindows

/-!
# Common/RationalDilation

Named interface for the rational dilation reduction in
`SchwartzGaborFrames/ProofSketch/FiniteIndexCriterion.tex`.

For the negative direction, the final theorem should not hide this step.  The actual matrix-level
proof for `A ∈ GL_d(ℚ)`, the dual lattice `A^{-T}ℤ^d`, and the identity
`D_A π(x,ω) D_A⁻¹ = π(A⁻¹x,Aᵀω)` remains a separate obligation.  This file represents that
obligation as explicit data rather than as axioms.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex MeasureTheory ENNReal

/--
Abstract data for a coordinate dilation and its dual action on phase space.

Rationality itself should enter through the theorem that constructs this structure from a rational
matrix `A`; it is not recorded here as an inert proposition field.
-/
structure RationalCoordinateDilation (d : ℕ) where
  timeMap : RealCoord d ≃L[ℝ] RealCoord d
  freqMap : RealCoord d ≃L[ℝ] RealCoord d
  dilationL2 : SignalSpace d ≃ₗᵢ[ℂ] SignalSpace d
  dilationCZ : CZWindow d → CZWindow d
  dilationCZ_toSignal : ∀ g : CZWindow d, (dilationCZ g).toSignal = dilationL2 g.toSignal
  dilation_timeFreqShift :
    ∀ (x ω : RealCoord d) (f : SignalSpace d),
      dilationL2 (timeFreqShiftL2 x ω f) =
        timeFreqShiftL2 (timeMap x) (freqMap ω) (dilationL2 f)

/--
Invertible rational dilation data for the positive direction.

The negative direction only needs the one-way map on fixed `C_Z` windows stored in
`RationalCoordinateDilation`.  The positive direction constructs standard-side windows and pulls
them back, so it needs an equivalence on `CZWindow d`.
-/
structure InvertibleRationalCoordinateDilation (d : ℕ) where
  base : RationalCoordinateDilation d
  dilationCZEquiv : CZWindow d ≃ CZWindow d
  dilationCZEquiv_apply :
    ∀ g : CZWindow d, dilationCZEquiv g = base.dilationCZ g
  dilationCZEquiv_toSignal :
    ∀ g : CZWindow d, (dilationCZEquiv g).toSignal = base.dilationL2 g.toSignal

namespace RationalCoordinateDilation

variable {d : ℕ} (A : RationalCoordinateDilation d)

/-- The phase-space map `(x,ω) ↦ (A⁻¹x,Aᵀω)` abstracted as data. -/
noncomputable def phaseMap (p : PhaseSpace d) : PhaseSpace d :=
  (A.timeMap p.1, A.freqMap p.2)

/-- The inverse phase-space map attached to `phaseMap`. -/
noncomputable def phaseMapInv (p : PhaseSpace d) : PhaseSpace d :=
  (A.timeMap.symm p.1, A.freqMap.symm p.2)

theorem phaseMap_phaseMapInv (p : PhaseSpace d) :
    A.phaseMap (A.phaseMapInv p) = p := by
  ext <;> simp [phaseMap, phaseMapInv]

theorem phaseMapInv_phaseMap (p : PhaseSpace d) :
    A.phaseMapInv (A.phaseMap p) = p := by
  ext <;> simp [phaseMap, phaseMapInv]

theorem dilation_timeFreqShift_phaseMapInv (p : PhaseSpace d) (f : SignalSpace d) :
    A.dilationL2 (timeFreqShiftL2 (A.phaseMapInv p).1 (A.phaseMapInv p).2 f) =
      timeFreqShiftL2 p.1 p.2 (A.dilationL2 f) := by
  have h := A.dilation_timeFreqShift (A.phaseMapInv p).1 (A.phaseMapInv p).2 f
  simpa [phaseMapInv] using h

end RationalCoordinateDilation

namespace CZWindow

/-- Namespace-level spelling of rational dilation preservation for `C_Z` windows. -/
noncomputable def dilation {d : ℕ} (A : RationalCoordinateDilation d)
    (g : CZWindow d) : CZWindow d :=
  A.dilationCZ g

theorem dilation_toSignal {d : ℕ} (A : RationalCoordinateDilation d) (g : CZWindow d) :
    (dilation A g).toSignal = A.dilationL2 g.toSignal :=
  A.dilationCZ_toSignal g

end CZWindow

end Common
end SchwartzGaborFrames
