/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.PublicZakBridge
import SchwartzGaborFrames.Common.ZakTransformL2

/-!
# Bridge from the constructed Zak transform to the public comparator

This file connects the internal `Common.zakL2` construction to the self-contained public
`SchwartzGaborFrames.BridgeLemmas` statement.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

open SchwartzGaborFrames.Comparator

/-- The internal constructed Zak transform, cast to the public `SignalSpace`/`ZakCodomain`. -/
def commonZakL2Public {d : ℕ} (hd : 0 < d) :
    SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d := by
  simpa [SignalSpace, ZakCodomain, zakTorusMeasure,
    SchwartzGaborFrames.Common.SignalSpace,
    SchwartzGaborFrames.Common.ZakCodomain,
    SchwartzGaborFrames.Common.phaseTorusMeasure] using
      (SchwartzGaborFrames.Common.zakL2 (d := d) (q := 1)
        (show 0 < (1 : ℕ) by norm_num) hd)

/-- At `q = 1`, the internal torus representative is the public fundamental representative. -/
theorem phaseRep_one_eq_fundamentalPhaseRep {d : ℕ} :
    SchwartzGaborFrames.Common.phaseRep (d := d) (q := 1)
      (show 0 < (1 : ℕ) by norm_num) = fundamentalPhaseRep := by
  funext z
  ext i
  · simp [SchwartzGaborFrames.Common.phaseRep, fundamentalPhaseRep]
  · simp [SchwartzGaborFrames.Common.phaseRep, fundamentalPhaseRep]

private theorem common_intVec_eq_intVec {d : ℕ} (n : Fin d → ℤ) :
    SchwartzGaborFrames.Common.intVec n = intVec n := by
  rfl

/-- The internal Schwartz-level torus Zak formula at `q = 1` is the public formula. -/
theorem common_zakTorus_one_eq_schwartzZakOnTorus {d : ℕ}
    (f : SchwartzMap (RealCoord d) ℂ) :
    SchwartzGaborFrames.Common.zakTorus (d := d) (q := 1)
      (show 0 < (1 : ℕ) by norm_num) f = schwartzZakOnTorus f := by
  funext z
  simp only [SchwartzGaborFrames.Common.zakTorus,
    SchwartzGaborFrames.Common.zakRaw,
    phaseRep_one_eq_fundamentalPhaseRep,
    schwartzZakOnTorus, schwartzZak,
    SchwartzGaborFrames.Common.lambdaOfInt_one]
  simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
  apply tsum_congr
  intro n
  have harg : (fundamentalPhaseRep z).1 - SchwartzGaborFrames.Common.intVec n =
      (fundamentalPhaseRep z).1 - fun i => (n i : ℝ) := by
    ext i
    simp [SchwartzGaborFrames.Common.intVec]
  rw [harg]
  simp [phase, SchwartzGaborFrames.Common.dotProduct, _root_.dotProduct,
    SchwartzGaborFrames.Common.intVec]

/-- The internal constructed `L²` Zak transform satisfies the public characterization. -/
theorem common_zakL2_isUnitaryZakTransform {d : ℕ} :
    IsUnitaryZakTransform (d := d) commonZakL2Public := by
  intro hd f
  have h := SchwartzGaborFrames.Common.zakL2_eq_zakTorus_ae
    (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f
  rw [common_zakTorus_one_eq_schwartzZakOnTorus] at h
  simpa [commonZakL2Public, zakTorusMeasure,
    SchwartzGaborFrames.Common.phaseTorusMeasure] using h

/-- Constructive proof-side version of the public Zak-existence statement. -/
theorem exists_unitaryZakTransform_from_common (d : ℕ) :
    ∃ ZL2 : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d, IsUnitaryZakTransform ZL2 :=
  ⟨commonZakL2Public, common_zakL2_isUnitaryZakTransform⟩

end SchwartzGaborFrames.BridgeLemmas

end
