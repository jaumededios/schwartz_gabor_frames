/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.ZakBridge
import SchwartzGaborFrames.Common.CZWindows

/-!
# Bridge from the public `C_Z` predicate to the internal `CZWindow`

The public comparator file defines `CZ d` directly in terms of the visible `L²` Zak transform
and a continuous quasiperiodic representative.  The implementation uses the older
`Common.CZWindow` structure.  This file proves that the public predicate supplies exactly the
data needed by the internal structure.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

open SchwartzGaborFrames.Comparator

private theorem common_phaseShift_eq_phaseShift {d : ℕ}
    (n m : Fin d → ℤ) (p : PhaseSpace d) :
    SchwartzGaborFrames.Common.phaseShift n m p =
      p + ((fun i => (n i : ℝ)), (fun i => (m i : ℝ))) := by
  ext i <;> simp [SchwartzGaborFrames.Common.phaseShift,
    SchwartzGaborFrames.Common.intVec]

private theorem common_twistPhase_eq_twistPhase {d : ℕ}
    (n : Fin d → ℤ) (v : RealCoord d) :
    SchwartzGaborFrames.Common.twistPhase n v = phase (fun i => (n i : ℝ)) v := by
  simp [SchwartzGaborFrames.Common.twistPhase, phase,
    SchwartzGaborFrames.Common.dotProduct, SchwartzGaborFrames.Common.intVec,
    _root_.dotProduct]

/-- Public Zak quasiperiodicity is the same scalar law as the internal project predicate. -/
theorem isZakQuasiperiodic_iff_common {d : ℕ} (Z : PhaseSpace d → ℂ) :
    IsZakQuasiperiodic Z ↔ SchwartzGaborFrames.Common.IsZakQuasiperiodic Z := by
  constructor
  · intro h n m p
    rw [common_phaseShift_eq_phaseShift, common_twistPhase_eq_twistPhase]
    exact h (n, m) p
  · intro h n p
    rcases n with ⟨n, m⟩
    rw [← common_phaseShift_eq_phaseShift, ← common_twistPhase_eq_twistPhase]
    exact h n m p

/-- A public `CZ` witness can be used as an internal `Common.CZWindow`. -/
def commonCZWindowOfMem {d : ℕ} {f : SignalSpace d} (hf : f ∈ CZSet d) :
    SchwartzGaborFrames.Common.CZWindow d :=
  let Z : PhaseSpace d → ℂ := Classical.choose hf
  let hZ := Classical.choose_spec hf
  let ZL2 : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d := Classical.choose hZ.2.2
  let hZL2 := (Classical.choose_spec hZ.2.2).1
  let hZae := (Classical.choose_spec hZ.2.2).2
  { toSignal := by
      simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using f
    Z := Z
    continuous_Z := hZ.1
    quasiperiodic_Z := (isZakQuasiperiodic_iff_common Z).mp hZ.2.1
    zak_ae_eq := by
      intro hd
      have hpublic := hZae hd
      have hZeq : commonZakL2Public hd f = ZL2 hd f :=
        unitaryZakTransform_apply_eq_of_isUnitary common_zakL2_isUnitaryZakTransform hZL2 hd f
      rw [← hZeq] at hpublic
      rw [phaseRep_one_eq_fundamentalPhaseRep]
      simpa [commonZakL2Public, zakTorusMeasure,
        SchwartzGaborFrames.Common.phaseTorusMeasure,
        SchwartzGaborFrames.Common.SignalSpace] using hpublic }

/-- The signal stored in the internal `CZWindow` converted from a public witness is the original
public signal. -/
theorem commonCZWindowOfMem_toSignal {d : ℕ} {f : SignalSpace d} (hf : f ∈ CZSet d) :
    (commonCZWindowOfMem hf).toSignal = f := by
  simp [commonCZWindowOfMem, SchwartzGaborFrames.Common.SignalSpace]

/-- An internal `Common.CZWindow` supplies a public `CZ` witness. -/
theorem commonCZWindow_mem_CZ {d : ℕ} (g : SchwartzGaborFrames.Common.CZWindow d) :
    (g.toSignal : SignalSpace d) ∈ CZSet d := by
  refine ⟨g.Z, ?_⟩
  constructor
  · exact g.continuous_Z
  constructor
  · exact (isZakQuasiperiodic_iff_common g.Z).mpr g.quasiperiodic_Z
  · refine ⟨commonZakL2Public, common_zakL2_isUnitaryZakTransform, ?_⟩
    intro hd
    have hcommon := g.zak_ae_eq hd
    rw [phaseRep_one_eq_fundamentalPhaseRep] at hcommon
    simpa [commonZakL2Public, zakTorusMeasure,
      SchwartzGaborFrames.Common.phaseTorusMeasure,
      SchwartzGaborFrames.Common.SignalSpace] using hcommon

end SchwartzGaborFrames.BridgeLemmas

end
