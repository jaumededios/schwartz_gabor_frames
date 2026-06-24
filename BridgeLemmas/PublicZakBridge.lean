/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.CZSurface

/-!
# Zak-transform uniqueness bridge

This proof-side file records that the public `L²` Zak transform is unique from its dense
Schwartz characterization. The public definitions come from the Mathlib-only CZ comparator
definition module.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

open SchwartzGaborFrames.Comparator

/-- Two unitary Zak transforms with the same Schwartz dense-set characterization agree. -/
theorem unitaryZakTransform_apply_eq_of_isUnitary {d : ℕ}
    {Z₁ Z₂ : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d}
    (h₁ : IsUnitaryZakTransform Z₁) (h₂ : IsUnitaryZakTransform Z₂)
    (hd : 0 < d) (f : SignalSpace d) :
    Z₁ hd f = Z₂ hd f := by
  let p : SignalSpace d → Prop := fun f => Z₁ hd f = Z₂ hd f
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq (Z₁ hd).continuous (Z₂ hd).continuous
  · intro φ
    dsimp [p]
    apply MeasureTheory.Lp.ext
    exact (h₁ hd φ).trans (h₂ hd φ).symm

/-- Extensional form of `unitaryZakTransform_apply_eq_of_isUnitary`. -/
theorem unitaryZakTransform_eq_of_isUnitary {d : ℕ}
    {Z₁ Z₂ : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d}
    (h₁ : IsUnitaryZakTransform Z₁) (h₂ : IsUnitaryZakTransform Z₂) :
    Z₁ = Z₂ := by
  funext hd
  ext f
  rw [unitaryZakTransform_apply_eq_of_isUnitary h₁ h₂ hd f]

end SchwartzGaborFrames.BridgeLemmas

end
