/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.ImportedMathlib

/-!
# Common/TorusPositivity

Compactness/Haar-measure positivity upgrade on `UnitAddTorus`.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped MeasureTheory

/-!
### Note on `IsOpenPosMeasure` instance

The Mathlib `IsAddHaarMeasure` instance on `volume : Measure (UnitAddTorus ι)`
automatically satisfies `IsOpenPosMeasure` via
`Measure.IsAddHaarMeasure.toIsOpenPosMeasure`. No manual instance declaration
is required; this is resolved by Mathlib automatically as of Lean 4.2+.
-/

/-! ### Public theorem block A: a.e. lower bound ⇒ everywhere lower bound -/

theorem continuous_ge_of_ae_ge {ι : Type*} [Finite ι]
    {μ : MeasureTheory.Measure (UnitAddTorus ι)} [μ.IsOpenPosMeasure]
    {f : UnitAddTorus ι → ℝ} {A : ℝ}
    (hf : Continuous f)
    (hA : ∀ᵐ x ∂μ, A ≤ f x) :
    ∀ x, A ≤ f x := by
  letI := Fintype.ofFinite ι
  intro x
  by_contra hx
  let s : Set (UnitAddTorus ι) := {y | f y < A}
  have hsOpen : IsOpen s := by
    simpa [s] using (isOpen_lt hf continuous_const : IsOpen {y | f y < A})
  have hx_lt : f x < A := lt_of_not_ge hx
  have hx_mem : x ∈ s := by
    simpa [s] using hx_lt
  have hzero :
      μ s = 0 := by
    rw [MeasureTheory.ae_iff] at hA
    simpa [s, not_le] using hA
  have hempty : s = ∅ := hsOpen.eq_empty_of_measure_zero hzero
  have : x ∈ (∅ : Set (UnitAddTorus ι)) := by
    simp [hempty] at hx_mem
  simp at this

/-! ### Public theorem block B: positivity upgrade from a positive lower bound

Note: the abstract statement "continuous + a.e. strictly positive ⇒ everywhere
strictly positive" is mathematically false without a positive lower bound
(e.g. a continuous non-negative function vanishing at a single point is a.e.
strictly positive). The correct theorem requires an explicit `A > 0` lower
bound, which in the downstream application is supplied by the lower frame
bound. This is the version needed by the downstream frame-bound application.
-/

theorem continuous_pos_of_ae_ge_of_pos {ι : Type*} [Finite ι]
    {μ : MeasureTheory.Measure (UnitAddTorus ι)} [μ.IsOpenPosMeasure]
    {f : UnitAddTorus ι → ℝ} {A : ℝ}
    (hf : Continuous f) (hA_pos : 0 < A)
    (hA : ∀ᵐ x ∂μ, A ≤ f x) :
    ∀ x, 0 < f x := by
  letI := Fintype.ofFinite ι
  intro x
  exact hA_pos.trans_le (continuous_ge_of_ae_ge hf hA x)

end Common
end SchwartzGaborFrames
