/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CoordinateSpaces

/-!
# Common/TimeFrequencyShifts

Translation, modulation, time-frequency shifts, and indexed Gabor families,
on Schwartz functions and on `L²`.

**Sign convention**: modulation uses `exp (+2π i ⟪ω, t⟫)` (positive-sign
Gabor convention).
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex MeasureTheory ENNReal

/-! ### Definition block A: signal spaces and bare-function operators -/

abbrev SignalSpace (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d))

noncomputable def modulationPhase {d : ℕ} (ω : RealCoord d) : RealCoord d → ℂ :=
  fun t => Complex.exp (((2 * Real.pi * Common.dotProduct ω t : ℝ) : ℂ) * Complex.I)


private lemma norm_iteratedFDeriv_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ (max ‖L‖ 1) ^ i := by
  cases i with
  | zero =>
      cases Nat.not_succ_le_zero 0 hi
  | succ j =>
      cases j with
      | zero =>
          simp [norm_iteratedFDeriv_one]
      | succ k =>
          have hfderiv : fderiv ℝ L = fun _ : E => L := by
            ext y v
            simp [ContinuousLinearMap.fderiv]
          rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := L) (n := k + 1) (x := x)]
          rw [hfderiv]
          simp [iteratedFDeriv_const_of_ne]

private lemma hasTemperateGrowth_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fun x => ((f x : ℝ) : ℂ)) := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasTemperateGrowth.comp hf

private lemma hasTemperateGrowth_sin_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : Function.HasTemperateGrowth (fun x : E => Real.sin (L x)) := by
  refine ⟨Real.contDiff_sin.comp L.contDiff, ?_⟩
  intro n
  refine ⟨0, (n.factorial : ℝ) * (max ‖L‖ 1) ^ n, ?_⟩
  intro x
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.sin (L x)‖ ≤ 1 := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one i (L x)
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i L x‖ ≤ (max ‖L‖ 1) ^ i := by
    intro i hi1 hi2
    exact norm_iteratedFDeriv_clm_le L hi1 x
  have hs : ContDiff ℝ (n : WithTop ℕ∞) Real.sin :=
    Real.contDiff_sin.of_le (by exact_mod_cast le_top)
  have hL : ContDiff ℝ (n : WithTop ℕ∞) L :=
    L.contDiff.of_le (by exact_mod_cast le_top)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (n : WithTop ℕ∞))
    (g := Real.sin) (f := L) hs hL le_rfl x hC hD
  simpa [pow_zero, mul_assoc, mul_left_comm, mul_comm] using h

private lemma hasTemperateGrowth_cos_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : Function.HasTemperateGrowth (fun x : E => Real.cos (L x)) := by
  refine ⟨Real.contDiff_cos.comp L.contDiff, ?_⟩
  intro n
  refine ⟨0, (n.factorial : ℝ) * (max ‖L‖ 1) ^ n, ?_⟩
  intro x
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.cos (L x)‖ ≤ 1 := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one i (L x)
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i L x‖ ≤ (max ‖L‖ 1) ^ i := by
    intro i hi1 hi2
    exact norm_iteratedFDeriv_clm_le L hi1 x
  have hs : ContDiff ℝ (n : WithTop ℕ∞) Real.cos :=
    Real.contDiff_cos.of_le (by exact_mod_cast le_top)
  have hL : ContDiff ℝ (n : WithTop ℕ∞) L :=
    L.contDiff.of_le (by exact_mod_cast le_top)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (n : WithTop ℕ∞))
    (g := Real.cos) (f := L) hs hL le_rfl x hC hD
  simpa [pow_zero, mul_assoc, mul_left_comm, mul_comm] using h

private noncomputable def modulationLinear {d : ℕ} (ω : RealCoord d) :
    RealCoord d →L[ℝ] ℝ :=
  (2 * Real.pi) • ∑ i, (ω i) • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)

@[simp] private lemma modulationLinear_apply {d : ℕ} (ω t : RealCoord d) :
    modulationLinear ω t = 2 * Real.pi * Common.dotProduct ω t := by
  simp [modulationLinear, Common.dotProduct, Finset.mul_sum, mul_assoc]

private lemma modulationPhase_eq_trig {d : ℕ} (ω : RealCoord d) :
    modulationPhase ω = fun t =>
      ((Real.cos (modulationLinear ω t) : ℝ) : ℂ) +
        (((Real.sin (modulationLinear ω t) : ℝ) : ℂ) * Complex.I) := by
  funext t
  rw [modulationLinear_apply, modulationPhase, Complex.exp_ofReal_mul_I]

private lemma modulationPhase_cos_part_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth
      (fun t : RealCoord d => ((Real.cos (modulationLinear ω t) : ℝ) : ℂ)) := by
  exact hasTemperateGrowth_ofReal_comp (hasTemperateGrowth_cos_clm (modulationLinear ω))

private lemma modulationPhase_sin_part_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth
      (fun t : RealCoord d => ((Real.sin (modulationLinear ω t) : ℝ) : ℂ)) := by
  exact hasTemperateGrowth_ofReal_comp (hasTemperateGrowth_sin_clm (modulationLinear ω))

private lemma modulationPhase_trig_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth
      (fun t : RealCoord d =>
        ((Real.cos (modulationLinear ω t) : ℝ) : ℂ) +
          (((Real.sin (modulationLinear ω t) : ℝ) : ℂ) * Complex.I)) := by
  have hcos := modulationPhase_cos_part_hasTemperateGrowth ω
  have hsin := modulationPhase_sin_part_hasTemperateGrowth ω
  have hI : Function.HasTemperateGrowth (fun _ : RealCoord d => (Complex.I : ℂ)) :=
    Function.HasTemperateGrowth.const Complex.I
  exact hcos.add (hsin.mul hI)

theorem modulationPhase_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth (modulationPhase ω) := by
  simpa [modulationPhase_eq_trig] using modulationPhase_trig_hasTemperateGrowth ω

theorem modulationPhase_contDiff {d : ℕ} (ω : RealCoord d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (modulationPhase ω) := by
  unfold modulationPhase Common.dotProduct
  refine Complex.contDiff_exp.comp ?_
  change ContDiff ℝ (↑(⊤ : ℕ∞))
    (fun t : RealCoord d => (((2 * Real.pi * ∑ i, ω i * t i : ℝ) : ℂ) * Complex.I))
  have hsum : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : RealCoord d => ∑ i, ω i * t i) := by
    refine ContDiff.sum (s := Finset.univ) ?_
    intro i _
    simpa using
      (((ω i : ℝ) • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)).contDiff)
  have hreal : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun t : RealCoord d => 2 * Real.pi * ∑ i, ω i * t i) := by
    change ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun t : RealCoord d => (2 * Real.pi) * (∑ i, ω i * t i))
    exact contDiff_const.mul hsum
  have hofReal :
      ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun t : RealCoord d => ((2 * Real.pi * ∑ i, ω i * t i : ℝ) : ℂ)) := by
    change ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun t : RealCoord d => Complex.ofReal (2 * Real.pi * ∑ i, ω i * t i))
    exact Complex.ofRealCLM.contDiff.comp hreal
  exact hofReal.mul contDiff_const

noncomputable def translateFun {d : ℕ} (x : RealCoord d)
    (f : RealCoord d → ℂ) : RealCoord d → ℂ :=
  fun t => f (t - x)

noncomputable def modulateFun {d : ℕ} (ω : RealCoord d)
    (f : RealCoord d → ℂ) : RealCoord d → ℂ :=
  fun t => modulationPhase ω t * f t

noncomputable def timeFreqShiftFun {d : ℕ} (x ω : RealCoord d)
    (f : RealCoord d → ℂ) : RealCoord d → ℂ :=
  modulateFun ω (translateFun x f)


theorem translateFun_add {d : ℕ} (x y : RealCoord d) (f : RealCoord d → ℂ) :
    translateFun (x + y) f = translateFun x (translateFun y f) := by
  funext t
  simp [translateFun, sub_eq_add_neg, add_assoc, add_comm]

theorem timeFreqShiftFun_translate_split {d : ℕ} (x y ω : RealCoord d)
    (f : RealCoord d → ℂ) :
    timeFreqShiftFun (x + y) ω f = timeFreqShiftFun x ω (translateFun y f) := by
  funext t
  simp [timeFreqShiftFun, modulateFun, translateFun, sub_eq_add_neg, add_assoc, add_comm]

/-! ### Definition block B: operators on Schwartz functions -/

/-- Translation of a Schwartz function: `fun t => g (t - x)`.

This is implemented by composing `g` with the affine map `t ↦ t - x`
via `SchwartzMap.compSubConstCLM`. -/
noncomputable def translateSchwartz {d : ℕ} (x : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) : SchwartzMap (RealCoord d) ℂ :=
  (SchwartzMap.compSubConstCLM (𝕜 := ℂ) (F := ℂ) x) g


@[simp] theorem translateSchwartz_apply {d : ℕ} (x : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) (t : RealCoord d) :
    translateSchwartz x g t = g (t - x) := by
  exact SchwartzMap.compSubConstCLM_apply (𝕜 := ℂ) (F := ℂ) g x t

/-- Modulation of a Schwartz function:
`fun t => Complex.exp (2π i ⟪ω, t⟫) * g t`.

Positive-sign convention. This is implemented using `SchwartzMap.smulLeftCLM`
with the temperate-growth multiplier `modulationPhase ω`. -/
noncomputable def modulateSchwartz {d : ℕ} (ω : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) : SchwartzMap (RealCoord d) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (modulationPhase ω) g

@[simp] theorem modulateSchwartz_apply {d : ℕ} (ω : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) (t : RealCoord d) :
    modulateSchwartz ω g t = modulationPhase ω t * g t := by
  simpa using
    (SchwartzMap.smulLeftCLM_apply_apply
      (F := ℂ) (g := modulationPhase ω)
      (hg := modulationPhase_hasTemperateGrowth ω) g t)

/-- Combined time-frequency shift on Schwartz functions:
modulate-after-translate. -/
noncomputable def timeFreqShiftSchwartz {d : ℕ} (x ω : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) : SchwartzMap (RealCoord d) ℂ :=
  modulateSchwartz ω (translateSchwartz x g)


theorem timeFreqShiftSchwartz_translate_split {d : ℕ} (x y ω : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    timeFreqShiftSchwartz (x + y) ω g =
      timeFreqShiftSchwartz x ω (translateSchwartz y g) := by
  ext t
  simp [timeFreqShiftSchwartz, modulateSchwartz_apply, translateSchwartz_apply,
    sub_eq_add_neg, add_assoc, add_comm]

/-! ### Definition block C: induced operators on `L²` -/

/-- Translation on `L²` induced by `t ↦ t - x`.

This is built from `MeasureTheory.Lp.compMeasurePreservingₗᵢ` in both
directions, using that `t ↦ t - x` and `t ↦ t + x` are measure-preserving
under Lebesgue measure on `Fin d → ℝ` and inverse to one another. -/
noncomputable def translateL2 {d : ℕ} (x : RealCoord d) :
    SignalSpace d ≃ₗᵢ[ℂ] SignalSpace d :=
  let hsub : MeasureTheory.MeasurePreserving
      (fun t : RealCoord d => t - x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x
  let hadd : MeasureTheory.MeasurePreserving
      (fun t : RealCoord d => t + x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_right MeasureTheory.volume x
  let F := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun t : RealCoord d => t - x) hsub
  let G := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun t : RealCoord d => t + x) hadd
  { toFun := F
    invFun := G
    left_inv := by
      intro f
      apply Subtype.ext
      apply MeasureTheory.AEEqFun.ext
      have hGF :
          ↑↑(G (F f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
            fun t => ((F f : SignalSpace d) : RealCoord d → ℂ) (t + x) :=
        MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
      have hF :
          ↑↑(F f : SignalSpace d) =ᵐ[MeasureTheory.volume]
            fun t => (f : RealCoord d → ℂ) (t - x) :=
        MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
      have hF_shift :
          (fun t => ((F f : SignalSpace d) : RealCoord d → ℂ) (t + x))
            =ᵐ[MeasureTheory.volume]
              fun t => (f : RealCoord d → ℂ) ((t + x) - x) := by
        exact hadd.quasiMeasurePreserving.ae_eq hF
      refine hGF.trans (hF_shift.trans ?_)
      filter_upwards with t
      simp
    right_inv := by
      intro f
      apply Subtype.ext
      apply MeasureTheory.AEEqFun.ext
      have hFG :
          ↑↑(F (G f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
            fun t => ((G f : SignalSpace d) : RealCoord d → ℂ) (t - x) :=
        MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
      have hG :
          ↑↑(G f : SignalSpace d) =ᵐ[MeasureTheory.volume]
            fun t => (f : RealCoord d → ℂ) (t + x) :=
        MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
      have hG_shift :
          (fun t => ((G f : SignalSpace d) : RealCoord d → ℂ) (t - x))
            =ᵐ[MeasureTheory.volume]
              fun t => (f : RealCoord d → ℂ) ((t - x) + x) := by
        exact hsub.quasiMeasurePreserving.ae_eq hG
      refine hFG.trans (hG_shift.trans ?_)
      filter_upwards with t
      simp
    map_add' := F.map_add
    map_smul' := F.map_smul
    norm_map' := F.norm_map }

theorem modulationPhase_continuous {d : ℕ} (ω : RealCoord d) :
    Continuous (modulationPhase ω) := by
  unfold modulationPhase
  have hdot : Continuous (fun t : RealCoord d => Common.dotProduct ω t) := by
    simpa [Common.dotProduct] using
      (Continuous.dotProduct continuous_const continuous_id)
  have hscalar :
      Continuous (fun t : RealCoord d => ((2 * Real.pi * Common.dotProduct ω t : ℝ) : ℂ)) := by
    exact Complex.continuous_ofReal.comp (continuous_const.mul hdot)
  exact Complex.continuous_exp.comp (hscalar.mul continuous_const)

@[simp] theorem norm_modulationPhase {d : ℕ} (ω : RealCoord d) (t : RealCoord d) :
    ‖modulationPhase ω t‖ = 1 := by
  simpa [modulationPhase] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * Common.dotProduct ω t)

@[simp] theorem modulationPhase_neg {d : ℕ} (ω : RealCoord d) (t : RealCoord d) :
    modulationPhase (-ω) t = (modulationPhase ω t)⁻¹ := by
  unfold modulationPhase
  have hdot : Common.dotProduct (-ω) t = -(Common.dotProduct ω t) := by
    simp [Common.dotProduct]
  rw [hdot]
  have hexp :
      (((2 * Real.pi * (-(Common.dotProduct ω t)) : ℝ) : ℂ) * Complex.I) =
        -((((2 * Real.pi * Common.dotProduct ω t : ℝ) : ℂ) * Complex.I)) := by
    simp [mul_comm]
  rw [hexp, Complex.exp_neg]

theorem modulationPhase_neg_mul {d : ℕ} (ω : RealCoord d) (t : RealCoord d) :
    modulationPhase (-ω) t * modulationPhase ω t = 1 := by
  rw [modulationPhase_neg]
  exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

theorem modulationPhase_mul_neg {d : ℕ} (ω : RealCoord d) (t : RealCoord d) :
    modulationPhase ω t * modulationPhase (-ω) t = 1 := by
  rw [mul_comm]
  exact modulationPhase_neg_mul ω t

theorem modulationPhase_memLp_top {d : ℕ} (ω : RealCoord d) :
    MeasureTheory.MemLp (modulationPhase ω) ∞
      (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) := by
  refine MeasureTheory.memLp_top_of_bound
    (modulationPhase_continuous ω).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun t => by
    exact (norm_modulationPhase ω t).le

noncomputable def modulationPhaseLp {d : ℕ} (ω : RealCoord d) :
    MeasureTheory.Lp ℂ ∞ (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) :=
  (modulationPhase_memLp_top ω).toLp (modulationPhase ω)

theorem modulationPhaseLp_coeFn {d : ℕ} (ω : RealCoord d) :
    ((modulationPhaseLp ω : MeasureTheory.Lp ℂ ∞
      (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d))) : RealCoord d → ℂ)
      =ᵐ[MeasureTheory.volume] modulationPhase ω := by
  simpa [modulationPhaseLp] using
    (MeasureTheory.MemLp.coeFn_toLp (modulationPhase_memLp_top ω))

theorem coeFn_modulationPhaseLp_smul {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    ((modulationPhaseLp ω • f : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
      fun t => modulationPhase ω t * (f : RealCoord d → ℂ) t := by
  have hsmul :
    ((modulationPhaseLp ω • f : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
      fun t =>
        ((modulationPhaseLp ω : MeasureTheory.Lp ℂ ∞
          (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d))) :
          RealCoord d → ℂ) t * (f : RealCoord d → ℂ) t := by
    simpa using (MeasureTheory.Lp.coeFn_lpSMul (modulationPhaseLp ω) f)
  refine hsmul.trans ?_
  filter_upwards [modulationPhaseLp_coeFn ω] with t ht
  simp [ht]

theorem modulationPhaseLp_left_inv {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    modulationPhaseLp (-ω) • (modulationPhaseLp ω • f) = f := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have hOuter :
      ↑↑(modulationPhaseLp (-ω) • (modulationPhaseLp ω • f) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase (-ω) t *
            ((modulationPhaseLp ω • f : SignalSpace d) : RealCoord d → ℂ) t := by
    refine (MeasureTheory.Lp.coeFn_lpSMul (modulationPhaseLp (-ω))
      (modulationPhaseLp ω • f)).trans ?_
    filter_upwards [modulationPhaseLp_coeFn (-ω)] with t ht
    simp [ht]
  refine hOuter.trans ?_
  filter_upwards [coeFn_modulationPhaseLp_smul ω f] with t ht
  have hz : modulationPhase ω t ≠ 0 := by
    simp [modulationPhase]
  simp [ht, hz]

theorem modulationPhaseLp_right_inv {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    modulationPhaseLp ω • (modulationPhaseLp (-ω) • f) = f := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have hOuter :
      ↑↑(modulationPhaseLp ω • (modulationPhaseLp (-ω) • f) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase ω t *
            ((modulationPhaseLp (-ω) • f : SignalSpace d) : RealCoord d → ℂ) t := by
    refine (MeasureTheory.Lp.coeFn_lpSMul (modulationPhaseLp ω)
      (modulationPhaseLp (-ω) • f)).trans ?_
    filter_upwards [modulationPhaseLp_coeFn ω] with t ht
    simp [ht]
  refine hOuter.trans ?_
  filter_upwards [coeFn_modulationPhaseLp_smul (-ω) f] with t ht
  have hz : modulationPhase ω t ≠ 0 := by
    simp [modulationPhase]
  simp [ht, hz]

theorem modulationPhaseLp_norm_le_one {d : ℕ} (ω : RealCoord d) :
    ‖modulationPhaseLp ω‖ ≤ 1 := by
  by_cases hvol : (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) = 0
  · simp [modulationPhaseLp, MeasureTheory.Lp.norm_toLp, hvol]
  · rw [modulationPhaseLp, MeasureTheory.Lp.norm_toLp]
    have hbound :
        MeasureTheory.eLpNorm (modulationPhase ω) ∞
          (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) ≤
            MeasureTheory.eLpNorm (fun _ : RealCoord d => (1 : ℂ)) ∞
              (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) := by
      exact MeasureTheory.eLpNorm_mono_ae <| Filter.Eventually.of_forall fun t => by
        rw [norm_one]
        exact (norm_modulationPhase ω t).le
    have hconst :
        MeasureTheory.eLpNorm (fun _ : RealCoord d => (1 : ℂ)) ∞
          (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) = (1 : ℝ≥0∞) := by
      simp [MeasureTheory.eLpNorm_exponent_top, MeasureTheory.eLpNormEssSup_const, hvol]
    have hbound' :
        MeasureTheory.eLpNorm (modulationPhase ω) ∞
          (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)) ≤ (1 : ℝ≥0∞) := by
      exact hbound.trans_eq hconst
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hbound'

/-- Modulation on `L²` by the unit-modulus multiplier
`fun t => Complex.exp (2 * Real.pi * Complex.I * (dotProduct ω t : ℂ))`.

This is implemented as scalar multiplication by the `L∞` element
`modulationPhaseLp ω`. The inverse is scalar multiplication by
`modulationPhaseLp (-ω)`, and isometry follows from the pointwise identity
`‖modulationPhase ω t‖ = 1`. -/
noncomputable def modulateL2 {d : ℕ} (ω : RealCoord d) :
    SignalSpace d ≃ₗᵢ[ℂ] SignalSpace d :=
  let m := modulationPhaseLp ω
  let mInv := modulationPhaseLp (-ω)
  { toFun := fun f => m • f
    invFun := fun f => mInv • f
    left_inv := modulationPhaseLp_left_inv ω
    right_inv := modulationPhaseLp_right_inv ω
    map_add' := by
      intro f g
      simpa using (MeasureTheory.Lp.add_smul m f g)
    map_smul' := by
      intro c f
      apply Subtype.ext
      apply MeasureTheory.AEEqFun.ext
      have hcf :
          ((c • f : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
            fun t => c * (f : RealCoord d → ℂ) t := by
        simpa using (MeasureTheory.Lp.coeFn_smul c f)
      have hright :
          ((c • (m • f) : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
            fun t => c * ((m • f : SignalSpace d) : RealCoord d → ℂ) t := by
        simpa using (MeasureTheory.Lp.coeFn_smul c (m • f))
      have hleft :
          (fun t => modulationPhase ω t * ((c • f : SignalSpace d) : RealCoord d → ℂ) t)
            =ᵐ[MeasureTheory.volume]
              fun t => modulationPhase ω t * (c * (f : RealCoord d → ℂ) t) := by
        filter_upwards [hcf] with t ht
        simp [ht]
      have hmid :
          (fun t => modulationPhase ω t * (c * (f : RealCoord d → ℂ) t))
            =ᵐ[MeasureTheory.volume]
              fun t => c * (modulationPhase ω t * (f : RealCoord d → ℂ) t) :=
        Filter.EventuallyEq.of_eq <| by
          funext t
          simp [mul_left_comm]
      have hright' :
          ((c • (m • f) : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
            fun t => c * (modulationPhase ω t * (f : RealCoord d → ℂ) t) := by
        exact hright.trans <| by
          filter_upwards [coeFn_modulationPhaseLp_smul ω f] with t ht
          rw [ht]
      exact (coeFn_modulationPhaseLp_smul ω (c • f)).trans (hleft.trans (hmid.trans hright'.symm))
    norm_map' := by
      intro f
      have hforward : ‖m • f‖ ≤ ‖f‖ := by
        calc
          ‖m • f‖ ≤ ‖m‖ * ‖f‖ := MeasureTheory.Lp.norm_smul_le m f
          _ ≤ 1 * ‖f‖ := by
            gcongr
            exact modulationPhaseLp_norm_le_one ω
          _ = ‖f‖ := by simp
      have hback : ‖f‖ ≤ ‖m • f‖ := by
        calc
          ‖f‖ = ‖mInv • (m • f)‖ := by rw [modulationPhaseLp_left_inv ω f]
          _ ≤ ‖mInv‖ * ‖m • f‖ := MeasureTheory.Lp.norm_smul_le mInv (m • f)
          _ ≤ 1 * ‖m • f‖ := by
            gcongr
            exact modulationPhaseLp_norm_le_one (-ω)
          _ = ‖m • f‖ := by simp
      exact le_antisymm hforward hback }

theorem coeFn_modulateL2 {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    ↑↑(modulateL2 ω f : SignalSpace d) =ᵐ[MeasureTheory.volume]
      fun t => modulationPhase ω t * (f : RealCoord d → ℂ) t := by
  simpa [modulateL2] using coeFn_modulationPhaseLp_smul ω f

theorem modulateL2_apply {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    modulateL2 ω f = modulationPhaseLp ω • f := by
  rfl

theorem modulateL2_symm_apply {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    (modulateL2 ω).symm f = modulationPhaseLp (-ω) • f := by
  rfl

theorem modulateL2_symm_eq {d : ℕ} (ω : RealCoord d) :
    (modulateL2 ω).symm = modulateL2 (-ω) := by
  ext f
  rfl

theorem coeFn_modulateL2_symm {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    ↑↑((modulateL2 ω).symm f : SignalSpace d) =ᵐ[MeasureTheory.volume]
      fun t => modulationPhase (-ω) t * (f : RealCoord d → ℂ) t := by
  simpa [modulateL2_symm_eq] using coeFn_modulateL2 (-ω) f

theorem norm_modulateL2 {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    ‖modulateL2 ω f‖ = ‖f‖ := by
  exact (modulateL2 ω).norm_map f

theorem norm_modulateL2_symm {d : ℕ} (ω : RealCoord d) (f : SignalSpace d) :
    ‖(modulateL2 ω).symm f‖ = ‖f‖ := by
  exact (modulateL2 ω).symm.norm_map f

noncomputable def timeFreqShiftL2 {d : ℕ} (x ω : RealCoord d) :
    SignalSpace d ≃ₗᵢ[ℂ] SignalSpace d :=
  (translateL2 x).trans (modulateL2 ω)

theorem timeFreqShiftL2_eq_modulate_translate {d : ℕ} (x ω : RealCoord d) :
    timeFreqShiftL2 x ω = (translateL2 x).trans (modulateL2 ω) := by
  rfl

theorem translateL2_add {d : ℕ} (x y : RealCoord d) (f : SignalSpace d) :
    translateL2 (x + y) f = translateL2 x (translateL2 y f) := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have hxy :
      ↑↑(translateL2 (x + y) f : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => (f : RealCoord d → ℂ) (t - (x + y)) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
  have hx :
      ↑↑(translateL2 x (translateL2 y f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => ((translateL2 y f : SignalSpace d) : RealCoord d → ℂ) (t - x) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
  have hy :
      ↑↑(translateL2 y f : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => (f : RealCoord d → ℂ) (t - y) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
  have hsub : MeasureTheory.MeasurePreserving
      (fun t : RealCoord d => t - x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x
  have hy_shift :
      (fun t => ((translateL2 y f : SignalSpace d) : RealCoord d → ℂ) (t - x))
        =ᵐ[MeasureTheory.volume]
          fun t => (f : RealCoord d → ℂ) ((t - x) - y) := by
    exact hsub.quasiMeasurePreserving.ae_eq hy
  refine hxy.trans (hx.trans ?_).symm
  refine hy_shift.trans ?_
  filter_upwards with t
  simp [sub_eq_add_neg, add_assoc, add_comm]


theorem timeFreqShiftL2_translate_split {d : ℕ} (x y ω : RealCoord d)
    (f : SignalSpace d) :
    timeFreqShiftL2 (x + y) ω f = timeFreqShiftL2 x ω (translateL2 y f) := by
  simp [timeFreqShiftL2, translateL2_add]

/-! ### Definition block C'': Schwartz↔L² coercion compatibility -/

theorem translateSchwartz_toLp {d : ℕ} (x : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    (translateSchwartz x g).toLp 2 MeasureTheory.volume
      = translateL2 x (g.toLp 2 MeasureTheory.volume) := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have htrans :
      ↑↑((translateSchwartz x g).toLp 2 MeasureTheory.volume : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => (translateSchwartz x g : RealCoord d → ℂ) t :=
    SchwartzMap.coeFn_toLp _ _ _
  have hLp :
      ↑↑(translateL2 x (g.toLp 2 MeasureTheory.volume) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => ((g.toLp 2 MeasureTheory.volume : SignalSpace d) : RealCoord d → ℂ) (t - x) := by
    simpa [translateL2] using
      (MeasureTheory.Lp.coeFn_compMeasurePreserving
        (g.toLp 2 MeasureTheory.volume)
        (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x))
  have hg :
      ↑↑(g.toLp 2 MeasureTheory.volume : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => (g : RealCoord d → ℂ) t :=
    SchwartzMap.coeFn_toLp _ _ _
  have hsub : MeasureTheory.MeasurePreserving
      (fun t : RealCoord d => t - x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x
  have hg_shift :
      (fun t => ((g.toLp 2 MeasureTheory.volume : SignalSpace d) : RealCoord d → ℂ) (t - x))
        =ᵐ[MeasureTheory.volume]
          fun t => (g : RealCoord d → ℂ) (t - x) := by
    exact hsub.quasiMeasurePreserving.ae_eq hg
  refine htrans.trans ?_
  refine (Filter.EventuallyEq.of_eq ?_).trans (hg_shift.symm.trans hLp.symm)
  funext t
  exact SchwartzMap.compSubConstCLM_apply (𝕜 := ℂ) (f := g) (a := x) (x := t)

theorem modulateSchwartz_toLp {d : ℕ} (ω : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    (modulateSchwartz ω g).toLp 2 MeasureTheory.volume
      = modulateL2 ω (g.toLp 2 MeasureTheory.volume) := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have hmod :
      ↑↑((modulateSchwartz ω g).toLp 2 MeasureTheory.volume : SignalSpace d)
        =ᵐ[MeasureTheory.volume] fun t => (modulateSchwartz ω g : RealCoord d → ℂ) t :=
    SchwartzMap.coeFn_toLp _ _ _
  have hLp :
      ↑↑(modulateL2 ω (g.toLp 2 MeasureTheory.volume) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase ω t *
            ((g.toLp 2 MeasureTheory.volume : SignalSpace d) : RealCoord d → ℂ) t := by
    simpa using coeFn_modulateL2 ω (g.toLp 2 MeasureTheory.volume)
  have hg :
      ↑↑(g.toLp 2 MeasureTheory.volume : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => (g : RealCoord d → ℂ) t :=
    SchwartzMap.coeFn_toLp _ _ _
  have hmul :
      (fun t => modulationPhase ω t *
        ((g.toLp 2 MeasureTheory.volume : SignalSpace d) : RealCoord d → ℂ) t)
          =ᵐ[MeasureTheory.volume]
            fun t => modulationPhase ω t * (g : RealCoord d → ℂ) t := by
    filter_upwards [hg] with t ht
    simp [ht]
  refine hmod.trans ?_
  refine (Filter.EventuallyEq.of_eq ?_).trans (hmul.symm.trans hLp.symm)
  funext t
  rw [modulateSchwartz_apply]

theorem timeFreqShiftSchwartz_toLp {d : ℕ} (x ω : RealCoord d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    (timeFreqShiftSchwartz x ω g).toLp 2 MeasureTheory.volume
      = timeFreqShiftL2 x ω (g.toLp 2 MeasureTheory.volume) := by
  simp [timeFreqShiftSchwartz, timeFreqShiftL2, modulateSchwartz_toLp, translateSchwartz_toLp]

/-! ### Definition block D: indexed Gabor families -/

noncomputable def gaborFamily {ι : Type*} [Countable ι] {d : ℕ}
    (g : SignalSpace d) (σ : ι → PhaseSpace d) : ι → SignalSpace d :=
  fun i => timeFreqShiftL2 (σ i).1 (σ i).2 g

noncomputable def gaborFamilySchwartz {ι : Type*} [Countable ι] {d : ℕ}
    (g : SchwartzMap (RealCoord d) ℂ) (σ : ι → PhaseSpace d) : ι → SignalSpace d :=
  gaborFamily (g.toLp 2 MeasureTheory.volume) σ

/-- A finite multiwindow Gabor family indexed by a finite window axis and a phase-space index. -/
noncomputable def multiGaborFamily {ι : Type*} [Countable ι] {d r : ℕ}
    (g : Fin r → SignalSpace d) (σ : ι → PhaseSpace d) :
    Fin r × ι → SignalSpace d :=
  fun i => timeFreqShiftL2 (σ i.2).1 (σ i.2).2 (g i.1)

theorem gaborFamilySchwartz_eq_gaborFamily_toLp
    {ι : Type*} [Countable ι] {d : ℕ}
    (g : SchwartzMap (RealCoord d) ℂ) (σ : ι → PhaseSpace d) :
    gaborFamilySchwartz g σ = gaborFamily (g.toLp 2 MeasureTheory.volume) σ := by
  rfl

/-! ### Public theorem block E: Weyl commutation -/

-- Positive-sign modulation forces the negative sign on the commutator phase
-- `exp(-2π i ⟪x, ω⟫)` in the Weyl relation below.
theorem modulationPhase_sub {d : ℕ} (x ω t : RealCoord d) :
    modulationPhase ω (t - x) =
      Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x ω : ℂ)) *
        modulationPhase ω t := by
  unfold modulationPhase
  have hsub : Common.dotProduct ω (t - x) = Common.dotProduct ω t - Common.dotProduct x ω := by
    unfold Common.dotProduct
    rw [show (fun i => ω i * (t - x) i) = fun i => ω i * t i + -(ω i * x i) by
      funext i
      calc
        ω i * (t - x) i = ω i * (t i - x i) := by rfl
        _ = ω i * t i + -(ω i * x i) := by ring]
    rw [Finset.sum_add_distrib]
    congr 1
    simpa [Common.dotProduct] using dotProduct_comm ω x
  rw [hsub]
  have hsplit :
      (((2 * Real.pi * (Common.dotProduct ω t - Common.dotProduct x ω) : ℝ) : ℂ) * Complex.I) =
        (-2 * Real.pi * Complex.I * (Common.dotProduct x ω : ℂ)) +
          (((2 * Real.pi * Common.dotProduct ω t : ℝ) : ℂ) * Complex.I) := by
    have haux :
        Complex.I * (↑π * (2 * (↑(dotProduct ω t) + -↑(dotProduct x ω)))) =
          -(Complex.I * (↑π * (2 * ↑(dotProduct x ω)))) +
            Complex.I * (↑π * (2 * ↑(dotProduct ω t))) := by
      ring
    simpa [sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using haux
  rw [hsplit, Complex.exp_add]

theorem modulationPhase_add {d : ℕ} (ω η t : RealCoord d) :
    modulationPhase (ω + η) t = modulationPhase ω t * modulationPhase η t := by
  unfold modulationPhase
  rw [← Complex.exp_add]
  congr 1
  have hdot :
      Common.dotProduct (ω + η) t = Common.dotProduct ω t + Common.dotProduct η t := by
    simp [Common.dotProduct, add_mul, Finset.sum_add_distrib]
  rw [hdot]
  simp [mul_add, mul_comm]

theorem translateL2_modulateL2_comm {d : ℕ} (x ω : RealCoord d)
    (f : SignalSpace d) :
    translateL2 x (modulateL2 ω f) =
      Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)) •
        modulateL2 ω (translateL2 x f) := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have hleft :
      ↑↑(translateL2 x (modulateL2 ω f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => (modulateL2 ω f : SignalSpace d) (t - x) := by
    simpa [translateL2] using
      (MeasureTheory.Lp.coeFn_compMeasurePreserving
        (modulateL2 ω f) (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x))
  have hsub : MeasureTheory.MeasurePreserving
      (fun t : RealCoord d => t - x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x
  have hmodshift :
      (fun t => (modulateL2 ω f : SignalSpace d) (t - x)) =ᵐ[MeasureTheory.volume]
        fun t => modulationPhase ω (t - x) * (f : RealCoord d → ℂ) (t - x) := by
    exact hsub.quasiMeasurePreserving.ae_eq (coeFn_modulateL2 ω f)
  have hright_scalar :
      ↑↑(Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)) •
          modulateL2 ω (translateL2 x f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)) *
          ((modulateL2 ω (translateL2 x f) : SignalSpace d) : RealCoord d → ℂ) t := by
    simpa using
      (MeasureTheory.Lp.coeFn_smul
        (Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)))
        (modulateL2 ω (translateL2 x f)))
  have hright_mod :
      ((modulateL2 ω (translateL2 x f) : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
        fun t => modulationPhase ω t * ((translateL2 x f : SignalSpace d) : RealCoord d → ℂ) t :=
    coeFn_modulateL2 ω (translateL2 x f)
  have hright_trans :
      ((translateL2 x f : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
        fun t => (f : RealCoord d → ℂ) (t - x) := by
    simpa [translateL2] using
      (MeasureTheory.Lp.coeFn_compMeasurePreserving
        f (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x))
  refine hleft.trans ?_
  refine hmodshift.trans ?_
  have hphase :
      (fun t => modulationPhase ω (t - x) * (f : RealCoord d → ℂ) (t - x)) =
        fun t => Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)) *
          (modulationPhase ω t * (f : RealCoord d → ℂ) (t - x)) := by
    funext t
    rw [modulationPhase_sub]
    ring
  refine (Filter.EventuallyEq.of_eq hphase).trans ?_
  have hright_fn :
      (fun t => Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)) *
        (modulationPhase ω t * (f : RealCoord d → ℂ) (t - x))) =ᵐ[MeasureTheory.volume]
          fun t => Complex.exp (-2 * Real.pi * Complex.I * (dotProduct x ω : ℂ)) *
            ((modulateL2 ω (translateL2 x f) : SignalSpace d) : RealCoord d → ℂ) t := by
    filter_upwards [hright_mod, hright_trans] with t hmod htr
    simp [hmod, htr]
  exact hright_fn.trans hright_scalar.symm

/-! ### Public theorem block F: last-coordinate decomposition for the reduction -/

theorem timeFreqShift_last_coordinate_decomposition {d : ℕ} (x ω : RealCoord d)
    (r : ℝ) (f : SignalSpace d) :
    timeFreqShiftL2 (x + lastCoordinateShift (d := d) r) ω f =
      timeFreqShiftL2 x ω (translateL2 (lastCoordinateShift (d := d) r) f) := by
  simpa using timeFreqShiftL2_translate_split x (lastCoordinateShift (d := d) r) ω f

theorem coeFn_timeFreqShiftL2 {d : ℕ} (x ω : RealCoord d) (f : SignalSpace d) :
    ↑↑(timeFreqShiftL2 x ω f : SignalSpace d) =ᵐ[MeasureTheory.volume]
      fun t => modulationPhase ω t * (f : RealCoord d → ℂ) (t - x) := by
  have hmod :
      ↑↑(timeFreqShiftL2 x ω f : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => modulationPhase ω t * ((translateL2 x f : SignalSpace d) : RealCoord d → ℂ) t := by
    simpa [timeFreqShiftL2] using coeFn_modulateL2 ω (translateL2 x f)
  have htrans :
      ((translateL2 x f : SignalSpace d) : RealCoord d → ℂ) =ᵐ[MeasureTheory.volume]
        fun t => (f : RealCoord d → ℂ) (t - x) := by
    simpa [translateL2] using
      (MeasureTheory.Lp.coeFn_compMeasurePreserving
        f (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x))
  refine hmod.trans ?_
  filter_upwards [htrans] with t ht
  simp [ht]

theorem timeFreqShiftL2_eq_fun {d : ℕ} (x ω : RealCoord d) (f : SignalSpace d) :
    ↑↑(timeFreqShiftL2 x ω f : SignalSpace d) =ᵐ[MeasureTheory.volume]
      timeFreqShiftFun x ω (f : RealCoord d → ℂ) := by
  simpa [timeFreqShiftFun, modulateFun, translateFun] using coeFn_timeFreqShiftL2 x ω f

theorem timeFreqShiftL2_comp {d : ℕ} (x y ω η : RealCoord d) (f : SignalSpace d) :
    timeFreqShiftL2 x ω (timeFreqShiftL2 y η f) =
      Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) •
        timeFreqShiftL2 (x + y) (ω + η) f := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  have hleft₁ :
      ↑↑(timeFreqShiftL2 x ω (timeFreqShiftL2 y η f) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase ω t *
            ((timeFreqShiftL2 y η f : SignalSpace d) : RealCoord d → ℂ) (t - x) := by
    simpa [timeFreqShiftFun, modulateFun, translateFun] using
      timeFreqShiftL2_eq_fun x ω (timeFreqShiftL2 y η f)
  have hsub : MeasureTheory.MeasurePreserving
      (fun t : RealCoord d => t - x) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x
  have hinner :
      (fun t => ((timeFreqShiftL2 y η f : SignalSpace d) : RealCoord d → ℂ) (t - x))
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase η (t - x) *
            (f : RealCoord d → ℂ) ((t - x) - y) := by
    exact hsub.quasiMeasurePreserving.ae_eq (timeFreqShiftL2_eq_fun y η f)
  have hleft₂ :
      ↑↑(timeFreqShiftL2 x ω (timeFreqShiftL2 y η f) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase ω t *
            (modulationPhase η (t - x) * (f : RealCoord d → ℂ) ((t - x) - y)) := by
    refine hleft₁.trans ?_
    filter_upwards [hinner] with t ht
    simp [ht]
  have hright₁ :
      ↑↑(Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) •
          timeFreqShiftL2 (x + y) (ω + η) f : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) *
            ((timeFreqShiftL2 (x + y) (ω + η) f : SignalSpace d) : RealCoord d → ℂ) t := by
    simpa using
      (MeasureTheory.Lp.coeFn_smul
        (Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)))
        (timeFreqShiftL2 (x + y) (ω + η) f))
  have hright₂ :
      ↑↑(Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) •
          timeFreqShiftL2 (x + y) (ω + η) f : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) *
            (modulationPhase (ω + η) t *
              (f : RealCoord d → ℂ) (t - (x + y))) := by
    refine hright₁.trans ?_
    filter_upwards [timeFreqShiftL2_eq_fun (x + y) (ω + η) f] with t ht
    simp [timeFreqShiftFun, modulateFun, translateFun, ht]
  have hphase :
      (fun t => modulationPhase ω t *
          (modulationPhase η (t - x) * (f : RealCoord d → ℂ) ((t - x) - y)))
        =ᵐ[MeasureTheory.volume]
          fun t => Complex.exp (-2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) *
            (modulationPhase (ω + η) t *
              (f : RealCoord d → ℂ) (t - (x + y))) := by
    filter_upwards with t
    rw [modulationPhase_sub x η t, modulationPhase_add ω η t]
    have hcoord : (t - x) - y = t - (x + y) := by
      ext i
      simp [sub_eq_add_neg, add_assoc, add_comm]
    rw [hcoord]
    ring
  exact hleft₂.trans (hphase.trans hright₂.symm)

theorem timeFreqShiftSchwartz_last_coordinate_decomposition {d : ℕ}
    (x ω : RealCoord d) (r : ℝ) (g : SchwartzMap (RealCoord d) ℂ) :
    timeFreqShiftSchwartz (x + lastCoordinateShift (d := d) r) ω g =
      timeFreqShiftSchwartz x ω
        (translateSchwartz (lastCoordinateShift (d := d) r) g) := by
  simpa using
    (timeFreqShiftSchwartz_translate_split
      (x := x) (y := lastCoordinateShift (d := d) r) (ω := ω) (g := g))

theorem timeFreqShiftSchwartz_last_coordinate_toLp {d : ℕ}
    (x ω : RealCoord d) (r : ℝ) (g : SchwartzMap (RealCoord d) ℂ) :
    (timeFreqShiftSchwartz (x + lastCoordinateShift (d := d) r) ω g).toLp 2 MeasureTheory.volume =
      timeFreqShiftL2 x ω
        (translateL2 (lastCoordinateShift (d := d) r) (g.toLp 2 MeasureTheory.volume)) := by
  rw [timeFreqShiftSchwartz_last_coordinate_decomposition]
  rw [timeFreqShiftSchwartz_toLp]
  rw [translateSchwartz_toLp]


theorem translateSchwartz_lastCoordinate_toLp {d : ℕ} (r : ℝ)
    (g : SchwartzMap (RealCoord d) ℂ) :
    (translateSchwartz (lastCoordinateShift (d := d) r) g).toLp 2 MeasureTheory.volume =
      translateL2 (lastCoordinateShift (d := d) r) (g.toLp 2 MeasureTheory.volume) := by
  simpa using
    (translateSchwartz_toLp (x := lastCoordinateShift (d := d) r) (g := g))

theorem timeFreqShiftSchwartz_last_coordinate_window_toLp {d : ℕ}
    (x ω : RealCoord d) (r : ℝ) (g : SchwartzMap (RealCoord d) ℂ) :
    (timeFreqShiftSchwartz x ω
      (translateSchwartz (lastCoordinateShift (d := d) r) g)).toLp 2 MeasureTheory.volume =
        timeFreqShiftL2 x ω
          (translateL2 (lastCoordinateShift (d := d) r) (g.toLp 2 MeasureTheory.volume)) := by
  simpa [translateSchwartz_lastCoordinate_toLp] using
    (timeFreqShiftSchwartz_toLp (x := x) (ω := ω)
      (g := translateSchwartz (lastCoordinateShift (d := d) r) g))

end Common
end SchwartzGaborFrames
