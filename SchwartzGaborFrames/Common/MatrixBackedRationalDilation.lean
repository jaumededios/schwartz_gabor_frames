/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.RationalDilation
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Common/MatrixBackedRationalDilation

Matrix-backed rational dilation interface for the raw-rational constructor layer.

This file records the L²/`C_Z` core needed for M2b.  Determinant-normalized composition and
Schwartz preservation can later be used to construct this data, but they are not required by the
abstract `C_Z` transport theorem.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex MeasureTheory ENNReal
open Filter

noncomputable section

/-- Matrix-backed rational dilation data at the L²/`C_Z` level. -/
structure MatrixBackedRationalDilation (d : ℕ) where
  A : RealCoord d ≃L[ℝ] RealCoord d
  dualTranspose : RealCoord d ≃L[ℝ] RealCoord d
  dualTranspose_pairing :
    ∀ (ω t : RealCoord d), dotProduct (dualTranspose ω) t = dotProduct ω (A t)
  base : RationalCoordinateDilation d
  timeMap_eq : ∀ x : RealCoord d, base.timeMap x = A.symm x
  freqMap_eq : ∀ ω : RealCoord d, base.freqMap ω = dualTranspose ω
  dilationCZEquiv : CZWindow d ≃ CZWindow d
  dilationCZEquiv_apply : ∀ g : CZWindow d, dilationCZEquiv g = base.dilationCZ g
  dilationCZEquiv_toSignal :
    ∀ g : CZWindow d, (dilationCZEquiv g).toSignal = base.dilationL2 g.toSignal

namespace MatrixBackedRationalDilation

variable {d : ℕ} (M : MatrixBackedRationalDilation d)

/-- The determinant of an invertible continuous linear coordinate map is nonzero. -/
theorem continuousLinearEquiv_det_ne_zero (A : RealCoord d ≃L[ℝ] RealCoord d) :
    LinearMap.det A.toLinearMap ≠ 0 := by
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

/-- Specialization of mathlib's Lebesgue scaling theorem to coordinate maps `RealCoord d`. -/
theorem continuousLinearEquiv_map_volume_eq_smul_volume
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    MeasureTheory.Measure.map A MeasureTheory.volume =
      ENNReal.ofReal (abs (LinearMap.det A.toLinearMap)⁻¹) • MeasureTheory.volume :=
  Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := A.toLinearMap)
    (continuousLinearEquiv_det_ne_zero A)

/-- The same Lebesgue scaling theorem, with the determinant written as
`|det A|⁻¹` rather than `|det A⁻¹|`. -/
theorem continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    MeasureTheory.Measure.map A MeasureTheory.volume =
      ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) • MeasureTheory.volume := by
  calc
    MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal (abs (LinearMap.det A.toLinearMap)⁻¹) •
          MeasureTheory.volume :=
      continuousLinearEquiv_map_volume_eq_smul_volume A
    _ = ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) •
          MeasureTheory.volume := by
      rw [abs_inv]

/-- The determinant-normalizing scalar for the L² dilation `f ↦ |det A|^{1/2} f(A ·)`,
as a complex unit. -/
def schwartzDilationScaleUnit (A : RealCoord d ≃L[ℝ] RealCoord d) : ℂˣ :=
  let c : ℂ := (Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ)
  have hc : c ≠ 0 := by
    intro hzero
    have hreal : Real.sqrt (abs (LinearMap.det A.toLinearMap)) = 0 := by
      change ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ) = 0 at hzero
      exact_mod_cast hzero
    exact Real.sqrt_ne_zero'.mpr (abs_pos.mpr (continuousLinearEquiv_det_ne_zero A)) hreal
  Units.mk0 c hc

theorem schwartzDilationScaleUnit_coe (A : RealCoord d ≃L[ℝ] RealCoord d) :
    (schwartzDilationScaleUnit A : ℂ) =
      (Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) := by
  rfl

/-- The determinant normalizing scalar cancels the half-power coming from the scaled image
measure in the `L²` seminorm. -/
theorem determinantNormalization_enorm_mul_jacobian_rpow
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    ‖(((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ))‖ₑ *
        (ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹)) ^ ((2 : ℝ)⁻¹) =
      1 := by
  let Δ : ℝ := abs (LinearMap.det A.toLinearMap)
  have hdet : LinearMap.det A.toLinearMap ≠ 0 :=
    continuousLinearEquiv_det_ne_zero A
  have hΔpos : 0 < Δ := by
    dsimp [Δ]
    exact abs_pos.mpr hdet
  change
    ‖(((Real.sqrt Δ : ℝ) : ℂ))‖ₑ * (ENNReal.ofReal (Δ⁻¹)) ^ ((2 : ℝ)⁻¹) =
      1
  have hsqrt :
      ‖(((Real.sqrt Δ : ℝ) : ℂ))‖ₑ = ENNReal.ofReal Δ ^ ((2 : ℝ)⁻¹) := by
    calc
      ‖(((Real.sqrt Δ : ℝ) : ℂ))‖ₑ =
          ENNReal.ofReal ‖(((Real.sqrt Δ : ℝ) : ℂ))‖ := by
        exact (ofReal_norm_eq_enorm (((Real.sqrt Δ : ℝ) : ℂ))).symm
      _ = ENNReal.ofReal (Real.sqrt Δ) := by
        have hnorm : ‖(((Real.sqrt Δ : ℝ) : ℂ))‖ = |Real.sqrt Δ| := by
          exact RCLike.norm_ofReal (Real.sqrt Δ)
        rw [hnorm]
        rw [abs_of_nonneg (Real.sqrt_nonneg Δ)]
      _ = ENNReal.ofReal Δ ^ ((2 : ℝ)⁻¹) := by
        rw [Real.sqrt_eq_rpow]
        rw [← ENNReal.ofReal_rpow_of_nonneg hΔpos.le (by norm_num)]
        norm_num
  rw [hsqrt]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hmul : ENNReal.ofReal Δ * ENNReal.ofReal (Δ⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hΔpos.le]
    rw [mul_inv_cancel₀ hΔpos.ne']
    simp
  rw [hmul]
  simp

/-- The determinant-normalized precomposition `f ↦ |det A|^{1/2} f(A ·)` preserves the
`L²` seminorm. -/
theorem eLpNorm_determinantNormalized_comp_continuousLinearEquiv
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : RealCoord d → ℂ)
    (hf : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.Measure.map A MeasureTheory.volume)) :
    MeasureTheory.eLpNorm
        (fun t =>
          ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ) • f (A t))
        (2 : ℝ≥0∞) MeasureTheory.volume =
      MeasureTheory.eLpNorm f (2 : ℝ≥0∞) MeasureTheory.volume := by
  let Δ : ℝ := abs (LinearMap.det A.toLinearMap)
  have hdet : LinearMap.det A.toLinearMap ≠ 0 :=
    continuousLinearEquiv_det_ne_zero A
  have hΔpos : 0 < Δ := by
    dsimp [Δ]
    exact abs_pos.mpr hdet
  have hmap :
      MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal (Δ⁻¹) • MeasureTheory.volume := by
    dsimp [Δ]
    exact continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
  have hcomp :
      MeasureTheory.eLpNorm (fun t => f (A t)) (2 : ℝ≥0∞) MeasureTheory.volume =
        MeasureTheory.eLpNorm f (2 : ℝ≥0∞)
          (MeasureTheory.Measure.map A MeasureTheory.volume) := by
    simpa [Function.comp_def] using
      (MeasureTheory.eLpNorm_map_measure (μ := MeasureTheory.volume) (f := A) (g := f)
        (p := (2 : ℝ≥0∞)) hf A.continuous.aemeasurable).symm
  have hscale :
      ‖(((Real.sqrt Δ : ℝ) : ℂ))‖ₑ * (ENNReal.ofReal (Δ⁻¹)) ^ ((2 : ℝ)⁻¹) =
        1 := by
    dsimp [Δ]
    exact determinantNormalization_enorm_mul_jacobian_rpow A
  change
    MeasureTheory.eLpNorm
        (((((Real.sqrt Δ : ℝ) : ℂ)) : ℂ) • fun t => f (A t))
        (2 : ℝ≥0∞) MeasureTheory.volume =
      MeasureTheory.eLpNorm f (2 : ℝ≥0∞) MeasureTheory.volume
  rw [MeasureTheory.eLpNorm_const_smul]
  rw [hcomp, hmap]
  rw [MeasureTheory.eLpNorm_smul_measure_of_ne_zero]
  · simp [smul_eq_mul, ← mul_assoc, hscale]
  · simp [ENNReal.ofReal_eq_zero, hΔpos.not_ge]

/-- Schwartz functions are measurable enough to use the determinant-normalized precomposition
`L²` seminorm identity without carrying an explicit measurability hypothesis. -/
theorem eLpNorm_schwartz_determinantNormalized_comp_continuousLinearEquiv
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SchwartzMap (RealCoord d) ℂ) :
    MeasureTheory.eLpNorm
        (fun t =>
          ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ) • f (A t))
        (2 : ℝ≥0∞) MeasureTheory.volume =
      MeasureTheory.eLpNorm (fun t => f t) (2 : ℝ≥0∞) MeasureTheory.volume := by
  exact eLpNorm_determinantNormalized_comp_continuousLinearEquiv A (fun t => f t)
    f.continuous.aestronglyMeasurable

/-- The determinant-normalized precomposition of an `L²` representative is again in `L²`. -/
theorem determinantNormalized_comp_memLp
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SignalSpace d) :
    MeasureTheory.MemLp
      (fun t =>
        ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ) •
          (f : RealCoord d → ℂ) (A t))
      (2 : ℝ≥0∞) MeasureTheory.volume := by
  let Δ : ℝ := abs (LinearMap.det A.toLinearMap)
  let c : ℂ := ((Real.sqrt Δ : ℝ) : ℂ)
  have hmap :
      MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal (Δ⁻¹) • MeasureTheory.volume := by
    dsimp [Δ]
    exact continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
  have hfmap :
      MeasureTheory.AEStronglyMeasurable (fun t : RealCoord d => (f : RealCoord d → ℂ) t)
        (MeasureTheory.Measure.map A MeasureTheory.volume) := by
    rw [hmap]
    exact (MeasureTheory.Lp.aestronglyMeasurable f).smul_measure _
  refine ⟨?_, ?_⟩
  · change
      MeasureTheory.AEStronglyMeasurable
        (c • fun t : RealCoord d => (f : RealCoord d → ℂ) (A t)) MeasureTheory.volume
    exact (hfmap.comp_measurable A.continuous.measurable).const_smul c
  · rw [eLpNorm_determinantNormalized_comp_continuousLinearEquiv A
      (fun t : RealCoord d => (f : RealCoord d → ℂ) t) hfmap]
    exact MeasureTheory.Lp.eLpNorm_lt_top f

/-- The determinant-normalized precomposition operator on `SignalSpace`, defined at the
representative level. -/
def determinantNormalizedCompL2 (A : RealCoord d ≃L[ℝ] RealCoord d) :
    SignalSpace d → SignalSpace d :=
  fun f => (determinantNormalized_comp_memLp A f).toLp
    (fun t =>
      ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ) •
        (f : RealCoord d → ℂ) (A t))

theorem coeFn_determinantNormalizedCompL2
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SignalSpace d) :
    ↑↑(determinantNormalizedCompL2 A f : SignalSpace d) =ᵐ[MeasureTheory.volume]
      fun t =>
        ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ) •
          (f : RealCoord d → ℂ) (A t) :=
  MeasureTheory.MemLp.coeFn_toLp (determinantNormalized_comp_memLp A f)

theorem norm_determinantNormalizedCompL2
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SignalSpace d) :
    ‖determinantNormalizedCompL2 A f‖ = ‖f‖ := by
  rw [determinantNormalizedCompL2]
  rw [MeasureTheory.Lp.norm_toLp]
  rw [eLpNorm_determinantNormalized_comp_continuousLinearEquiv]
  · rw [← MeasureTheory.Lp.norm_def]
  · let Δ : ℝ := abs (LinearMap.det A.toLinearMap)
    have hmap :
        MeasureTheory.Measure.map A MeasureTheory.volume =
          ENNReal.ofReal (Δ⁻¹) • MeasureTheory.volume := by
      dsimp [Δ]
      exact continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
    rw [hmap]
    exact (MeasureTheory.Lp.aestronglyMeasurable f).smul_measure _

/-- Additivity of determinant-normalized precomposition on `SignalSpace`. -/
theorem determinantNormalizedCompL2_add
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f g : SignalSpace d) :
    determinantNormalizedCompL2 A (f + g) =
      determinantNormalizedCompL2 A f + determinantNormalizedCompL2 A g := by
  let Δ : ℝ := abs (LinearMap.det A.toLinearMap)
  let c : ℂ := ((Real.sqrt Δ : ℝ) : ℂ)
  apply MeasureTheory.Lp.ext
  have hmap :
      MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal (Δ⁻¹) • MeasureTheory.volume := by
    dsimp [Δ]
    exact continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
  have hfg_map :
      ((f + g : SignalSpace d) : RealCoord d → ℂ)
        =ᵐ[MeasureTheory.Measure.map A MeasureTheory.volume]
          fun t => (f : RealCoord d → ℂ) t + (g : RealCoord d → ℂ) t := by
    rw [hmap]
    exact MeasureTheory.Measure.ae_smul_measure (MeasureTheory.Lp.coeFn_add f g) _
  have hfg_comp :
      (fun t : RealCoord d => ((f + g : SignalSpace d) : RealCoord d → ℂ) (A t))
        =ᵐ[MeasureTheory.volume]
          fun t => (f : RealCoord d → ℂ) (A t) + (g : RealCoord d → ℂ) (A t) := by
    simpa [Function.comp_def] using
      MeasureTheory.ae_eq_comp A.continuous.aemeasurable hfg_map
  have hleft := coeFn_determinantNormalizedCompL2 A (f + g)
  have hleft' :
      ↑↑(determinantNormalizedCompL2 A (f + g) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => c * ((f + g : SignalSpace d) : RealCoord d → ℂ) (A t) := by
    simpa [Δ, c, Pi.smul_apply] using hleft
  have hscaled :
      (fun t : RealCoord d =>
        c * ((f + g : SignalSpace d) : RealCoord d → ℂ) (A t)) =ᵐ[MeasureTheory.volume]
        fun t => c * (f : RealCoord d → ℂ) (A t) +
          c * (g : RealCoord d → ℂ) (A t) := by
    filter_upwards [hfg_comp] with t ht
    rw [ht]
    rw [mul_add]
  have hright :
      ↑↑(determinantNormalizedCompL2 A f + determinantNormalizedCompL2 A g : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => c * (f : RealCoord d → ℂ) (A t) +
            c * (g : RealCoord d → ℂ) (A t) := by
    refine (MeasureTheory.Lp.coeFn_add
      (determinantNormalizedCompL2 A f)
      (determinantNormalizedCompL2 A g)).trans ?_
    filter_upwards
      [coeFn_determinantNormalizedCompL2 A f, coeFn_determinantNormalizedCompL2 A g]
      with t hf hg
    simp [Δ, c, hf, hg]
  exact hleft'.trans (hscaled.trans hright.symm)

/-- Scalar compatibility of determinant-normalized precomposition on `SignalSpace`. -/
theorem determinantNormalizedCompL2_smul
    (A : RealCoord d ≃L[ℝ] RealCoord d) (a : ℂ) (f : SignalSpace d) :
    determinantNormalizedCompL2 A (a • f) = a • determinantNormalizedCompL2 A f := by
  let Δ : ℝ := abs (LinearMap.det A.toLinearMap)
  let c : ℂ := ((Real.sqrt Δ : ℝ) : ℂ)
  apply MeasureTheory.Lp.ext
  have hmap :
      MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal (Δ⁻¹) • MeasureTheory.volume := by
    dsimp [Δ]
    exact continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
  have hsmul_map :
      ((a • f : SignalSpace d) : RealCoord d → ℂ)
        =ᵐ[MeasureTheory.Measure.map A MeasureTheory.volume]
          fun t => a * (f : RealCoord d → ℂ) t := by
    rw [hmap]
    exact MeasureTheory.Measure.ae_smul_measure (MeasureTheory.Lp.coeFn_smul a f) _
  have hsmul_comp :
      (fun t : RealCoord d => ((a • f : SignalSpace d) : RealCoord d → ℂ) (A t))
        =ᵐ[MeasureTheory.volume]
          fun t => a * (f : RealCoord d → ℂ) (A t) := by
    simpa [Function.comp_def] using
      MeasureTheory.ae_eq_comp A.continuous.aemeasurable hsmul_map
  have hleft := coeFn_determinantNormalizedCompL2 A (a • f)
  have hleft' :
      ↑↑(determinantNormalizedCompL2 A (a • f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => c * ((a • f : SignalSpace d) : RealCoord d → ℂ) (A t) := by
    simpa [Δ, c, Pi.smul_apply] using hleft
  have hscaled :
      (fun t : RealCoord d =>
        c * ((a • f : SignalSpace d) : RealCoord d → ℂ) (A t)) =ᵐ[MeasureTheory.volume]
        fun t => a * (c * (f : RealCoord d → ℂ) (A t)) := by
    filter_upwards [hsmul_comp] with t ht
    rw [ht]
    ring
  have hright :
      ↑↑(a • determinantNormalizedCompL2 A f : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => a * (c * (f : RealCoord d → ℂ) (A t)) := by
    refine (MeasureTheory.Lp.coeFn_smul a (determinantNormalizedCompL2 A f)).trans ?_
    filter_upwards [coeFn_determinantNormalizedCompL2 A f] with t hf
    simp [Δ, c, hf]
  exact hleft'.trans (hscaled.trans hright.symm)

/-- The determinant-normalization scalars for a map and its inverse multiply to one. -/
theorem determinantNormalization_symm_mul
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    (((Real.sqrt (abs (LinearMap.det A.symm.toLinearMap)) : ℝ) : ℂ) *
      ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ)) = 1 := by
  have hdet : LinearMap.det A.toLinearMap ≠ 0 :=
    continuousLinearEquiv_det_ne_zero A
  have hmul_real :
      Real.sqrt (abs (LinearMap.det A.symm.toLinearMap)) *
          Real.sqrt (abs (LinearMap.det A.toLinearMap)) = 1 := by
    have hdet_symm_eq :
        LinearMap.det A.symm.toLinearMap = (LinearMap.det A.toLinearMap)⁻¹ := by
      exact LinearEquiv.det_coe_symm A.toLinearEquiv
    rw [hdet_symm_eq]
    rw [abs_inv]
    rw [← Real.sqrt_mul]
    · rw [inv_mul_cancel₀ (abs_pos.mpr hdet).ne']
      simp
    · exact inv_nonneg.mpr (abs_nonneg _)
  rw [← Complex.ofReal_mul]
  exact_mod_cast hmul_real

/-- Applying the determinant-normalized precomposition for `A` and then for `A.symm` gives the
identity on `SignalSpace`. -/
theorem determinantNormalizedCompL2_symm_comp
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SignalSpace d) :
    determinantNormalizedCompL2 A.symm (determinantNormalizedCompL2 A f) = f := by
  let cA : ℂ := ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ)
  let cAi : ℂ := ((Real.sqrt (abs (LinearMap.det A.symm.toLinearMap)) : ℝ) : ℂ)
  apply MeasureTheory.Lp.ext
  have hmap_symm :
      MeasureTheory.Measure.map A.symm MeasureTheory.volume =
        ENNReal.ofReal ((abs (LinearMap.det A.symm.toLinearMap))⁻¹) •
          MeasureTheory.volume :=
    continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A.symm
  have hinner_map :
      ↑↑(determinantNormalizedCompL2 A f : SignalSpace d)
        =ᵐ[MeasureTheory.Measure.map A.symm MeasureTheory.volume]
          fun t => cA * (f : RealCoord d → ℂ) (A t) := by
    rw [hmap_symm]
    exact MeasureTheory.Measure.ae_smul_measure
      (by
        simpa [cA, Pi.smul_apply] using coeFn_determinantNormalizedCompL2 A f) _
  have hinner_comp :
      (fun t : RealCoord d => (determinantNormalizedCompL2 A f : SignalSpace d) (A.symm t))
        =ᵐ[MeasureTheory.volume]
          fun t => cA * (f : RealCoord d → ℂ) (A (A.symm t)) := by
    simpa [Function.comp_def] using
      MeasureTheory.ae_eq_comp A.symm.continuous.aemeasurable hinner_map
  have hleft := coeFn_determinantNormalizedCompL2 A.symm (determinantNormalizedCompL2 A f)
  have hleft' :
      ↑↑(determinantNormalizedCompL2 A.symm (determinantNormalizedCompL2 A f) :
        SignalSpace d) =ᵐ[MeasureTheory.volume]
          fun t => cAi * (determinantNormalizedCompL2 A f : SignalSpace d) (A.symm t) := by
    simpa [cAi, Pi.smul_apply] using hleft
  have hpoint :
      (fun t : RealCoord d =>
        cAi * (determinantNormalizedCompL2 A f : SignalSpace d) (A.symm t))
        =ᵐ[MeasureTheory.volume]
          fun t => (f : RealCoord d → ℂ) t := by
    filter_upwards [hinner_comp] with t ht
    rw [ht]
    rw [← mul_assoc, determinantNormalization_symm_mul A]
    simp
  exact hleft'.trans hpoint

/-- The concrete determinant-normalized precomposition operator as a linear isometry on
`SignalSpace`. -/
def determinantNormalizedCompL2LinearIsometry (A : RealCoord d ≃L[ℝ] RealCoord d) :
    SignalSpace d →ₗᵢ[ℂ] SignalSpace d where
  toFun := determinantNormalizedCompL2 A
  map_add' := determinantNormalizedCompL2_add A
  map_smul' := determinantNormalizedCompL2_smul A
  norm_map' := norm_determinantNormalizedCompL2 A

/-- The concrete determinant-normalized precomposition operator as a linear isometry equivalence
on `SignalSpace`. -/
def determinantNormalizedCompL2LinearIsometryEquiv (A : RealCoord d ≃L[ℝ] RealCoord d) :
    SignalSpace d ≃ₗᵢ[ℂ] SignalSpace d where
  toFun := determinantNormalizedCompL2 A
  invFun := determinantNormalizedCompL2 A.symm
  left_inv := determinantNormalizedCompL2_symm_comp A
  right_inv := by
    intro f
    simpa using determinantNormalizedCompL2_symm_comp A.symm f
  map_add' := determinantNormalizedCompL2_add A
  map_smul' := determinantNormalizedCompL2_smul A
  norm_map' := norm_determinantNormalizedCompL2 A

/-- Standard coordinate vector in `RealCoord d`. -/
def standardCoordinateBasisVector {d : ℕ} (i : Fin d) : RealCoord d :=
  Pi.single i (1 : ℝ)

/-- Standard-coordinate matrix of a continuous linear equivalence on `RealCoord d`. -/
def standardCoordinateMatrix {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) A.toLinearMap

theorem standardCoordinateMatrix_mul_symm {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    standardCoordinateMatrix A * standardCoordinateMatrix A.symm = 1 := by
  rw [standardCoordinateMatrix, standardCoordinateMatrix, ← LinearMap.toMatrix_mul]
  rw [show A.toLinearMap * A.symm.toLinearMap =
    (1 : RealCoord d →ₗ[ℝ] RealCoord d) by
      ext x i
      simp]
  exact LinearMap.toMatrix_one (v₁ := Pi.basisFun ℝ (Fin d))

theorem standardCoordinateMatrix_symm_mul {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    standardCoordinateMatrix A.symm * standardCoordinateMatrix A = 1 := by
  rw [standardCoordinateMatrix, standardCoordinateMatrix, ← LinearMap.toMatrix_mul]
  rw [show A.symm.toLinearMap * A.toLinearMap =
    (1 : RealCoord d →ₗ[ℝ] RealCoord d) by
      ext x i
      simp]
  exact LinearMap.toMatrix_one (v₁ := Pi.basisFun ℝ (Fin d))

theorem standardCoordinateMatrix_transpose_mul_symm_transpose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    (standardCoordinateMatrix A).transpose *
      (standardCoordinateMatrix A.symm).transpose = 1 := by
  have h := congrArg Matrix.transpose (standardCoordinateMatrix_symm_mul A)
  simpa [Matrix.transpose_mul] using h

theorem standardCoordinateMatrix_symm_transpose_mul_transpose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    (standardCoordinateMatrix A.symm).transpose *
      (standardCoordinateMatrix A).transpose = 1 := by
  have h := congrArg Matrix.transpose (standardCoordinateMatrix_mul_symm A)
  simpa [Matrix.transpose_mul] using h

/-- The transpose of a coordinate dilation as a linear equivalence on standard coordinates. -/
def standardTransposeLinearEquiv {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : RealCoord d ≃ₗ[ℝ] RealCoord d :=
  Matrix.toLinOfInv (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
    (M := (standardCoordinateMatrix A).transpose)
    (M' := (standardCoordinateMatrix A.symm).transpose)
    (standardCoordinateMatrix_transpose_mul_symm_transpose A)
    (standardCoordinateMatrix_symm_transpose_mul_transpose A)

/-- The transpose of a coordinate dilation as a continuous linear equivalence. -/
def standardTransposeContinuousLinearEquiv {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : RealCoord d ≃L[ℝ] RealCoord d :=
  ContinuousLinearEquiv.mk (standardTransposeLinearEquiv A)
    (LinearMap.continuous_of_finiteDimensional (standardTransposeLinearEquiv A).toLinearMap)
    (LinearMap.continuous_of_finiteDimensional
      (standardTransposeLinearEquiv A).symm.toLinearMap)

theorem standardTransposeLinearEquiv_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (ω : RealCoord d) (i : Fin d) :
    standardTransposeLinearEquiv A ω i =
      ∑ j, A (standardCoordinateBasisVector i) j * ω j := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin d))
    (Pi.basisFun ℝ (Fin d))
    ((Matrix.toLin (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
      (standardCoordinateMatrix A).transpose)) ω) i
  simpa [standardTransposeLinearEquiv, standardCoordinateMatrix, standardCoordinateBasisVector,
    Pi.basisFun_repr, LinearMap.toMatrix_toLin] using h.symm

theorem standardTransposeContinuousLinearEquiv_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (ω : RealCoord d) (i : Fin d) :
    standardTransposeContinuousLinearEquiv A ω i =
      ∑ j, A (standardCoordinateBasisVector i) j * ω j :=
  standardTransposeLinearEquiv_apply A ω i

theorem continuousLinearEquiv_apply_eq_sum_basisVector {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (t : RealCoord d) (j : Fin d) :
    A t j = ∑ i, t i * A (standardCoordinateBasisVector i) j := by
  have ht : t = ∑ i, t i • standardCoordinateBasisVector i := by
    have h := (Module.Basis.sum_repr (Pi.basisFun ℝ (Fin d)) t).symm
    simpa [Pi.basisFun_repr, standardCoordinateBasisVector] using h
  calc
    A t j = A (∑ i, t i • standardCoordinateBasisVector i) j :=
      congrArg (fun u : RealCoord d => A u j) ht
    _ = (∑ i, t i • A (standardCoordinateBasisVector i)) j := by simp [map_sum]
    _ = ∑ i, t i * A (standardCoordinateBasisVector i) j := by
      simp [Finset.sum_apply]

/-- The standard-coordinate transpose is the contragredient map for the project dot product. -/
theorem standardTransposeContinuousLinearEquiv_pairing {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    ∀ (ω t : RealCoord d), dotProduct (standardTransposeContinuousLinearEquiv A ω) t =
      dotProduct ω (A t) := by
  intro ω t
  change (∑ x, standardTransposeContinuousLinearEquiv A ω x * t x) =
    ∑ x, ω x * A t x
  calc
    (∑ x, standardTransposeContinuousLinearEquiv A ω x * t x) =
        ∑ x, (∑ j, A (standardCoordinateBasisVector x) j * ω j) * t x := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [standardTransposeContinuousLinearEquiv_apply]
    _ = ∑ x, ∑ j, (A (standardCoordinateBasisVector x) j * ω j) * t x := by
      simp [Finset.sum_mul]
    _ = ∑ j, ∑ x, (A (standardCoordinateBasisVector x) j * ω j) * t x := by
      rw [Finset.sum_comm]
    _ = ∑ j, ω j * ∑ x, t x * A (standardCoordinateBasisVector x) j := by
      congr 1
      ext j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      ring
    _ = ∑ x, ω x * A t x := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [← continuousLinearEquiv_apply_eq_sum_basisVector A t j]

/-- Applying the transpose of `A⁻¹` to frequency is contragredient to applying `A` to time. -/
theorem standardTransposeContinuousLinearEquiv_symm_pairing {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    ∀ (ω t : RealCoord d),
      dotProduct (standardTransposeContinuousLinearEquiv A.symm ω) (A t) =
        dotProduct ω t := by
  intro ω t
  rw [standardTransposeContinuousLinearEquiv_pairing A.symm]
  simp

/-- The matrix of a coordinate equivalence, and the matrix of its inverse, have rational
coordinates in the standard basis.  This is the Lean-facing form of `A ∈ GL_d(ℚ)` used by the
finite-coset Zak formula. -/
def HasRationalCoordinateMatrix (A : RealCoord d ≃L[ℝ] RealCoord d) : Prop :=
  (∀ i j : Fin d, ∃ q : ℚ, A (Pi.single j (1 : ℝ)) i = (q : ℝ)) ∧
    ∀ i j : Fin d, ∃ q : ℚ, A.symm (Pi.single j (1 : ℝ)) i = (q : ℝ)

theorem HasRationalCoordinateMatrix.symm {A : RealCoord d ≃L[ℝ] RealCoord d}
    (hA : HasRationalCoordinateMatrix A) :
    HasRationalCoordinateMatrix A.symm := by
  refine ⟨hA.2, ?_⟩
  intro i j
  simpa using hA.1 i j

/-- If a natural number is divisible by the denominator of a rational number, multiplying that
rational by the natural number gives an integer. -/
private theorem rat_mul_nat_of_den_dvd (q : ℚ) {Q : ℕ} (hQ : q.den ∣ Q) :
    ∃ k : ℤ, (Q : ℝ) * (q : ℝ) = (k : ℝ) := by
  rcases hQ with ⟨c, hc⟩
  refine ⟨(c : ℤ) * q.num, ?_⟩
  have hrat : (Q : ℚ) * q = (((c : ℤ) * q.num : ℤ) : ℚ) := by
    have hQrat : (Q : ℚ) = (q.den : ℚ) * (c : ℚ) := by
      rw [hc]
      norm_num
    calc
      (Q : ℚ) * q = ((q.den : ℚ) * (c : ℚ)) * q := by rw [hQrat]
      _ = (c : ℚ) * (q * (q.den : ℚ)) := by ring
      _ = (c : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((c : ℤ) * q.num : ℤ) : ℚ) := by norm_num
  exact_mod_cast hrat

/-- Expand a linear coordinate map on an integer vector in the standard coordinate basis. -/
theorem continuousLinearEquiv_apply_intVec_eq_sum_single
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) (i : Fin d) :
    A (intVec n) i = ∑ j, (n j : ℝ) * A ((Pi.single j (1 : ℝ) : RealCoord d)) i := by
  have hn : intVec n = ∑ j, (n j : ℝ) • (Pi.single j (1 : ℝ) : RealCoord d) := by
    ext k
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp [intVec]
    · intro b _ hb
      rw [Pi.smul_apply]
      rw [Pi.single_eq_of_ne (Ne.symm hb)]
      simp
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  calc
    A (intVec n) i =
        A (∑ j, (n j : ℝ) • (Pi.single j (1 : ℝ) : RealCoord d)) i := by
          rw [hn]
    _ = (∑ j, (n j : ℝ) • A ((Pi.single j (1 : ℝ) : RealCoord d))) i := by
          simp [map_sum]
    _ = ∑ j, (n j : ℝ) * A ((Pi.single j (1 : ℝ) : RealCoord d)) i := by
          simp [Finset.sum_apply]

/-- A rational coordinate matrix maps all integer vectors into a common denominator multiple of
the integer lattice. -/
theorem exists_common_denominator_apply_intVec
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ n : Fin d → ℤ,
        ∃ k : Fin d → ℤ, (Q : ℝ) • A (intVec n) = intVec k := by
  classical
  let q : Fin d × Fin d → ℚ := fun p => Classical.choose (hA.1 p.1 p.2)
  let Q : ℕ := ∏ p : Fin d × Fin d, (q p).den
  have hQpos : 0 < Q := by
    dsimp [Q]
    exact Finset.prod_pos (by intro p _; exact Rat.den_pos (q p))
  refine ⟨Q, hQpos, ?_⟩
  intro n
  have hcoeff : ∀ i j : Fin d, ∃ z : ℤ,
      (Q : ℝ) * A ((Pi.single j (1 : ℝ) : RealCoord d)) i = (z : ℝ) := by
    intro i j
    have hqspec : A ((Pi.single j (1 : ℝ) : RealCoord d)) i = (q (i, j) : ℝ) :=
      Classical.choose_spec (hA.1 i j)
    have hden_dvd : (q (i, j)).den ∣ Q := by
      dsimp [Q]
      exact Finset.dvd_prod_of_mem (fun p : Fin d × Fin d => (q p).den)
        (Finset.mem_univ (i, j))
    rcases rat_mul_nat_of_den_dvd (q (i, j)) hden_dvd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hqspec]
    exact hz
  let z : Fin d → Fin d → ℤ := fun i j => Classical.choose (hcoeff i j)
  refine ⟨fun i => ∑ j, n j * z i j, ?_⟩
  ext i
  have hcoeff_eq : ∀ j : Fin d,
      (Q : ℝ) * A ((Pi.single j (1 : ℝ) : RealCoord d)) i = (z i j : ℝ) := by
    intro j
    exact Classical.choose_spec (hcoeff i j)
  calc
    ((Q : ℝ) • A (intVec n)) i = (Q : ℝ) * A (intVec n) i := by simp
    _ = (Q : ℝ) * ∑ j,
          (n j : ℝ) * A ((Pi.single j (1 : ℝ) : RealCoord d)) i := by
          rw [continuousLinearEquiv_apply_intVec_eq_sum_single A n i]
    _ = ∑ j, (n j : ℝ) *
          ((Q : ℝ) * A ((Pi.single j (1 : ℝ) : RealCoord d)) i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ j, (n j : ℝ) * (z i j : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcoeff_eq j]
    _ = (∑ j, n j * z i j : ℤ) := by
          norm_num
    _ = intVec (fun i => ∑ j, n j * z i j) i := by
          rfl

/-- The inverse coordinate map has the same common-denominator property. -/
theorem exists_common_denominator_symm_apply_intVec
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ n : Fin d → ℤ,
        ∃ k : Fin d → ℤ, (Q : ℝ) • A.symm (intVec n) = intVec k :=
  exists_common_denominator_apply_intVec A.symm hA.symm

theorem intVec_neg {d : ℕ} (n : Fin d → ℤ) :
    intVec (-n) = -intVec n := by
  funext i
  simp [intVec]

theorem intVec_zsmul {d : ℕ} (k : ℤ) (n : Fin d → ℤ) :
    intVec (k • n) = (k : ℝ) • intVec n := by
  funext i
  simp only [intVec, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem intVec_natCast_mul {d : ℕ} (Q : ℕ) (n : Fin d → ℤ) :
    intVec (fun i => (Q : ℤ) * n i) = (Q : ℝ) • intVec n := by
  funext i
  simp only [intVec, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- Coordinatewise reduction modulo `Q` on integer vectors. -/
def integerVectorModHom (d Q : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod Q) where
  toFun n := fun i => (n i : ZMod Q)
  map_zero' := by
    funext i
    simp
  map_add' := by
    intro n m
    funext i
    simp

/-- Integer time shifts hit by the rational coordinate map `A`.

This is the first algebraic object needed for the finite-coset Zak formula: it is the
intersection `Aℤ^d ∩ ℤ^d`, expressed in integer coordinates on the target standard lattice. -/
def rationalTimeIntersection (A : RealCoord d ≃L[ℝ] RealCoord d) :
    AddSubgroup (Fin d → ℤ) where
  carrier := {n | ∃ m : Fin d → ℤ, A (intVec m) = intVec n}
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp [intVec_zero]
  add_mem' := by
    rintro n n' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    calc
      A (intVec (m + m')) = A (intVec m + intVec m') := by
        rw [intVec_add]
      _ = A (intVec m) + A (intVec m') := by
        simp
      _ = intVec n + intVec n' := by
        rw [hm, hm']
      _ = intVec (n + n') := by
        rw [intVec_add]
  neg_mem' := by
    rintro n ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    calc
      A (intVec (-m)) = A (-intVec m) := by
        rw [intVec_neg]
      _ = -A (intVec m) := by
        simp
      _ = -intVec n := by
        rw [hm]
      _ = intVec (-n) := by
        rw [intVec_neg]

theorem mem_rationalTimeIntersection_iff
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) :
    n ∈ rationalTimeIntersection A ↔
      ∃ m : Fin d → ℤ, A (intVec m) = intVec n :=
  Iff.rfl

theorem mem_rationalTimeIntersection_symm_iff
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) :
    n ∈ rationalTimeIntersection A.symm ↔
      ∃ m : Fin d → ℤ, A (intVec n) = intVec m := by
  rw [mem_rationalTimeIntersection_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      A (intVec n) = A (A.symm (intVec m)) := by rw [hm]
      _ = intVec m := by simp
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      A.symm (intVec m) = A.symm (A (intVec n)) := by rw [hm]
      _ = intVec n := by simp

/-- A common denominator for `A⁻¹` implies that the multiple `Qℤ^d` lies in
`Aℤ^d ∩ ℤ^d`. -/
theorem rationalTimeIntersection_contains_common_denominator
    (A : RealCoord d ≃L[ℝ] RealCoord d) (Q : ℕ) (_hQ : 0 < Q)
    (hden :
      ∀ n : Fin d → ℤ,
        ∃ k : Fin d → ℤ, (Q : ℝ) • A.symm (intVec n) = intVec k) :
    ∀ n : Fin d → ℤ,
      (fun i => (Q : ℤ) * n i) ∈ rationalTimeIntersection A := by
  intro n
  rcases hden n with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    A (intVec k) = A ((Q : ℝ) • A.symm (intVec n)) := by
      rw [hk]
    _ = (Q : ℝ) • A (A.symm (intVec n)) := by
      simp
    _ = (Q : ℝ) • intVec n := by
      simp
    _ = intVec (fun i => (Q : ℤ) * n i) := by
      rw [intVec_natCast_mul]

/-- Rationality of `A` and `A⁻¹` supplies a nonzero denominator whose multiples are contained in
the integer intersection subgroup. -/
theorem exists_common_denominator_rationalTimeIntersection
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ n : Fin d → ℤ,
        (fun i => (Q : ℤ) * n i) ∈ rationalTimeIntersection A := by
  rcases exists_common_denominator_symm_apply_intVec A hA with ⟨Q, hQpos, hQ⟩
  exact ⟨Q, hQpos, rationalTimeIntersection_contains_common_denominator A Q hQpos hQ⟩

theorem integerVectorModHom_ker_le_rationalTimeIntersection
    (A : RealCoord d ≃L[ℝ] RealCoord d) (Q : ℕ) (hQ : 0 < Q)
    (hden :
      ∀ n : Fin d → ℤ,
        ∃ k : Fin d → ℤ, (Q : ℝ) • A.symm (intVec n) = intVec k) :
    (integerVectorModHom d Q).ker ≤ rationalTimeIntersection A := by
  intro n hn
  have hzero : integerVectorModHom d Q n = 0 := hn
  have hdiv : ∀ i : Fin d, (Q : ℤ) ∣ n i := by
    intro i
    have hi : ((n i : ℤ) : ZMod Q) = 0 := congrFun hzero i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n i) Q).mp hi
  let m : Fin d → ℤ := fun i => Classical.choose (hdiv i)
  have hn_eq : n = fun i => (Q : ℤ) * m i := by
    funext i
    exact Classical.choose_spec (hdiv i)
  rw [hn_eq]
  exact rationalTimeIntersection_contains_common_denominator A Q hQ hden m

theorem rationalTimeIntersection_finiteIndex_of_common_denominator
    (A : RealCoord d ≃L[ℝ] RealCoord d) (Q : ℕ) (hQ : 0 < Q)
    (hden :
      ∀ n : Fin d → ℤ,
        ∃ k : Fin d → ℤ, (Q : ℝ) • A.symm (intVec n) = intVec k) :
    (rationalTimeIntersection A).FiniteIndex := by
  let φ := integerVectorModHom d Q
  have hker_le : φ.ker ≤ rationalTimeIntersection A := by
    exact integerVectorModHom_ker_le_rationalTimeIntersection A Q hQ hden
  haveI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  have hker_index_ne_zero : φ.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    haveI : Finite φ.range := inferInstance
    exact Nat.ne_of_gt (Nat.card_pos (α := φ.range))
  have hmul := AddSubgroup.relIndex_mul_index hker_le
  have hindex_ne_zero : (rationalTimeIntersection A).index ≠ 0 := by
    intro hzero
    have hker_zero : φ.ker.index = 0 := by
      rw [← hmul, hzero, mul_zero]
    exact hker_index_ne_zero hker_zero
  exact AddSubgroup.finiteIndex_iff.mpr hindex_ne_zero

theorem rationalTimeIntersection_finiteIndex
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) :
    (rationalTimeIntersection A).FiniteIndex := by
  rcases exists_common_denominator_symm_apply_intVec A hA with ⟨Q, hQpos, hQ⟩
  exact rationalTimeIntersection_finiteIndex_of_common_denominator A Q hQpos hQ

theorem finite_rationalTimeIntersection_quotient
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) :
    Finite ((Fin d → ℤ) ⧸ rationalTimeIntersection A) := by
  haveI : (rationalTimeIntersection A).FiniteIndex :=
    rationalTimeIntersection_finiteIndex A hA
  infer_instance

/-- The finite target quotient `ℤ^d / (Aℤ^d ∩ ℤ^d)` used by the rational Zak cosets. -/
abbrev RationalTimeQuotient (A : RealCoord d ≃L[ℝ] RealCoord d) :=
  (Fin d → ℤ) ⧸ rationalTimeIntersection A

@[reducible]
def rationalTimeQuotientFintype
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) :
    Fintype (RationalTimeQuotient A) := by
  haveI : Finite (RationalTimeQuotient A) :=
    finite_rationalTimeIntersection_quotient A hA
  exact Fintype.ofFinite (RationalTimeQuotient A)

/-- A chosen integer representative of a rational time quotient class. -/
def rationalTimeQuotientRep
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    RationalTimeQuotient A → Fin d → ℤ :=
  fun q => Quotient.out q

theorem rationalTimeQuotient_mk_rep
    (A : RealCoord d ≃L[ℝ] RealCoord d) (q : RationalTimeQuotient A) :
    QuotientAddGroup.mk (rationalTimeQuotientRep A q) = q := by
  simp [rationalTimeQuotientRep]

theorem rationalTimeQuotient_sub_rep_mem
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) :
    n - rationalTimeQuotientRep A (QuotientAddGroup.mk n : RationalTimeQuotient A) ∈
      rationalTimeIntersection A := by
  have hmk := (rationalTimeQuotient_mk_rep A
    (QuotientAddGroup.mk n : RationalTimeQuotient A)).symm
  rw [QuotientAddGroup.eq_iff_sub_mem] at hmk
  simpa [sub_eq_add_neg, add_comm] using hmk

theorem rationalTimeQuotient_symm_sub_rep_image_intVec
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) :
    ∃ m : Fin d → ℤ,
      A (intVec
        (n - rationalTimeQuotientRep A.symm
          (QuotientAddGroup.mk n : RationalTimeQuotient A.symm))) = intVec m := by
  exact (mem_rationalTimeIntersection_symm_iff A _).mp
    (rationalTimeQuotient_sub_rep_mem A.symm n)

/-- Finite Fourier characters on the rational time quotient. -/
abbrev RationalTimeCharacter (A : RealCoord d ≃L[ℝ] RealCoord d) :=
  AddChar (RationalTimeQuotient A) ℂ

/-- Character orthogonality on the finite rational time quotient. -/
theorem rationalTimeCharacter_sum_apply_eq_ite
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] [DecidableEq (RationalTimeQuotient A)]
    (a : RationalTimeQuotient A) :
    ∑ χ : RationalTimeCharacter A, χ a =
      if a = 0 then (Nat.card (RationalTimeQuotient A) : ℂ) else 0 := by
  classical
  letI : Fintype (RationalTimeQuotient A) := Fintype.ofFinite (RationalTimeQuotient A)
  simpa [RationalTimeCharacter, Nat.card_eq_fintype_card] using
    AddChar.sum_apply_eq_ite (α := RationalTimeQuotient A) a

theorem rationalTimeCharacter_sum_apply_eq_card
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] :
    ∑ χ : RationalTimeCharacter A, χ 0 = (Nat.card (RationalTimeQuotient A) : ℂ) := by
  classical
  simpa using rationalTimeCharacter_sum_apply_eq_ite (A := A) (0 : RationalTimeQuotient A)

theorem rationalTimeCharacter_sum_apply_eq_zero_of_ne
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] {a : RationalTimeQuotient A} (ha : a ≠ 0) :
    ∑ χ : RationalTimeCharacter A, χ a = 0 := by
  classical
  simpa [ha] using rationalTimeCharacter_sum_apply_eq_ite (A := A) a

theorem rationalTimeQuotient_mk_eq_zero_iff
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) :
    (QuotientAddGroup.mk n : RationalTimeQuotient A) = 0 ↔
      n ∈ rationalTimeIntersection A := by
  rw [show (0 : RationalTimeQuotient A) =
      QuotientAddGroup.mk (0 : Fin d → ℤ) by rfl]
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simp

/-- Character orthogonality written as the subgroup-membership filter on integer vectors. -/
theorem rationalTimeCharacter_sum_apply_mk_eq_ite_mem
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)]
    (n : Fin d → ℤ) [Decidable (n ∈ rationalTimeIntersection A)] :
    ∑ χ : RationalTimeCharacter A, χ (QuotientAddGroup.mk n : RationalTimeQuotient A) =
      if n ∈ rationalTimeIntersection A then
        (Nat.card (RationalTimeQuotient A) : ℂ)
      else 0 := by
  classical
  rw [rationalTimeCharacter_sum_apply_eq_ite]
  by_cases hn : n ∈ rationalTimeIntersection A
  · have hzero : (QuotientAddGroup.mk n : RationalTimeQuotient A) = 0 :=
      (rationalTimeQuotient_mk_eq_zero_iff A n).mpr hn
    simp [hn, hzero]
  · have hne : (QuotientAddGroup.mk n : RationalTimeQuotient A) ≠ 0 := by
      exact fun hzero => hn ((rationalTimeQuotient_mk_eq_zero_iff A n).mp hzero)
    simp [hn, hne]

/-- Finite-character filtering for a summable integer-indexed series.

This is the summation form of the finite Fourier projector onto
`rationalTimeIntersection A`. -/
theorem tsum_rationalTimeIntersection_filter_eq_character_average
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)]
    [DecidablePred (fun n : Fin d → ℤ => n ∈ rationalTimeIntersection A)]
    (u : (Fin d → ℤ) → ℂ)
    (hu : ∀ χ : RationalTimeCharacter A,
      Summable fun n : Fin d → ℤ =>
        χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n) :
    (∑' n : Fin d → ℤ, if n ∈ rationalTimeIntersection A then u n else 0) =
      (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ χ : RationalTimeCharacter A,
          ∑' n : Fin d → ℤ,
            χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n := by
  classical
  letI : Fintype (RationalTimeQuotient A) := Fintype.ofFinite (RationalTimeQuotient A)
  have hcard_ne : (Nat.card (RationalTimeQuotient A) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := RationalTimeQuotient A)))
  have hpoint : ∀ n : Fin d → ℤ,
      (if n ∈ rationalTimeIntersection A then u n else 0) =
        (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
          ∑ χ : RationalTimeCharacter A,
            χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n := by
    intro n
    have hchar := rationalTimeCharacter_sum_apply_mk_eq_ite_mem A n
    rw [← Finset.sum_mul]
    rw [hchar]
    by_cases hn : n ∈ rationalTimeIntersection A
    · simp [hn]
    · simp [hn]
  calc
    (∑' n : Fin d → ℤ, if n ∈ rationalTimeIntersection A then u n else 0) =
        ∑' n : Fin d → ℤ,
          (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
            ∑ χ : RationalTimeCharacter A,
              χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n := by
      exact tsum_congr hpoint
    _ = (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑' n : Fin d → ℤ,
          ∑ χ : RationalTimeCharacter A,
            χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n := by
      rw [tsum_mul_left]
    _ = (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ χ : RationalTimeCharacter A,
          ∑' n : Fin d → ℤ,
            χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n := by
      rw [Summable.tsum_finsetSum]
      intro χ _hχ
      exact hu χ

/-- A quotient-subgroup decomposition using `Quotient.out` as the representative.

The standard mathlib equivalence is intentionally abstract.  This version exposes the same
representatives used by `rationalTimeQuotientRep`, which makes later `tsum` decompositions match
the finite-coset Zak representative without extra rewriting. -/
private def quotientRepProdAddSubgroupEquiv {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) : G ≃ (G ⧸ H) × H where
  toFun a :=
    (QuotientAddGroup.mk a,
      ⟨a - Quotient.out (QuotientAddGroup.mk a : G ⧸ H), by
        have hq : (QuotientAddGroup.mk
            (Quotient.out (QuotientAddGroup.mk a : G ⧸ H)) : G ⧸ H) =
            QuotientAddGroup.mk a := by
          exact Quotient.out_eq' (QuotientAddGroup.mk a : G ⧸ H)
        have hmem : Quotient.out (QuotientAddGroup.mk a : G ⧸ H) - a ∈ H := by
          exact (QuotientAddGroup.eq_iff_sub_mem).mp hq
        simpa [sub_eq_add_neg, add_comm] using H.neg_mem hmem⟩)
  invFun p := Quotient.out p.1 + p.2
  left_inv := by
    intro a
    change Quotient.out (QuotientAddGroup.mk a : G ⧸ H) +
        (a - Quotient.out (QuotientAddGroup.mk a : G ⧸ H)) = a
    abel
  right_inv := by
    intro p
    rcases p with ⟨q, h⟩
    apply Prod.ext
    · have hout : (QuotientAddGroup.mk (Quotient.out q) : G ⧸ H) = q := by
        exact Quotient.out_eq' q
      calc
        (QuotientAddGroup.mk (Quotient.out q + (h : G)) : G ⧸ H) =
            QuotientAddGroup.mk (Quotient.out q) := by
          rw [QuotientAddGroup.eq_iff_sub_mem]
          simp [sub_eq_add_neg, add_comm, add_assoc, h.2]
        _ = q := hout
    · apply Subtype.ext
      change Quotient.out q + (h : G) -
          Quotient.out (QuotientAddGroup.mk (Quotient.out q + (h : G)) : G ⧸ H) = h
      have hq : (QuotientAddGroup.mk (Quotient.out q + (h : G)) : G ⧸ H) = q := by
        have hout : (QuotientAddGroup.mk (Quotient.out q) : G ⧸ H) = q :=
          Quotient.out_eq' q
        calc
          (QuotientAddGroup.mk (Quotient.out q + (h : G)) : G ⧸ H) =
              QuotientAddGroup.mk (Quotient.out q) := by
            rw [QuotientAddGroup.eq_iff_sub_mem]
            simp [sub_eq_add_neg, add_comm, add_assoc, h.2]
          _ = q := hout
      rw [hq]
      abel

/-- Decompose an integer-vector `tsum` into quotient representatives and the intersection
subgroup, using the same representatives as `rationalTimeQuotientRep`. -/
theorem tsum_rationalTimeQuotient_subgroup
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Fintype (RationalTimeQuotient A)]
    (u : (Fin d → ℤ) → ℂ) (hu : Summable u) :
    (∑' n : Fin d → ℤ, u n) =
      ∑ ρ : RationalTimeQuotient A,
        ∑' h : rationalTimeIntersection A,
          u (rationalTimeQuotientRep A ρ + h) := by
  classical
  let e := quotientRepProdAddSubgroupEquiv (rationalTimeIntersection A)
  have hcomp : Summable fun p : RationalTimeQuotient A × rationalTimeIntersection A =>
      u (e.symm p) := by
    exact (Equiv.summable_iff e.symm).mpr hu
  calc
    (∑' n : Fin d → ℤ, u n) =
        ∑' p : RationalTimeQuotient A × rationalTimeIntersection A, u (e.symm p) := by
      exact (e.symm.tsum_eq u).symm
    _ = ∑' ρ : RationalTimeQuotient A,
        ∑' h : rationalTimeIntersection A, u (e.symm (ρ, h)) := by
      exact Summable.tsum_prod hcomp
    _ = ∑ ρ : RationalTimeQuotient A,
        ∑' h : rationalTimeIntersection A, u (e.symm (ρ, h)) := by
      exact tsum_fintype _
    _ = ∑ ρ : RationalTimeQuotient A,
        ∑' h : rationalTimeIntersection A,
          u (rationalTimeQuotientRep A ρ + h) := by
      refine Finset.sum_congr rfl ?_
      intro ρ _hρ
      refine tsum_congr ?_
      intro h
      rfl

/-- The integer vector in `rationalTimeIntersection A` obtained by applying `A` to an integer
vector in `rationalTimeIntersection A.symm`. -/
def rationalTimeIntersectionSymmImageVector
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : rationalTimeIntersection A.symm) :
    Fin d → ℤ :=
  Classical.choose ((mem_rationalTimeIntersection_symm_iff A n).mp n.property)

theorem rationalTimeIntersectionSymmImageVector_spec
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : rationalTimeIntersection A.symm) :
    A (intVec n) = intVec (rationalTimeIntersectionSymmImageVector A n) :=
  Classical.choose_spec ((mem_rationalTimeIntersection_symm_iff A n).mp n.property)

/-- A chosen integer preimage under `A` for a vector in `rationalTimeIntersection A`. -/
def rationalTimeIntersectionPreimageVector
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m : rationalTimeIntersection A) :
    Fin d → ℤ :=
  Classical.choose m.property

theorem rationalTimeIntersectionPreimageVector_spec
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m : rationalTimeIntersection A) :
    A (intVec (rationalTimeIntersectionPreimageVector A m)) = intVec m :=
  Classical.choose_spec m.property

/-- Applying `A` gives a bijection from the integer vectors whose image is integral to the
integral image subgroup. -/
def rationalTimeIntersectionSymmEquiv
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    rationalTimeIntersection A.symm ≃ rationalTimeIntersection A where
  toFun n :=
    ⟨rationalTimeIntersectionSymmImageVector A n,
      ⟨n, rationalTimeIntersectionSymmImageVector_spec A n⟩⟩
  invFun m :=
    ⟨rationalTimeIntersectionPreimageVector A m,
      (mem_rationalTimeIntersection_symm_iff A _).mpr
        ⟨m, rationalTimeIntersectionPreimageVector_spec A m⟩⟩
  left_inv := by
    intro n
    apply Subtype.ext
    have himage := rationalTimeIntersectionSymmImageVector_spec A n
    have hpre := rationalTimeIntersectionPreimageVector_spec A
      ⟨rationalTimeIntersectionSymmImageVector A n,
        ⟨n, rationalTimeIntersectionSymmImageVector_spec A n⟩⟩
    have hvec :
        intVec (rationalTimeIntersectionPreimageVector A
          ⟨rationalTimeIntersectionSymmImageVector A n,
            ⟨n, rationalTimeIntersectionSymmImageVector_spec A n⟩⟩) = intVec n := by
      apply A.injective
      exact hpre.trans himage.symm
    exact intVec_injective hvec
  right_inv := by
    intro m
    apply Subtype.ext
    have hpre := rationalTimeIntersectionPreimageVector_spec A m
    have himage := rationalTimeIntersectionSymmImageVector_spec A
      ⟨rationalTimeIntersectionPreimageVector A m,
        (mem_rationalTimeIntersection_symm_iff A _).mpr
          ⟨m, rationalTimeIntersectionPreimageVector_spec A m⟩⟩
    have hvec :
        intVec (rationalTimeIntersectionSymmImageVector A
          ⟨rationalTimeIntersectionPreimageVector A m,
            (mem_rationalTimeIntersection_symm_iff A _).mpr
              ⟨m, rationalTimeIntersectionPreimageVector_spec A m⟩⟩) = intVec m := by
      exact himage.symm.trans hpre
    exact intVec_injective hvec

theorem rationalTimeIntersectionSymmEquiv_apply_spec
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : rationalTimeIntersection A.symm) :
    A (intVec n) = intVec (rationalTimeIntersectionSymmEquiv A n) :=
  rationalTimeIntersectionSymmImageVector_spec A n

theorem rationalTimeIntersectionSymmEquiv_symm_apply_spec
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m : rationalTimeIntersection A) :
    A (intVec ((rationalTimeIntersectionSymmEquiv A).symm m)) = intVec m :=
  rationalTimeIntersectionPreimageVector_spec A m

/-- First split an integer-vector sum into cosets for `A⁻¹`, then identify the subgroup part with
the image subgroup for `A`. -/
theorem tsum_rationalTimeQuotient_symm_image_subgroup
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Fintype (RationalTimeQuotient A.symm)]
    (u : (Fin d → ℤ) → ℂ) (hu : Summable u) :
    (∑' n : Fin d → ℤ, u n) =
      ∑ ρ : RationalTimeQuotient A.symm,
        ∑' s : rationalTimeIntersection A,
          u (rationalTimeQuotientRep A.symm ρ +
            (rationalTimeIntersectionSymmEquiv A).symm s) := by
  rw [tsum_rationalTimeQuotient_subgroup A.symm u hu]
  refine Finset.sum_congr rfl ?_
  intro ρ _hρ
  let E := rationalTimeIntersectionSymmEquiv A
  let f : rationalTimeIntersection A.symm → ℂ := fun h =>
    u (rationalTimeQuotientRep A.symm ρ + h)
  exact (E.symm.tsum_eq f).symm

/-- Under `A`, a source coset representative plus a subgroup preimage becomes the image of the
representative plus the target intersection vector. -/
theorem rationalTimeIntersectionSymmEquiv_map_rep_add
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (s : rationalTimeIntersection A) :
    A (intVec (rationalTimeQuotientRep A.symm ρ +
        (((rationalTimeIntersectionSymmEquiv A).symm s : rationalTimeIntersection A.symm) :
          Fin d → ℤ))) =
      A (intVec (rationalTimeQuotientRep A.symm ρ)) + intVec s := by
  rw [intVec_add, map_add, rationalTimeIntersectionSymmEquiv_symm_apply_spec]

/-- Time argument after the finite-coset reindexing of the determinant-normalized raw Zak sum. -/
theorem rationalTimeIntersectionSymmEquiv_source_arg
    (A : RealCoord d ≃L[ℝ] RealCoord d) (x : RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (s : rationalTimeIntersection A) :
    A (x - intVec (rationalTimeQuotientRep A.symm ρ +
        (((rationalTimeIntersectionSymmEquiv A).symm s : rationalTimeIntersection A.symm) :
          Fin d → ℤ))) =
      A x - A (intVec (rationalTimeQuotientRep A.symm ρ)) - intVec s := by
  rw [map_sub, rationalTimeIntersectionSymmEquiv_map_rep_add]
  abel

private theorem dotProduct_comm_real {d : ℕ} (x y : RealCoord d) :
    dotProduct x y = dotProduct y x := by
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem rationalTimeIntersection_dualPairing_eq_int
    (A : RealCoord d ≃L[ℝ] RealCoord d) {k : Fin d → ℤ}
    (hk : k ∈ rationalTimeIntersection A) (m : Fin d → ℤ) :
    ∃ z : ℤ,
      dotProduct (intVec k) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) =
        (z : ℝ) := by
  rcases hk with ⟨u, hu⟩
  refine ⟨∑ i, m i * u i, ?_⟩
  have hpair := standardTransposeContinuousLinearEquiv_symm_pairing A (intVec m) (intVec u)
  rw [hu] at hpair
  calc
    dotProduct (intVec k) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) =
        dotProduct (standardTransposeContinuousLinearEquiv A.symm (intVec m)) (intVec k) := by
      rw [dotProduct_comm_real]
    _ = dotProduct (intVec m) (intVec u) := hpair
    _ = ((∑ i, m i * u i : ℤ) : ℝ) := by
      simp [dotProduct, intVec]

theorem rationalTimeIntersection_dualPairing_exp_eq_one
    (A : RealCoord d ≃L[ℝ] RealCoord d) {k : Fin d → ℤ}
    (hk : k ∈ rationalTimeIntersection A) (m : Fin d → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((dotProduct (intVec k) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) :
        ℝ) : ℂ)) = 1 := by
  rcases rationalTimeIntersection_dualPairing_eq_int A hk m with ⟨z, hz⟩
  rw [hz]
  norm_num
  have hexp :
      2 * Real.pi * Complex.I * (z : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
    ring_nf
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I z

/-- The integer-lattice character induced by shifting frequency by `A^{-T}m`. -/
def rationalDualShiftRawCharacter
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m : Fin d → ℤ) :
    AddChar (Fin d → ℤ) ℂ where
  toFun k :=
    Complex.exp (2 * Real.pi * Complex.I *
      ((dotProduct (intVec k) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) :
        ℝ) : ℂ))
  map_zero_eq_one' := by
    simp [dotProduct, intVec]
  map_add_eq_mul' := by
    intro a b
    have hdot :
        dotProduct (intVec (a + b))
            (standardTransposeContinuousLinearEquiv A.symm (intVec m)) =
          dotProduct (intVec a) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) +
            dotProduct (intVec b) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) := by
      rw [intVec_add]
      unfold dotProduct
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Pi.add_apply, add_mul]
    rw [hdot]
    rw [show
        2 * Real.pi * Complex.I *
            (((dotProduct (intVec a) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) +
                dotProduct (intVec b) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) :
                ℝ) : ℂ)) =
          (2 * Real.pi * Complex.I *
            ((dotProduct (intVec a) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) :
              ℝ) : ℂ)) +
            (2 * Real.pi * Complex.I *
              ((dotProduct (intVec b)
                (standardTransposeContinuousLinearEquiv A.symm (intVec m)) : ℝ) : ℂ)) by
      push_cast
      ring_nf]
    rw [Complex.exp_add]

theorem rationalDualShiftRawCharacter_eq_of_sub_mem
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m : Fin d → ℤ) {a b : Fin d → ℤ}
    (hsub : a - b ∈ rationalTimeIntersection A) :
    rationalDualShiftRawCharacter A m a = rationalDualShiftRawCharacter A m b := by
  have ha : a = (a - b) + b := by
    ext i
    simp
  have hdiff : rationalDualShiftRawCharacter A m (a - b) = 1 := by
    simpa [rationalDualShiftRawCharacter] using
      rationalTimeIntersection_dualPairing_exp_eq_one A hsub m
  calc
    rationalDualShiftRawCharacter A m a =
        rationalDualShiftRawCharacter A m ((a - b) + b) := by
      exact congrArg (fun k => rationalDualShiftRawCharacter A m k) ha
    _ = rationalDualShiftRawCharacter A m (a - b) *
        rationalDualShiftRawCharacter A m b := by
      exact AddChar.map_add_eq_mul (rationalDualShiftRawCharacter A m) (a - b) b
    _ = rationalDualShiftRawCharacter A m b := by
      rw [hdiff, one_mul]

/-- The quotient character induced by the integer frequency shift `m`. -/
def rationalDualShiftCharacter
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m : Fin d → ℤ) :
    RationalTimeCharacter A where
  toFun q :=
    Quotient.liftOn q (fun k : Fin d → ℤ => rationalDualShiftRawCharacter A m k) (by
      intro a b h
      have hq : (QuotientAddGroup.mk a : RationalTimeQuotient A) =
          QuotientAddGroup.mk b := Quotient.sound h
      have hsub : a - b ∈ rationalTimeIntersection A := by
        rwa [QuotientAddGroup.eq_iff_sub_mem] at hq
      exact rationalDualShiftRawCharacter_eq_of_sub_mem A m hsub)
  map_zero_eq_one' := by
    change rationalDualShiftRawCharacter A m (0 : Fin d → ℤ) = 1
    exact (rationalDualShiftRawCharacter A m).map_zero_eq_one'
  map_add_eq_mul' := by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro a b
    change rationalDualShiftRawCharacter A m (a + b) =
      rationalDualShiftRawCharacter A m a * rationalDualShiftRawCharacter A m b
    exact AddChar.map_add_eq_mul (rationalDualShiftRawCharacter A m) a b

theorem rationalDualShiftCharacter_mk
    (A : RealCoord d ≃L[ℝ] RealCoord d) (m k : Fin d → ℤ) :
    rationalDualShiftCharacter A m
        (QuotientAddGroup.mk k : RationalTimeQuotient A) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((dotProduct (intVec k) (standardTransposeContinuousLinearEquiv A.symm (intVec m)) :
          ℝ) : ℂ)) := by
  rfl

/-- The coordinate frequency attached to a finite quotient character, obtained from its values on
the standard integer basis. -/
def rationalCharacterFrequency
    (A : RealCoord d ≃L[ℝ] RealCoord d) (χ : RationalTimeCharacter A) : RealCoord d :=
  fun i =>
    Complex.arg (χ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A)) /
      (2 * Real.pi)

theorem rationalCharacterFrequency_single_spec
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] (χ : RationalTimeCharacter A) (i : Fin d) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((rationalCharacterFrequency A χ i : ℝ) : ℂ)) =
      χ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) := by
  classical
  let z : ℂ := χ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A)
  have hnorm : ‖z‖ = 1 := AddChar.norm_apply χ _
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  have hpolar' : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    simpa [z, hnorm] using hpolar
  have harg :
      2 * Real.pi * Complex.I *
          (((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ)) =
        (Complex.arg z : ℂ) * Complex.I := by
    have hreal :
        (2 * Real.pi) * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
      field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]
    have hscalar :
        ((2 * Real.pi : ℂ) *
            (((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ))) =
          (Complex.arg z : ℂ) := by
      exact_mod_cast hreal
    calc
      2 * Real.pi * Complex.I * (((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ)) =
          ((2 * Real.pi : ℂ) *
              (((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ))) * Complex.I := by
            ring_nf
      _ = (Complex.arg z : ℂ) * Complex.I := by
            rw [hscalar]
  change Complex.exp (2 * Real.pi * Complex.I *
      (((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ))) = z
  rw [harg]
  exact hpolar'

theorem rationalCharacterFrequency_mul_dualShift_coord_eq_add_int
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] (χ : RationalTimeCharacter A)
    (m : Fin d → ℤ) (i : Fin d) :
    ∃ z : ℤ,
      rationalCharacterFrequency A (rationalDualShiftCharacter A m * χ) i =
        (standardTransposeContinuousLinearEquiv A.symm (intVec m) i +
          rationalCharacterFrequency A χ i) + (z : ℝ) := by
  classical
  let β := standardTransposeContinuousLinearEquiv A.symm (intVec m)
  have hdot_single :
      dotProduct (intVec (Pi.single i (1 : ℤ))) β = β i := by
    unfold dotProduct intVec
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      simp
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hExp :
      Complex.exp (2 * Real.pi * Complex.I *
          ((rationalCharacterFrequency A (rationalDualShiftCharacter A m * χ) i : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((β i + rationalCharacterFrequency A χ i : ℝ)) : ℂ)) := by
    calc
      Complex.exp (2 * Real.pi * Complex.I *
          ((rationalCharacterFrequency A (rationalDualShiftCharacter A m * χ) i : ℝ) : ℂ)) =
          (rationalDualShiftCharacter A m * χ)
            (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) := by
        exact rationalCharacterFrequency_single_spec A
          (rationalDualShiftCharacter A m * χ) i
      _ = rationalDualShiftCharacter A m
            (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) *
          χ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) := by
        rw [AddChar.mul_apply]
      _ = Complex.exp (2 * Real.pi * Complex.I * ((β i : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((rationalCharacterFrequency A χ i : ℝ) : ℂ)) := by
        rw [rationalDualShiftCharacter_mk, hdot_single]
        rw [← rationalCharacterFrequency_single_spec A χ i]
      _ = Complex.exp (2 * Real.pi * Complex.I *
          (((β i + rationalCharacterFrequency A χ i : ℝ)) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
  rcases (Complex.exp_eq_exp_iff_exists_int.mp hExp) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have him := congrArg Complex.im hz
  norm_num at him
  field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero] at him
  linarith

theorem rationalCharacterFrequency_mul_dualShift_eq_add_intVec
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] (χ : RationalTimeCharacter A)
    (m : Fin d → ℤ) :
    ∃ z : Fin d → ℤ,
      rationalCharacterFrequency A (rationalDualShiftCharacter A m * χ) =
        standardTransposeContinuousLinearEquiv A.symm (intVec m) +
          rationalCharacterFrequency A χ + intVec z := by
  classical
  let z : Fin d → ℤ := fun i =>
    Classical.choose (rationalCharacterFrequency_mul_dualShift_coord_eq_add_int A χ m i)
  refine ⟨z, ?_⟩
  ext i
  have hi :=
    Classical.choose_spec (rationalCharacterFrequency_mul_dualShift_coord_eq_add_int A χ m i)
  change rationalCharacterFrequency A (rationalDualShiftCharacter A m * χ) i =
    (standardTransposeContinuousLinearEquiv A.symm (intVec m) i +
      rationalCharacterFrequency A χ i) + (z i : ℝ)
  exact hi

theorem rationalTimeCharacter_sum_mul_left
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (ψ : RationalTimeCharacter A) (F : RationalTimeCharacter A → ℂ) :
    (∑ χ : RationalTimeCharacter A, F (ψ * χ)) = ∑ χ : RationalTimeCharacter A, F χ := by
  classical
  letI : Fintype (RationalTimeQuotient A) := Fintype.ofFinite (RationalTimeQuotient A)
  simpa using
    (Fintype.sum_equiv (Equiv.mulLeft ψ)
      (fun χ : RationalTimeCharacter A => F ((Equiv.mulLeft ψ) χ)) F
      (by intro χ; rfl))

theorem rationalTimeQuotient_sum_add_left
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Fintype (RationalTimeQuotient A)]
    (a : RationalTimeQuotient A) (F : RationalTimeQuotient A → ℂ) :
    (∑ q : RationalTimeQuotient A, F (a + q)) = ∑ q : RationalTimeQuotient A, F q := by
  classical
  simpa using
    (Fintype.sum_equiv (Equiv.addLeft a)
      (fun q : RationalTimeQuotient A => F ((Equiv.addLeft a) q)) F
      (by intro q; rfl))

theorem IsZakQuasiperiodic.freq_int_shift {F : PhaseSpace d → ℂ}
    (hF : IsZakQuasiperiodic F) (m : Fin d → ℤ) (x ω : RealCoord d) :
    F (x, ω + intVec m) = F (x, ω) := by
  have h := hF 0 m (x, ω)
  simpa [phaseShift, intVec_zero, twistPhase, dotProduct, intVec] using h

theorem rationalCharacterAverage_dual_int_shift
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (g : CZWindow d) (x η : RealCoord d) (m : Fin d → ℤ) :
    (∑ χ : RationalTimeCharacter A,
        g.Z
          (x, η + standardTransposeContinuousLinearEquiv A.symm (intVec m) +
            rationalCharacterFrequency A χ)) =
      ∑ χ : RationalTimeCharacter A, g.Z (x, η + rationalCharacterFrequency A χ) := by
  classical
  let ψ : RationalTimeCharacter A := rationalDualShiftCharacter A m
  have hstep :
      (∑ χ : RationalTimeCharacter A,
          g.Z
            (x, η + standardTransposeContinuousLinearEquiv A.symm (intVec m) +
              rationalCharacterFrequency A χ)) =
        ∑ χ : RationalTimeCharacter A,
          g.Z (x, η + rationalCharacterFrequency A (ψ * χ)) := by
    apply Finset.sum_congr rfl
    intro χ _hχ
    rcases rationalCharacterFrequency_mul_dualShift_eq_add_intVec A χ m with ⟨z, hz⟩
    have harg :
        η + standardTransposeContinuousLinearEquiv A.symm (intVec m) +
            rationalCharacterFrequency A χ =
          (η + rationalCharacterFrequency A (ψ * χ)) + intVec (-z) := by
      rw [hz]
      ext i
      simp [Pi.add_apply, intVec]
      abel
    rw [harg]
    exact IsZakQuasiperiodic.freq_int_shift g.quasiperiodic_Z (-z) x
      (η + rationalCharacterFrequency A (ψ * χ))
  rw [hstep]
  exact rationalTimeCharacter_sum_mul_left A ψ
    (fun χ : RationalTimeCharacter A => g.Z (x, η + rationalCharacterFrequency A χ))

theorem twistPhase_add_freq {d : ℕ} (n : Fin d → ℤ) (v w : RealCoord d) :
    twistPhase n (v + w) = twistPhase n v * twistPhase n w := by
  unfold twistPhase
  have hdot :
      (dotProduct (intVec n) (v + w) : ℂ) =
        (dotProduct (intVec n) v : ℂ) + (dotProduct (intVec n) w : ℂ) := by
    simp [dotProduct, intVec, Finset.sum_add_distrib, mul_add]
  rw [hdot, mul_add, Complex.exp_add]

theorem twistPhase_standardTranspose_symm_image
    (A : RealCoord d ≃L[ℝ] RealCoord d) {delta s : Fin d → ℤ}
    (hs : A (intVec delta) = intVec s) (ω : RealCoord d) :
    twistPhase s (standardTransposeContinuousLinearEquiv A.symm ω) =
      modulationPhase (intVec delta) ω := by
  unfold twistPhase modulationPhase
  have hpair := standardTransposeContinuousLinearEquiv_symm_pairing A ω (intVec delta)
  rw [hs] at hpair
  have hdot :
      dotProduct (intVec s) (standardTransposeContinuousLinearEquiv A.symm ω) =
        dotProduct (intVec delta) ω := by
    calc
      dotProduct (intVec s) (standardTransposeContinuousLinearEquiv A.symm ω) =
          dotProduct (standardTransposeContinuousLinearEquiv A.symm ω) (intVec s) := by
        rw [dotProduct_comm_real]
      _ = dotProduct ω (intVec delta) := hpair
      _ = dotProduct (intVec delta) ω := by
        rw [dotProduct_comm_real]
  rw [hdot]
  congr 1
  push_cast
  ring_nf

/-- Phase factor after the finite-coset reindexing of the determinant-normalized raw Zak sum. -/
theorem rationalTimeIntersectionSymmEquiv_phase_factor
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (s : rationalTimeIntersection A)
    (ω : RealCoord d) :
    modulationPhase
        (intVec (rationalTimeQuotientRep A.symm ρ +
          (((rationalTimeIntersectionSymmEquiv A).symm s : rationalTimeIntersection A.symm) :
            Fin d → ℤ))) ω =
      modulationPhase (intVec (rationalTimeQuotientRep A.symm ρ)) ω *
        twistPhase s (standardTransposeContinuousLinearEquiv A.symm ω) := by
  rw [intVec_add, modulationPhase_add]
  rw [twistPhase_standardTranspose_symm_image A
    (rationalTimeIntersectionSymmEquiv_symm_apply_spec A s) ω]

private theorem quotient_mk_eq_sum_single
    (A : RealCoord d ≃L[ℝ] RealCoord d) (n : Fin d → ℤ) :
    (QuotientAddGroup.mk n : RationalTimeQuotient A) =
      ∑ i : Fin d, n i •
        (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) := by
  have hn : n = ∑ i : Fin d, n i • (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
    ext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  simpa using
    congrArg (fun x : Fin d → ℤ => (QuotientAddGroup.mk x : RationalTimeQuotient A)) hn

private theorem addChar_map_sum_eq_prod {ι A M : Type*}
    [AddCommMonoid A] [CommMonoid M] (χ : AddChar A M) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s has ih =>
      simp [has, Finset.sum_insert, Finset.prod_insert, AddChar.map_add_eq_mul, ih]

theorem rationalCharacterFrequency_spec
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] (χ : RationalTimeCharacter A) (n : Fin d → ℤ) :
    χ (QuotientAddGroup.mk n : RationalTimeQuotient A) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((dotProduct (fun i => (n i : ℝ)) (rationalCharacterFrequency A χ) : ℝ) : ℂ)) := by
  classical
  have hχ :
      χ (QuotientAddGroup.mk n : RationalTimeQuotient A) =
        ∏ i : Fin d,
          χ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) ^
            (n i) := by
    rw [quotient_mk_eq_sum_single A n]
    rw [addChar_map_sum_eq_prod χ]
    apply Finset.prod_congr rfl
    intro i _
    rw [AddChar.map_zsmul_eq_zpow]
  rw [hχ]
  symm
  calc
    Complex.exp (2 * Real.pi * Complex.I *
        ((dotProduct (fun i => (n i : ℝ)) (rationalCharacterFrequency A χ) : ℝ) : ℂ)) =
        ∏ i : Fin d,
          Complex.exp ((n i : ℂ) *
            (2 * Real.pi * Complex.I *
              ((rationalCharacterFrequency A χ i : ℝ) : ℂ))) := by
      rw [← Complex.exp_sum]
      congr 1
      simp [dotProduct, Finset.mul_sum]
      ring_nf
    _ = ∏ i : Fin d,
          (Complex.exp (2 * Real.pi * Complex.I *
            ((rationalCharacterFrequency A χ i : ℝ) : ℂ))) ^ (n i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Complex.exp_int_mul]
    _ = ∏ i : Fin d,
          χ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : RationalTimeQuotient A) ^
            (n i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [rationalCharacterFrequency_single_spec A χ i]

theorem rationalCharacterFrequency_exp_eq_one_of_mem_intersection
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (χ : RationalTimeCharacter A) {n : Fin d → ℤ} (hn : n ∈ rationalTimeIntersection A) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((dotProduct (intVec n) (rationalCharacterFrequency A χ) : ℝ) : ℂ)) = 1 := by
  have hχ := rationalCharacterFrequency_spec A χ n
  have hzero : (QuotientAddGroup.mk n : RationalTimeQuotient A) = 0 :=
    (rationalTimeQuotient_mk_eq_zero_iff A n).mpr hn
  rw [hzero] at hχ
  simpa [intVec] using hχ.symm

theorem twistPhase_rationalCharacterFrequency_eq_one_of_mem_intersection
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (χ : RationalTimeCharacter A) {n : Fin d → ℤ} (hn : n ∈ rationalTimeIntersection A) :
    twistPhase n (rationalCharacterFrequency A χ) = 1 := by
  simpa [twistPhase] using
    rationalCharacterFrequency_exp_eq_one_of_mem_intersection A χ hn

theorem sourceTimeShift_phase_cancel
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (χ : RationalTimeCharacter A) {n r r₀ delta s : Fin d → ℤ}
    (hdelta : delta = n + r₀ - r) (hs : A (intVec delta) = intVec s)
    (ω : RealCoord d) :
    modulationPhase (intVec r) ω *
        twistPhase s
          (standardTransposeContinuousLinearEquiv A.symm ω + rationalCharacterFrequency A χ) =
      twistPhase n ω * modulationPhase (intVec r₀) ω := by
  have hs_mem : s ∈ rationalTimeIntersection A := ⟨delta, hs⟩
  rw [twistPhase_add_freq]
  rw [twistPhase_standardTranspose_symm_image A hs]
  rw [twistPhase_rationalCharacterFrequency_eq_one_of_mem_intersection A χ hs_mem]
  rw [mul_one]
  rw [← modulationPhase_add]
  have hsum : intVec r + intVec delta = intVec n + intVec r₀ := by
    subst delta
    ext i
    simp [intVec]
  rw [hsum]
  rw [modulationPhase_add]
  have htwist : modulationPhase (intVec n) ω = twistPhase n ω := by
    unfold modulationPhase twistPhase
    congr 1
    push_cast
    ring_nf
  rw [htwist]

/-- Multiplying the `n`th `q = 1` Zak summand by a finite quotient character is the same as
shifting the Zak frequency variable by the concrete frequency representing that character. -/
theorem zakRaw_one_frequency_shift_eq_character_weighted
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    [Finite (RationalTimeQuotient A)] (χ : RationalTimeCharacter A)
    (f : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d) :
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
        (x, ω + rationalCharacterFrequency A χ) =
      ∑' n : Fin d → ℤ,
        χ (QuotientAddGroup.mk n : RationalTimeQuotient A) *
          (f (x - intVec n) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((dotProduct (intVec n) ω : ℝ) : ℂ))) := by
  classical
  unfold zakRaw
  rw [show ((Real.sqrt (1 : ℕ) : ℂ) = 1) by norm_num]
  simp only [lambdaOfInt_one, one_mul]
  refine tsum_congr (fun n => ?_)
  have hχ :
      χ (QuotientAddGroup.mk n : RationalTimeQuotient A) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((dotProduct (intVec n) (rationalCharacterFrequency A χ) : ℝ) : ℂ)) := by
    simpa [intVec] using rationalCharacterFrequency_spec A χ n
  rw [hχ]
  have hdot :
      dotProduct (intVec n) (ω + rationalCharacterFrequency A χ) =
        dotProduct (intVec n) ω + dotProduct (intVec n) (rationalCharacterFrequency A χ) := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Pi.add_apply, mul_add]
  rw [hdot]
  rw [show
      2 * Real.pi * Complex.I *
          (((dotProduct (intVec n) ω +
              dotProduct (intVec n) (rationalCharacterFrequency A χ) : ℝ) : ℂ)) =
          (2 * Real.pi * Complex.I * ((dotProduct (intVec n) ω : ℝ) : ℂ)) +
          (2 * Real.pi * Complex.I *
            ((dotProduct (intVec n) (rationalCharacterFrequency A χ) : ℝ) : ℂ)) by
    push_cast
    ring_nf]
  rw [Complex.exp_add]
  ring

/-- Algebra-only finite coset data for the rational Zak formula.

The finite quotient and character orthogonality are deliberately derived from `A` and `hA`, not
stored as fields. -/
structure RationalZakCosetData (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) where
  rep : RationalTimeQuotient A → Fin d → ℤ := rationalTimeQuotientRep A
  mk_rep : ∀ q : RationalTimeQuotient A, QuotientAddGroup.mk (rep q) = q := by
    intro q
    exact rationalTimeQuotient_mk_rep A q

namespace RationalZakCosetData

variable {A : RealCoord d ≃L[ℝ] RealCoord d} {hA : HasRationalCoordinateMatrix A}

def canonical (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) : RationalZakCosetData A hA where
  rep := rationalTimeQuotientRep A
  mk_rep := rationalTimeQuotient_mk_rep A

@[reducible]
def fintype (_C : RationalZakCosetData A hA) :
    Fintype (RationalTimeQuotient A) :=
  rationalTimeQuotientFintype A hA

instance finite (_C : RationalZakCosetData A hA) : Finite (RationalTimeQuotient A) :=
  finite_rationalTimeIntersection_quotient A hA

theorem sub_rep_mem (C : RationalZakCosetData A hA) (n : Fin d → ℤ) :
    n - C.rep (QuotientAddGroup.mk n : RationalTimeQuotient A) ∈
      rationalTimeIntersection A := by
  have hmk := (C.mk_rep (QuotientAddGroup.mk n : RationalTimeQuotient A)).symm
  rw [QuotientAddGroup.eq_iff_sub_mem] at hmk
  simpa [sub_eq_add_neg, add_comm] using hmk

end RationalZakCosetData

/-- Complex determinant-normalizing scalar for coordinate dilation. -/
def determinantDilationScale
    (A : RealCoord d ≃L[ℝ] RealCoord d) : ℂ :=
  ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ)

/-- One finite-character summand in the Schwartz finite-coset Zak representative. -/
def finiteCosetDilationZakSchwartzCharacterSummand
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Fintype (RationalTimeQuotient A)]
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d)
    (ρ : RationalTimeQuotient A.symm) : ℂ :=
  let r := rationalTimeQuotientRep A.symm ρ
  modulationPhase (intVec r) p.2 *
    ∑ χ : RationalTimeCharacter A,
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
        (A p.1 - A (intVec r),
          standardTransposeContinuousLinearEquiv A.symm p.2 + rationalCharacterFrequency A χ)

/-- One target-intersection subgroup summand in the Schwartz finite-coset Zak representative. -/
def finiteCosetDilationZakSchwartzSubgroupSummand
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SchwartzMap (RealCoord d) ℂ)
    (p : PhaseSpace d) (ρ : RationalTimeQuotient A.symm) : ℂ :=
  let r := rationalTimeQuotientRep A.symm ρ
  modulationPhase (intVec r) p.2 *
    ∑' s : rationalTimeIntersection A,
      f (A p.1 - A (intVec r) - intVec s) *
        twistPhase s (standardTransposeContinuousLinearEquiv A.symm p.2)

/-- Schwartz-level finite-coset Zak representative for determinant-normalized rational coordinate
dilation.  This is the raw-series version of `finiteCosetDilationZak`, before replacing the
Schwartz Zak transform by an arbitrary bundled `CZWindow.Z`. -/
def finiteCosetDilationZakSchwartz
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseSpace d → ℂ :=
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  fun p =>
    determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
      ∑ ρ : RationalTimeQuotient A.symm,
        finiteCosetDilationZakSchwartzCharacterSummand A f p ρ

/-- Schwartz-level finite-coset representative with the target intersection subgroup still written
as an infinite subgroup sum.  The finite-character filter turns this into
`finiteCosetDilationZakSchwartz`. -/
def finiteCosetDilationZakSchwartzSubgroup
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseSpace d → ℂ :=
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  fun p =>
    determinantDilationScale A *
      ∑ ρ : RationalTimeQuotient A.symm,
        finiteCosetDilationZakSchwartzSubgroupSummand A f p ρ

/-- Finite-coset Zak representative for determinant-normalized rational coordinate dilation.

The outer finite sum runs over source integer cosets modulo `{n | A n ∈ ℤ^d}`.  The inner
character average filters the ordinary Zak sum of `g` to the target intersection
`Aℤ^d ∩ ℤ^d`. -/
def finiteCosetDilationZak
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (g : CZWindow d) : PhaseSpace d → ℂ :=
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  fun p =>
    determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
      ∑ ρ : RationalTimeQuotient A.symm,
        let r := rationalTimeQuotientRep A.symm ρ
        modulationPhase (intVec r) p.2 *
          ∑ χ : RationalTimeCharacter A,
            g.Z
              (A p.1 - A (intVec r),
                standardTransposeContinuousLinearEquiv A.symm p.2 +
                  rationalCharacterFrequency A χ)

theorem finiteCosetDilationZak_continuous
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (g : CZWindow d) :
    Continuous (finiteCosetDilationZak A hA g) := by
  classical
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  have hsource : Continuous fun p : PhaseSpace d =>
      ∑ ρ : RationalTimeQuotient A.symm,
        let r := rationalTimeQuotientRep A.symm ρ
        modulationPhase (intVec r) p.2 *
          ∑ χ : RationalTimeCharacter A,
            g.Z
              (A p.1 - A (intVec r),
                standardTransposeContinuousLinearEquiv A.symm p.2 +
                  rationalCharacterFrequency A χ) := by
    exact continuous_finset_sum Finset.univ fun ρ _hρ => by
      let r := rationalTimeQuotientRep A.symm ρ
      have hphase : Continuous fun p : PhaseSpace d => modulationPhase (intVec r) p.2 :=
        (modulationPhase_continuous (intVec r)).comp continuous_snd
      have hchars : Continuous fun p : PhaseSpace d =>
          ∑ χ : RationalTimeCharacter A,
            g.Z
              (A p.1 - A (intVec r),
                standardTransposeContinuousLinearEquiv A.symm p.2 +
                  rationalCharacterFrequency A χ) := by
        exact continuous_finset_sum Finset.univ fun χ _hχ => by
          exact g.continuous_Z.comp (Continuous.prodMk
            ((A.continuous.comp continuous_fst).sub continuous_const)
            (((standardTransposeContinuousLinearEquiv A.symm).continuous.comp continuous_snd).add
              continuous_const))
      exact hphase.mul hchars
  change Continuous
    (fun p : PhaseSpace d =>
      determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ ρ : RationalTimeQuotient A.symm,
          let r := rationalTimeQuotientRep A.symm ρ
          modulationPhase (intVec r) p.2 *
            ∑ χ : RationalTimeCharacter A,
              g.Z
                (A p.1 - A (intVec r),
                  standardTransposeContinuousLinearEquiv A.symm p.2 +
                    rationalCharacterFrequency A χ))
  simpa [Nat.card_eq_fintype_card, Pi.mul_apply, mul_assoc] using
    (continuous_const.mul (continuous_const.mul hsource) :
      Continuous fun p : PhaseSpace d =>
        determinantDilationScale A *
          ((Fintype.card (RationalTimeQuotient A) : ℂ)⁻¹ *
            ∑ ρ : RationalTimeQuotient A.symm,
              let r := rationalTimeQuotientRep A.symm ρ
              modulationPhase (intVec r) p.2 *
                ∑ χ : RationalTimeCharacter A,
                  g.Z
                    (A p.1 - A (intVec r),
                      standardTransposeContinuousLinearEquiv A.symm p.2 +
                        rationalCharacterFrequency A χ)))

theorem finiteCosetDilationZak_freq_int_shift
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (g : CZWindow d) (m : Fin d → ℤ) (x ω : RealCoord d) :
    finiteCosetDilationZak A hA g (x, ω + intVec m) =
      finiteCosetDilationZak A hA g (x, ω) := by
  classical
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  unfold finiteCosetDilationZak
  congr 1
  apply Finset.sum_congr rfl
  intro ρ _hρ
  let r := rationalTimeQuotientRep A.symm ρ
  have hphase : modulationPhase (intVec r) (ω + intVec m) = modulationPhase (intVec r) ω := by
    simpa [modulationPhase, twistPhase, mul_assoc, mul_comm, mul_left_comm] using
      twistPhase_shift_freq r m ω
  have hlin :
      standardTransposeContinuousLinearEquiv A.symm (ω + intVec m) =
        standardTransposeContinuousLinearEquiv A.symm ω +
          standardTransposeContinuousLinearEquiv A.symm (intVec m) := by
    simp
  dsimp
  rw [hphase, hlin]
  congr 1
  simpa [add_assoc] using
    rationalCharacterAverage_dual_int_shift A g (A x - A (intVec r))
      (standardTransposeContinuousLinearEquiv A.symm ω) m

theorem finiteCosetDilationZak_time_int_shift
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (g : CZWindow d) (n : Fin d → ℤ) (x ω : RealCoord d) :
    finiteCosetDilationZak A hA g (x + intVec n, ω) =
      twistPhase n ω * finiteCosetDilationZak A hA g (x, ω) := by
  classical
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  let a : RationalTimeQuotient A.symm := QuotientAddGroup.mk n
  let shifted : RationalTimeQuotient A.symm → ℂ := fun ρ =>
    let r := rationalTimeQuotientRep A.symm ρ
    modulationPhase (intVec r) ω *
      ∑ χ : RationalTimeCharacter A,
        g.Z
          (A (x + intVec n) - A (intVec r),
            standardTransposeContinuousLinearEquiv A.symm ω + rationalCharacterFrequency A χ)
  let base : RationalTimeQuotient A.symm → ℂ := fun ρ =>
    let r := rationalTimeQuotientRep A.symm ρ
    modulationPhase (intVec r) ω *
      ∑ χ : RationalTimeCharacter A,
        g.Z
          (A x - A (intVec r),
            standardTransposeContinuousLinearEquiv A.symm ω + rationalCharacterFrequency A χ)
  have hsummand :
      ∀ ρ : RationalTimeQuotient A.symm,
        shifted (a + ρ) = twistPhase n ω * base ρ := by
    intro ρ
    let r := rationalTimeQuotientRep A.symm (a + ρ)
    let r₀ := rationalTimeQuotientRep A.symm ρ
    let delta : Fin d → ℤ := n + r₀ - r
    have hmk_r :
        (QuotientAddGroup.mk r : RationalTimeQuotient A.symm) = a + ρ := by
      exact rationalTimeQuotient_mk_rep A.symm (a + ρ)
    have hmk_r₀ :
        (QuotientAddGroup.mk r₀ : RationalTimeQuotient A.symm) = ρ := by
      exact rationalTimeQuotient_mk_rep A.symm ρ
    have hmk_delta :
        (QuotientAddGroup.mk delta : RationalTimeQuotient A.symm) = 0 := by
      change (QuotientAddGroup.mk (n + r₀ - r) : RationalTimeQuotient A.symm) = 0
      calc
        (QuotientAddGroup.mk (n + r₀ - r) : RationalTimeQuotient A.symm) =
            a + ρ - (a + ρ) := by
          simp [a, hmk_r, hmk_r₀]
        _ = 0 := by simp
    have hdelta_mem : delta ∈ rationalTimeIntersection A.symm :=
      (rationalTimeQuotient_mk_eq_zero_iff A.symm delta).mp hmk_delta
    rcases (mem_rationalTimeIntersection_symm_iff A delta).mp hdelta_mem with ⟨s, hs⟩
    have harg :
        A (x + intVec n) - A (intVec r) =
          (A x - A (intVec r₀)) + intVec s := by
      have hdelta_vec : intVec delta = intVec n + intVec r₀ - intVec r := by
        ext i
        simp [delta, intVec]
      have hs' : A (intVec n + intVec r₀ - intVec r) = intVec s := by
        rw [← hdelta_vec]
        exact hs
      calc
        A (x + intVec n) - A (intVec r) =
            A x + A (intVec n) - A (intVec r) := by
          simp
        _ = A x - A (intVec r₀) + A (intVec n + intVec r₀ - intVec r) := by
          ext i
          simp [map_add, map_sub]
          ring
        _ = A x - A (intVec r₀) + intVec s := by
          rw [hs']
    unfold shifted base
    dsimp only
    change
      modulationPhase (intVec r) ω *
          ∑ χ : RationalTimeCharacter A,
            g.Z
              (A (x + intVec n) - A (intVec r),
                standardTransposeContinuousLinearEquiv A.symm ω +
                  rationalCharacterFrequency A χ) =
        twistPhase n ω *
          (modulationPhase (intVec r₀) ω *
            ∑ χ : RationalTimeCharacter A,
              g.Z
                (A x - A (intVec r₀),
                  standardTransposeContinuousLinearEquiv A.symm ω +
                    rationalCharacterFrequency A χ))
    rw [harg]
    rw [Finset.mul_sum]
    rw [show
        twistPhase n ω *
            (modulationPhase (intVec r₀) ω *
              ∑ χ : RationalTimeCharacter A,
                g.Z
                  (A x - A (intVec r₀),
                    standardTransposeContinuousLinearEquiv A.symm ω +
                      rationalCharacterFrequency A χ)) =
          ∑ χ : RationalTimeCharacter A,
            (twistPhase n ω * modulationPhase (intVec r₀) ω) *
              g.Z
                (A x - A (intVec r₀),
                  standardTransposeContinuousLinearEquiv A.symm ω +
                      rationalCharacterFrequency A χ) by
      rw [← mul_assoc]
      rw [Finset.mul_sum]]
    apply Finset.sum_congr rfl
    intro χ _hχ
    have hg := g.quasiperiodic_Z s 0
      (A x - A (intVec r₀),
        standardTransposeContinuousLinearEquiv A.symm ω + rationalCharacterFrequency A χ)
    have hg' :
        g.Z
            ((A x - A (intVec r₀)) + intVec s,
              standardTransposeContinuousLinearEquiv A.symm ω +
                rationalCharacterFrequency A χ) =
          twistPhase s
              (standardTransposeContinuousLinearEquiv A.symm ω +
                rationalCharacterFrequency A χ) *
            g.Z
              (A x - A (intVec r₀),
                standardTransposeContinuousLinearEquiv A.symm ω +
                  rationalCharacterFrequency A χ) := by
      simpa [phaseShift, intVec_zero] using hg
    rw [hg']
    rw [← mul_assoc]
    rw [sourceTimeShift_phase_cancel A χ (hdelta := rfl) (hs := hs) ω]
  have hsum :
      (∑ ρ : RationalTimeQuotient A.symm, shifted ρ) =
        twistPhase n ω * ∑ ρ : RationalTimeQuotient A.symm, base ρ := by
    calc
      (∑ ρ : RationalTimeQuotient A.symm, shifted ρ) =
          ∑ ρ : RationalTimeQuotient A.symm, shifted (a + ρ) := by
        exact (rationalTimeQuotient_sum_add_left A.symm a shifted).symm
      _ = ∑ ρ : RationalTimeQuotient A.symm, twistPhase n ω * base ρ := by
        apply Finset.sum_congr rfl
        intro ρ _hρ
        exact hsummand ρ
      _ = twistPhase n ω * ∑ ρ : RationalTimeQuotient A.symm, base ρ := by
        rw [Finset.mul_sum]
  unfold finiteCosetDilationZak
  change
    determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        (∑ ρ : RationalTimeQuotient A.symm, shifted ρ) =
      twistPhase n ω *
        (determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
          ∑ ρ : RationalTimeQuotient A.symm, base ρ)
  rw [hsum]
  ring

theorem finiteCosetDilationZak_quasiperiodic
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (g : CZWindow d) :
    IsZakQuasiperiodic (finiteCosetDilationZak A hA g) := by
  intro n m p
  rcases p with ⟨x, ω⟩
  change finiteCosetDilationZak A hA g (x + intVec n, ω + intVec m) =
    twistPhase n ω * finiteCosetDilationZak A hA g (x, ω)
  rw [finiteCosetDilationZak_freq_int_shift A hA g m (x + intVec n) ω]
  rw [finiteCosetDilationZak_time_int_shift A hA g n x ω]

/-- Closed unit cube in one standard coordinate block. -/
private def standardClosedCoordCube (d : ℕ) : Set (RealCoord d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1

/-- Closed standard phase cube `[0,1]^d × [0,1]^d`. -/
private def standardClosedPhaseCube (d : ℕ) : Set (PhaseSpace d) :=
  standardClosedCoordCube d ×ˢ standardClosedCoordCube d

private theorem isCompact_standardClosedCoordCube {d : ℕ} :
    IsCompact (standardClosedCoordCube d) := by
  simpa [standardClosedCoordCube] using
    (isCompact_univ_pi fun _ : Fin d => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))

private theorem isCompact_standardClosedPhaseCube {d : ℕ} :
    IsCompact (standardClosedPhaseCube d) := by
  exact (isCompact_standardClosedCoordCube (d := d)).prod
    (isCompact_standardClosedCoordCube (d := d))

private theorem phaseRep_one_mem_standardClosedPhaseCube {d : ℕ} (z : PhaseTorus d) :
    phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z ∈
      standardClosedPhaseCube d := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases phaseRep_mem_fundamentalRectangle hq z with ⟨hx, hω⟩
  constructor
  · intro i _
    have hxi := hx i
    have hIco : (phaseRep hq z).1 i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Q] using hxi
    exact Set.Ico_subset_Icc_self hIco
  · intro i _
    have hωi := hω i
    have hIco : (phaseRep hq z).2 i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Qdual] using hωi
    exact Set.Ico_subset_Icc_self hIco

private theorem fundamentalRectangle_one_subset_standardClosedPhaseCube {d : ℕ} :
    Q (d := d) (show 0 < (1 : ℕ) by norm_num) ×ˢ
        Qdual (d := d) (show 0 < (1 : ℕ) by norm_num) ⊆
      standardClosedPhaseCube d := by
  let hq : 0 < (1 : ℕ) := by norm_num
  intro p hp
  rcases hp with ⟨hx, hω⟩
  constructor
  · intro i _
    have hxi := hx i
    have hIco : p.1 i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Q] using hxi
    exact Set.Ico_subset_Icc_self hIco
  · intro i _
    have hωi := hω i
    have hIco : p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Qdual] using hωi
    exact Set.Ico_subset_Icc_self hIco

/-- The finite-coset representative pulled back by the fundamental phase representative is in
`L²` on the phase torus. -/
theorem finiteCosetDilationZak_phaseRep_memLp
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) :
    MeasureTheory.MemLp
      (fun z : PhaseTorus d =>
        finiteCosetDilationZak A hA g
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z))
      2 (phaseTorusMeasure d) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have hcompact : IsCompact (standardClosedPhaseCube d) :=
    isCompact_standardClosedPhaseCube (d := d)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (finiteCosetDilationZak_continuous A hA g).continuousOn
  have hbound : ∀ z : PhaseTorus d,
      ‖finiteCosetDilationZak A hA g (phaseRep hq z)‖ ≤ C := by
    intro z
    exact hC (phaseRep hq z) (phaseRep_one_mem_standardClosedPhaseCube z)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun z : PhaseTorus d => finiteCosetDilationZak A hA g (phaseRep hq z))
      (phaseTorusMeasure d) :=
    ((finiteCosetDilationZak_continuous A hA g).measurable.comp
      (phaseRep_measurable hq)).aestronglyMeasurable
  exact MeasureTheory.MemLp.of_bound hmeas C (Filter.Eventually.of_forall hbound)

/-- The `L²` torus element represented by the finite-coset Zak formula. -/
def finiteCosetDilationZakLp
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) : ZakCodomain d :=
  (finiteCosetDilationZak_phaseRep_memLp A hA g).toLp
    (fun z : PhaseTorus d =>
      finiteCosetDilationZak A hA g
        (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z))

theorem finiteCosetDilationZakLp_ae_eq
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) :
    (finiteCosetDilationZakLp A hA g : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d =>
          finiteCosetDilationZak A hA g
            (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
  simpa [finiteCosetDilationZakLp] using
    (MeasureTheory.MemLp.coeFn_toLp (finiteCosetDilationZak_phaseRep_memLp A hA g))

theorem finiteCosetDilationZak_eq_of_Z_eq
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) {g h : CZWindow d}
    (hZ : g.Z = h.Z) :
    finiteCosetDilationZak A hA g = finiteCosetDilationZak A hA h := by
  classical
  funext p
  unfold finiteCosetDilationZak
  simp [hZ]

theorem finiteCosetDilationZakLp_eq_of_Z_eq
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) {g h : CZWindow d}
    (hZ : g.Z = h.Z) :
    finiteCosetDilationZakLp A hA g = finiteCosetDilationZakLp A hA h := by
  apply MeasureTheory.Lp.ext
  have hpoint :
      (fun z : PhaseTorus d =>
        finiteCosetDilationZak A hA g
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z)) =
      fun z : PhaseTorus d =>
        finiteCosetDilationZak A hA h
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
    funext z
    rw [finiteCosetDilationZak_eq_of_Z_eq A hA hZ]
  exact (finiteCosetDilationZakLp_ae_eq A hA g).trans
    ((Filter.EventuallyEq.of_eq hpoint).trans
      (finiteCosetDilationZakLp_ae_eq A hA h).symm)

/-- Continuous functions on the phase torus are determined by their Haar-a.e. values. -/
theorem continuous_phaseTorus_eq_of_ae_eq
    {F G : PhaseTorus d → ℂ} (hF : Continuous F) (hG : Continuous G)
    (h : F =ᵐ[phaseTorusMeasure d] G) :
    F = G := by
  let F' : C(PhaseTorus d, ℂ) := ⟨F, hF⟩
  let G' : C(PhaseTorus d, ℂ) := ⟨G, hG⟩
  have hLp :
      ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ F' =
        ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ G' := by
    apply MeasureTheory.Lp.ext
    exact (ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d)
      (𝕜 := ℂ) F').trans
      (h.trans (ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d)
        (𝕜 := ℂ) G').symm)
  have hFG : F' = G' :=
    (ContinuousMap.toLp_inj (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) (𝕜 := ℂ)).mp hLp
  ext z
  exact congrFun (congrArg (fun H : C(PhaseTorus d, ℂ) => (H : PhaseTorus d → ℂ)) hFG) z

/-- The quotient map from the standard phase rectangle to the phase torus pushes restricted
Lebesgue measure to the normalized torus Haar measure. -/
theorem phaseToTorus_map_restrict_fundamental_eq {q : ℕ} (hq : 0 < q) :
    MeasureTheory.Measure.map (phaseToTorus (d := d) hq)
      (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)) =
        phaseTorusMeasure d := by
  apply MeasureTheory.Measure.ext
  intro s hs
  rw [MeasureTheory.Measure.map_apply (phaseToTorus_continuous hq).measurable hs]
  have hpre_meas : MeasurableSet ((phaseToTorus (d := d) hq) ⁻¹' s) :=
    hs.preimage (phaseToTorus_continuous hq).measurable
  rw [MeasureTheory.Measure.restrict_apply hpre_meas]
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  have hS_lt_top : MeasureTheory.volume S < ⊤ := by
    have hint : MeasureTheory.IntegrableOn (fun _ : PhaseSpace d => (1 : ℂ)) S
        MeasureTheory.volume :=
      integrableOn_Q_prod_Qdual_of_continuous hq continuous_const
    have hfiniteIntegral := hint.2
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm] at hfiniteIntegral
    simpa [S] using hfiniteIntegral
  have hfint : MeasureTheory.Integrable
      (s.indicator (fun _ : PhaseTorus d => (1 : ℝ))) (phaseTorusMeasure d) := by
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hs
  have hInt := phaseToTorus_measurePreserving hq
    (s.indicator (fun _ : PhaseTorus d => (1 : ℝ))) hfint
  have hleftInt :
      ∫ z : PhaseTorus d, s.indicator (fun _ : PhaseTorus d => (1 : ℝ)) z
        ∂phaseTorusMeasure d = ((phaseTorusMeasure d) s).toReal := by
    simpa [MeasureTheory.measureReal_def] using
      MeasureTheory.integral_indicator_one (μ := phaseTorusMeasure d) hs
  have hind :
      (fun p : PhaseSpace d =>
        s.indicator (fun _ : PhaseTorus d => (1 : ℝ)) (phaseToTorus hq p)) =
        ((phaseToTorus (d := d) hq) ⁻¹' s).indicator
          (fun _ : PhaseSpace d => (1 : ℝ)) := by
    ext p
    by_cases hp : phaseToTorus hq p ∈ s
    · simp [Set.indicator_of_mem, hp]
    · simp [Set.indicator_of_notMem, hp]
  rw [hleftInt, hind] at hInt
  rw [MeasureTheory.setIntegral_indicator hpre_meas] at hInt
  rw [MeasureTheory.setIntegral_one_eq_measureReal] at hInt
  have hreal :
      (MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ S)).toReal =
        ((phaseTorusMeasure d) s).toReal := by
    simpa [S, Set.inter_comm] using hInt.symm
  have hfinite_left :
      MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ S) ≠ ∞ := by
    exact ne_of_lt ((MeasureTheory.measure_mono Set.inter_subset_right).trans_lt hS_lt_top)
  have hfinite_right : (phaseTorusMeasure d) s ≠ ∞ :=
    ne_of_lt (MeasureTheory.measure_lt_top (phaseTorusMeasure d) s)
  exact (ENNReal.toReal_eq_toReal_iff' hfinite_left hfinite_right).mp hreal

/-- On the fundamental rectangle, the preimage measure of a torus set is exactly its torus
measure. -/
theorem phaseToTorus_preimage_measure_fundamental_eq {q : ℕ} (hq : 0 < q)
    {s : Set (PhaseTorus d)} (hs : MeasurableSet s) :
    MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ (Q hq ×ˢ Qdual hq)) =
      phaseTorusMeasure d s := by
  have hmap := phaseToTorus_map_restrict_fundamental_eq (d := d) hq
  have hpre_meas : MeasurableSet ((phaseToTorus (d := d) hq) ⁻¹' s) :=
    hs.preimage (phaseToTorus_continuous hq).measurable
  have happly := congrArg (fun μ : MeasureTheory.Measure (PhaseTorus d) => μ s) hmap
  change (MeasureTheory.Measure.map (phaseToTorus hq)
      (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq))) s =
    (phaseTorusMeasure d) s at happly
  rw [MeasureTheory.Measure.map_apply (phaseToTorus_continuous hq).measurable hs] at happly
  rw [MeasureTheory.Measure.restrict_apply hpre_meas] at happly
  simpa [Set.inter_comm] using happly

/-- The quotient map from a fundamental phase rectangle to the phase torus is
quasi-measure-preserving for the restricted Lebesgue measure. -/
theorem phaseToTorus_quasiMeasurePreserving_restrict {q : ℕ} (hq : 0 < q) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (phaseToTorus (d := d) hq)
      (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq))
      (phaseTorusMeasure d) := by
  refine ⟨(phaseToTorus_continuous hq).measurable, ?_⟩
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  rw [MeasureTheory.Measure.map_apply (phaseToTorus_continuous hq).measurable hs]
  have hpre_meas : MeasurableSet ((phaseToTorus (d := d) hq) ⁻¹' s) :=
    hs.preimage (phaseToTorus_continuous hq).measurable
  rw [MeasureTheory.Measure.restrict_apply hpre_meas]
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  have hS_lt_top : MeasureTheory.volume S < ⊤ := by
    have hint : MeasureTheory.IntegrableOn (fun _ : PhaseSpace d => (1 : ℂ)) S
        MeasureTheory.volume :=
      integrableOn_Q_prod_Qdual_of_continuous hq continuous_const
    have hfiniteIntegral := hint.2
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm] at hfiniteIntegral
    simpa [S] using hfiniteIntegral
  have hfint : MeasureTheory.Integrable
      (s.indicator (fun _ : PhaseTorus d => (1 : ℝ))) (phaseTorusMeasure d) := by
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hs
  have hInt := phaseToTorus_measurePreserving hq
    (s.indicator (fun _ : PhaseTorus d => (1 : ℝ))) hfint
  have hreal_s : (phaseTorusMeasure d).real s = 0 := by
    change ((phaseTorusMeasure d) s).toReal = 0
    simp [hzero]
  have hleftInt :
      ∫ z : PhaseTorus d, s.indicator (fun _ : PhaseTorus d => (1 : ℝ)) z
        ∂phaseTorusMeasure d = 0 := by
    have hbase := MeasureTheory.integral_indicator_one (μ := phaseTorusMeasure d) hs
    simpa [hreal_s] using hbase
  rw [hleftInt] at hInt
  have hind :
      (fun p : PhaseSpace d =>
        s.indicator (fun _ : PhaseTorus d => (1 : ℝ)) (phaseToTorus hq p)) =
        ((phaseToTorus (d := d) hq) ⁻¹' s).indicator
          (fun _ : PhaseSpace d => (1 : ℝ)) := by
    ext p
    by_cases hp : phaseToTorus hq p ∈ s
    · simp [Set.indicator_of_mem, hp]
    · simp [Set.indicator_of_notMem, hp]
  rw [hind] at hInt
  rw [MeasureTheory.setIntegral_indicator hpre_meas] at hInt
  rw [MeasureTheory.setIntegral_one_eq_measureReal] at hInt
  have hreal : MeasureTheory.volume.real (((phaseToTorus hq) ⁻¹' s) ∩ S) = 0 := by
    simpa [S, Set.inter_comm] using hInt.symm
  change (MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ S)).toReal = 0 at hreal
  have hfinite : MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ S) ≠ ∞ := by
    exact ne_of_lt ((MeasureTheory.measure_mono Set.inter_subset_right).trans_lt hS_lt_top)
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right hfinite

/-- The fundamental representative map from the phase torus to phase space is
quasi-measure-preserving with respect to Lebesgue measure. -/
theorem phaseRep_quasiMeasurePreserving_volume {q : ℕ} (hq : 0 < q) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (phaseRep (d := d) hq) (phaseTorusMeasure d) MeasureTheory.volume := by
  refine ⟨phaseRep_measurable hq, ?_⟩
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  rw [MeasureTheory.Measure.map_apply (phaseRep_measurable hq) hs]
  let T : Set (PhaseTorus d) := (phaseRep (d := d) hq) ⁻¹' s
  have hT_meas : MeasurableSet T := hs.preimage (phaseRep_measurable hq)
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  have hS_meas : MeasurableSet S := (measurableSet_Q hq).prod (measurableSet_Qdual hq)
  have hfint : MeasureTheory.Integrable
      (T.indicator (fun _ : PhaseTorus d => (1 : ℝ))) (phaseTorusMeasure d) := by
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hT_meas
  have hInt := phaseToTorus_measurePreserving hq
    (T.indicator (fun _ : PhaseTorus d => (1 : ℝ))) hfint
  have hrightIndicator :
      (fun p : PhaseSpace d =>
        T.indicator (fun _ : PhaseTorus d => (1 : ℝ)) (phaseToTorus hq p))
        =ᵐ[MeasureTheory.volume.restrict S]
        s.indicator (fun _ : PhaseSpace d => (1 : ℝ)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict hS_meas] with p hpS
    have hrep := phaseRep_phaseToTorus_eq_self_of_mem_fundamental hq hpS
    by_cases hp : p ∈ s
    · have hTp : phaseToTorus hq p ∈ T := by
        simpa [T, hrep] using hp
      simp [Set.indicator_of_mem, hp, hTp]
    · have hTp : phaseToTorus hq p ∉ T := by
        intro hmem
        exact hp (by simpa [T, hrep] using hmem)
      simp [Set.indicator_of_notMem, hp, hTp]
  have hleft :
      ∫ z : PhaseTorus d, T.indicator (fun _ : PhaseTorus d => (1 : ℝ)) z
        ∂phaseTorusMeasure d = (phaseTorusMeasure d).real T := by
    simpa using MeasureTheory.integral_indicator_one (μ := phaseTorusMeasure d) hT_meas
  have hright_zero :
      ∫ p in S, s.indicator (fun _ : PhaseSpace d => (1 : ℝ)) p ∂MeasureTheory.volume = 0 := by
    rw [MeasureTheory.setIntegral_indicator hs]
    rw [MeasureTheory.setIntegral_one_eq_measureReal]
    have hzero_inter : MeasureTheory.volume (S ∩ s) = 0 :=
      MeasureTheory.measure_mono_null Set.inter_subset_right hzero
    change (MeasureTheory.volume (S ∩ s)).toReal = 0
    simp [hzero_inter]
  rw [hleft] at hInt
  have hright_eq :
      ∫ p in S,
        T.indicator (fun _ : PhaseTorus d => (1 : ℝ)) (phaseToTorus hq p)
          ∂MeasureTheory.volume =
        ∫ p in S, s.indicator (fun _ : PhaseSpace d => (1 : ℝ)) p
          ∂MeasureTheory.volume := by
    exact MeasureTheory.integral_congr_ae hrightIndicator
  rw [hright_eq, hright_zero] at hInt
  have hreal : (phaseTorusMeasure d).real T = 0 := hInt
  change ((phaseTorusMeasure d) T).toReal = 0 at hreal
  have hfinite : (phaseTorusMeasure d) T ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ T))
      (MeasureTheory.measure_lt_top (phaseTorusMeasure d) Set.univ))
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right hfinite

/-- The fundamental representative map identifies torus measure with Lebesgue measure restricted
to the fundamental phase rectangle. -/
theorem phaseRep_preimage_measure_eq_inter_fundamental {q : ℕ} (hq : 0 < q)
    {s : Set (PhaseSpace d)} (hs : MeasurableSet s) :
    phaseTorusMeasure d ((phaseRep (d := d) hq) ⁻¹' s) =
      MeasureTheory.volume (s ∩ (Q hq ×ˢ Qdual hq)) := by
  let T : Set (PhaseTorus d) := (phaseRep (d := d) hq) ⁻¹' s
  have hT_meas : MeasurableSet T := hs.preimage (phaseRep_measurable hq)
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  have hS_meas : MeasurableSet S := (measurableSet_Q hq).prod (measurableSet_Qdual hq)
  have hS_lt_top : MeasureTheory.volume S < ⊤ := by
    have hint : MeasureTheory.IntegrableOn (fun _ : PhaseSpace d => (1 : ℂ)) S
        MeasureTheory.volume :=
      integrableOn_Q_prod_Qdual_of_continuous hq continuous_const
    have hfiniteIntegral := hint.2
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm] at hfiniteIntegral
    simpa [S] using hfiniteIntegral
  have hfint : MeasureTheory.Integrable
      (T.indicator (fun _ : PhaseTorus d => (1 : ℝ))) (phaseTorusMeasure d) := by
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hT_meas
  have hInt := phaseToTorus_measurePreserving hq
    (T.indicator (fun _ : PhaseTorus d => (1 : ℝ))) hfint
  have hrightIndicator :
      (fun p : PhaseSpace d =>
        T.indicator (fun _ : PhaseTorus d => (1 : ℝ)) (phaseToTorus hq p))
        =ᵐ[MeasureTheory.volume.restrict S]
        s.indicator (fun _ : PhaseSpace d => (1 : ℝ)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict hS_meas] with p hpS
    have hrep := phaseRep_phaseToTorus_eq_self_of_mem_fundamental hq hpS
    by_cases hp : p ∈ s
    · have hTp : phaseToTorus hq p ∈ T := by
        simpa [T, hrep] using hp
      simp [Set.indicator_of_mem, hp, hTp]
    · have hTp : phaseToTorus hq p ∉ T := by
        intro hmem
        exact hp (by simpa [T, hrep] using hmem)
      simp [Set.indicator_of_notMem, hp, hTp]
  have hleft :
      ∫ z : PhaseTorus d, T.indicator (fun _ : PhaseTorus d => (1 : ℝ)) z
        ∂phaseTorusMeasure d = (phaseTorusMeasure d T).toReal := by
    simpa [MeasureTheory.measureReal_def] using
      MeasureTheory.integral_indicator_one (μ := phaseTorusMeasure d) hT_meas
  have hright :
      ∫ p in S, s.indicator (fun _ : PhaseSpace d => (1 : ℝ)) p
          ∂MeasureTheory.volume =
        (MeasureTheory.volume (S ∩ s)).toReal := by
    rw [MeasureTheory.setIntegral_indicator hs]
    rw [MeasureTheory.setIntegral_one_eq_measureReal]
    simp [MeasureTheory.measureReal_def]
  have hright_eq :
      ∫ p in S,
        T.indicator (fun _ : PhaseTorus d => (1 : ℝ)) (phaseToTorus hq p)
          ∂MeasureTheory.volume =
        ∫ p in S, s.indicator (fun _ : PhaseSpace d => (1 : ℝ)) p
          ∂MeasureTheory.volume := by
    exact MeasureTheory.integral_congr_ae hrightIndicator
  rw [hleft, hright_eq, hright] at hInt
  have hreal :
      (phaseTorusMeasure d T).toReal =
        (MeasureTheory.volume (s ∩ S)).toReal := by
    simpa [S, Set.inter_comm] using hInt
  have hfinite_left : phaseTorusMeasure d T ≠ ∞ :=
    ne_of_lt (MeasureTheory.measure_lt_top (phaseTorusMeasure d) T)
  have hfinite_right : MeasureTheory.volume (s ∩ S) ≠ ∞ := by
    exact ne_of_lt ((MeasureTheory.measure_mono Set.inter_subset_right).trans_lt hS_lt_top)
  exact (ENNReal.toReal_eq_toReal_iff' hfinite_left hfinite_right).mp hreal

/-- If two phase-space representatives agree after pulling back by the fundamental representative
on the torus, then they agree a.e. on the fundamental rectangle itself. -/
theorem ae_eq_on_fundamental_of_phaseRep_ae_eq {q : ℕ} (hq : 0 < q)
    {F G : PhaseSpace d → ℂ}
    (h : (fun z : PhaseTorus d => F (phaseRep hq z))
        =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d => G (phaseRep hq z)) :
    F =ᵐ[MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)] G := by
  have hcomp := (phaseToTorus_quasiMeasurePreserving_restrict (d := d) hq).ae_eq h
  have hSmeas : MeasurableSet (Q (d := d) hq ×ˢ Qdual (d := d) hq) :=
    (measurableSet_Q hq).prod (measurableSet_Qdual hq)
  filter_upwards [hcomp, MeasureTheory.self_mem_ae_restrict hSmeas] with p hp hpS
  have hrep := phaseRep_phaseToTorus_eq_self_of_mem_fundamental hq hpS
  simpa [Function.comp_def, hrep] using hp

/-- The time fundamental rectangle is contained in the closure of its interior. -/
private theorem Q_subset_closure_interior {q : ℕ} (hq : 0 < q) :
    Q (d := d) hq ⊆ closure (interior (Q (d := d) hq)) := by
  let side : Fin d → Set ℝ :=
    fun i => if (i : ℕ) + 1 = d then Set.Ico (0 : ℝ) (q : ℝ) else Set.Ico (0 : ℝ) 1
  have hQ : Q (d := d) hq = Set.pi Set.univ side := by
    ext x
    constructor
    · intro hx i hi
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [side, Q, hlast] using hx i
      · simpa [side, Q, hlast] using hx i
    · intro hx i
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [side, Q, hlast] using hx i (by simp)
      · simpa [side, Q, hlast] using hx i (by simp)
  rw [hQ, interior_pi_set Set.finite_univ]
  intro x hx
  rw [mem_closure_pi]
  intro i hi
  by_cases hlast : (i : ℕ) + 1 = d
  · have hxi : x i ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
      simpa [side, hlast] using hx i hi
    simpa [side, hlast] using Ico_subset_closure_interior (0 : ℝ) (q : ℝ) hxi
  · have hxi : x i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [side, hlast] using hx i hi
    simpa [side, hlast] using Ico_subset_closure_interior (0 : ℝ) (1 : ℝ) hxi

/-- The frequency fundamental rectangle is contained in the closure of its interior. -/
private theorem Qdual_subset_closure_interior {q : ℕ} (hq : 0 < q) :
    Qdual (d := d) hq ⊆ closure (interior (Qdual (d := d) hq)) := by
  let side : Fin d → Set ℝ :=
    fun i => if (i : ℕ) + 1 = d then Set.Ico (0 : ℝ) ((q : ℝ)⁻¹)
      else Set.Ico (0 : ℝ) 1
  have hQ : Qdual (d := d) hq = Set.pi Set.univ side := by
    ext x
    constructor
    · intro hx i hi
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [side, Qdual, hlast] using hx i
      · simpa [side, Qdual, hlast] using hx i
    · intro hx i
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [side, Qdual, hlast] using hx i (by simp)
      · simpa [side, Qdual, hlast] using hx i (by simp)
  rw [hQ, interior_pi_set Set.finite_univ]
  intro x hx
  rw [mem_closure_pi]
  intro i hi
  by_cases hlast : (i : ℕ) + 1 = d
  · have hxi : x i ∈ Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) := by
      simpa [side, hlast] using hx i hi
    simpa [side, hlast] using Ico_subset_closure_interior (0 : ℝ) ((q : ℝ)⁻¹) hxi
  · have hxi : x i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [side, hlast] using hx i hi
    simpa [side, hlast] using Ico_subset_closure_interior (0 : ℝ) (1 : ℝ) hxi

/-- The phase fundamental rectangle is contained in the closure of its interior. -/
theorem fundamentalRectangle_subset_closure_interior {q : ℕ} (hq : 0 < q) :
    Q hq ×ˢ Qdual hq ⊆ closure (interior (Q hq ×ˢ Qdual hq : Set (PhaseSpace d))) := by
  rw [interior_prod_eq, closure_prod_eq]
  exact Set.prod_mono (Q_subset_closure_interior hq) (Qdual_subset_closure_interior hq)

/-- Continuous phase-space representatives that agree a.e. after the fundamental torus pullback
agree pointwise on the fundamental rectangle. -/
theorem continuous_eqOn_fundamental_of_phaseRep_ae_eq {q : ℕ} (hq : 0 < q)
    {F G : PhaseSpace d → ℂ} (hF : Continuous F) (hG : Continuous G)
    (h : (fun z : PhaseTorus d => F (phaseRep hq z))
        =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d => G (phaseRep hq z)) :
    Set.EqOn F G (Q hq ×ˢ Qdual hq) := by
  exact MeasureTheory.Measure.eqOn_of_ae_eq
    (ae_eq_on_fundamental_of_phaseRep_ae_eq hq h)
    hF.continuousOn hG.continuousOn
    (fundamentalRectangle_subset_closure_interior hq)

/-- An invertible coordinate map followed by a subtraction is quasi-measure-preserving for
Lebesgue measure. -/
theorem continuousLinearEquiv_sub_const_quasiMeasurePreserving
    (A : RealCoord d ≃L[ℝ] RealCoord d) (c : RealCoord d) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun x : RealCoord d => A x - c) MeasureTheory.volume MeasureTheory.volume := by
  have hA :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => A x) MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨A.continuous.measurable, ?_⟩
    rw [continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A]
    exact MeasureTheory.Measure.smul_absolutelyContinuous
  have hsub :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => x - c) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c).quasiMeasurePreserving
  exact hsub.comp hA

/-- An invertible coordinate map followed by an addition is quasi-measure-preserving for
Lebesgue measure. -/
theorem continuousLinearEquiv_add_const_quasiMeasurePreserving
    (A : RealCoord d ≃L[ℝ] RealCoord d) (c : RealCoord d) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun x : RealCoord d => A x + c) MeasureTheory.volume MeasureTheory.volume := by
  have hA :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => A x) MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨A.continuous.measurable, ?_⟩
    rw [continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A]
    exact MeasureTheory.Measure.smul_absolutelyContinuous
  have hadd :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => x + c) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume c).quasiMeasurePreserving
  exact hadd.comp hA

/-- Exact Lebesgue scaling for an invertible coordinate map followed by subtraction. -/
theorem continuousLinearEquiv_sub_const_map_volume_eq_ofReal_inv_smul_volume
    (A : RealCoord d ≃L[ℝ] RealCoord d) (c : RealCoord d) :
    MeasureTheory.Measure.map (fun x : RealCoord d => A x - c) MeasureTheory.volume =
      ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) • MeasureTheory.volume := by
  have hsub : MeasureTheory.MeasurePreserving
      (fun x : RealCoord d => x - c) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c
  calc
    MeasureTheory.Measure.map (fun x : RealCoord d => A x - c) MeasureTheory.volume =
        MeasureTheory.Measure.map (fun x : RealCoord d => x - c)
          (MeasureTheory.Measure.map A MeasureTheory.volume) := by
      rw [MeasureTheory.Measure.map_map]
      · rfl
      · exact (continuous_id.sub continuous_const).measurable
      · exact A.continuous.measurable
    _ = MeasureTheory.Measure.map (fun x : RealCoord d => x - c)
        (ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) •
          MeasureTheory.volume) := by
      rw [continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume]
    _ = ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) •
        MeasureTheory.volume := by
      rw [MeasureTheory.Measure.map_smul]
      rw [hsub.map_eq]

/-- Exact Lebesgue scaling for an invertible coordinate map followed by addition. -/
theorem continuousLinearEquiv_add_const_map_volume_eq_ofReal_inv_smul_volume
    (A : RealCoord d ≃L[ℝ] RealCoord d) (c : RealCoord d) :
    MeasureTheory.Measure.map (fun x : RealCoord d => A x + c) MeasureTheory.volume =
      ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) • MeasureTheory.volume := by
  have hadd : MeasureTheory.MeasurePreserving
      (fun x : RealCoord d => x + c) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_right MeasureTheory.volume c
  calc
    MeasureTheory.Measure.map (fun x : RealCoord d => A x + c) MeasureTheory.volume =
        MeasureTheory.Measure.map (fun x : RealCoord d => x + c)
          (MeasureTheory.Measure.map A MeasureTheory.volume) := by
      rw [MeasureTheory.Measure.map_map]
      · rfl
      · exact (continuous_id.add continuous_const).measurable
      · exact A.continuous.measurable
    _ = MeasureTheory.Measure.map (fun x : RealCoord d => x + c)
        (ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) •
          MeasureTheory.volume) := by
      rw [continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume]
    _ = ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) •
        MeasureTheory.volume := by
      rw [MeasureTheory.Measure.map_smul]
      rw [hadd.map_eq]

/-- The Euclidean affine phase-space map appearing in each rational finite-coset summand is
quasi-measure-preserving for Lebesgue measure. -/
theorem rationalSummandAffine_quasiMeasurePreserving
    (A : RealCoord d ≃L[ℝ] RealCoord d) (r : Fin d → ℤ) (η : RealCoord d) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun p : PhaseSpace d =>
        (A p.1 - A (intVec r), standardTransposeContinuousLinearEquiv A.symm p.2 + η))
      MeasureTheory.volume MeasureTheory.volume := by
  have htime := continuousLinearEquiv_sub_const_quasiMeasurePreserving
    (d := d) A (A (intVec r))
  have hfreq := continuousLinearEquiv_add_const_quasiMeasurePreserving
    (d := d) (standardTransposeContinuousLinearEquiv A.symm) η
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap htime hfreq
  simpa [MeasureTheory.Measure.volume_eq_prod, Prod.map_map] using hprod

/-- Exact finite Lebesgue scaling for the Euclidean affine phase-space map appearing in each
rational finite-coset summand. -/
theorem rationalSummandAffine_map_volume_eq_smul
    (A : RealCoord d ≃L[ℝ] RealCoord d) (r : Fin d → ℤ) (η : RealCoord d) :
    let B : RealCoord d ≃L[ℝ] RealCoord d := standardTransposeContinuousLinearEquiv A.symm
    let C : ℝ≥0∞ :=
      ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) *
        ENNReal.ofReal ((abs (LinearMap.det B.toLinearMap))⁻¹)
    MeasureTheory.Measure.map
        (fun p : PhaseSpace d => (A p.1 - A (intVec r), B p.2 + η))
        MeasureTheory.volume =
      C • MeasureTheory.volume := by
  let B : RealCoord d ≃L[ℝ] RealCoord d := standardTransposeContinuousLinearEquiv A.symm
  let f : RealCoord d → RealCoord d := fun x => A x - A (intVec r)
  let g : RealCoord d → RealCoord d := fun x => B x + η
  let ctime : ℝ≥0∞ := ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹)
  let cfreq : ℝ≥0∞ := ENNReal.ofReal ((abs (LinearMap.det B.toLinearMap))⁻¹)
  have hf_meas : Measurable f := (A.continuous.sub continuous_const).measurable
  have hg_meas : Measurable g := (B.continuous.add continuous_const).measurable
  have htime : MeasureTheory.Measure.map f MeasureTheory.volume =
      ctime • MeasureTheory.volume := by
    simpa [f, ctime] using
      continuousLinearEquiv_sub_const_map_volume_eq_ofReal_inv_smul_volume
        (d := d) A (A (intVec r))
  have hfreq : MeasureTheory.Measure.map g MeasureTheory.volume =
      cfreq • MeasureTheory.volume := by
    simpa [g, B, cfreq] using
      continuousLinearEquiv_add_const_map_volume_eq_ofReal_inv_smul_volume
        (d := d) B η
  change MeasureTheory.Measure.map (Prod.map f g) MeasureTheory.volume =
    (ctime * cfreq) • MeasureTheory.volume
  calc
    MeasureTheory.Measure.map (Prod.map f g) MeasureTheory.volume =
        MeasureTheory.Measure.map (Prod.map f g)
          (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [MeasureTheory.Measure.volume_eq_prod]
    _ = (MeasureTheory.Measure.map f MeasureTheory.volume).prod
        (MeasureTheory.Measure.map g MeasureTheory.volume) := by
      rw [← MeasureTheory.Measure.map_prod_map MeasureTheory.volume MeasureTheory.volume
        hf_meas hg_meas]
    _ = (ctime • MeasureTheory.volume).prod (cfreq • MeasureTheory.volume) := by
      rw [htime, hfreq]
    _ = (ctime * cfreq) • (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [MeasureTheory.Measure.prod_smul_left, MeasureTheory.Measure.prod_smul_right]
      rw [smul_smul]
    _ = (ctime * cfreq) • MeasureTheory.volume := by
      rw [MeasureTheory.Measure.volume_eq_prod]

/-- Finite measure-domination for the preimage under one Euclidean affine rational summand. -/
theorem rationalSummandAffine_preimage_measure_le_smul
    (A : RealCoord d ≃L[ℝ] RealCoord d) (r : Fin d → ℤ) (η : RealCoord d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {t : Set (PhaseSpace d)}, MeasurableSet t →
        MeasureTheory.volume
            ((fun p : PhaseSpace d =>
              (A p.1 - A (intVec r), standardTransposeContinuousLinearEquiv A.symm p.2 + η))
              ⁻¹' t) ≤
          C * MeasureTheory.volume t := by
  let B : RealCoord d ≃L[ℝ] RealCoord d := standardTransposeContinuousLinearEquiv A.symm
  let C : ℝ≥0∞ :=
    ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) *
      ENNReal.ofReal ((abs (LinearMap.det B.toLinearMap))⁻¹)
  have hC_ne_top : C ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ ?_ <;> simp
  refine ⟨C, hC_ne_top, ?_⟩
  intro t ht
  let φ : PhaseSpace d → PhaseSpace d := fun p => (A p.1 - A (intVec r), B p.2 + η)
  have hφ_meas : Measurable φ :=
    (A.continuous.comp continuous_fst |>.sub continuous_const).prodMk
      ((B.continuous.comp continuous_snd).add continuous_const) |>.measurable
  have hmap := rationalSummandAffine_map_volume_eq_smul (d := d) A r η
  change MeasureTheory.volume (φ ⁻¹' t) ≤ C * MeasureTheory.volume t
  calc
    MeasureTheory.volume (φ ⁻¹' t) =
        MeasureTheory.Measure.map φ MeasureTheory.volume t := by
      rw [MeasureTheory.Measure.map_apply hφ_meas ht]
    _ = (C • MeasureTheory.volume) t := by
      simpa [φ, B, C] using congrArg (fun μ : MeasureTheory.Measure (PhaseSpace d) => μ t) hmap
    _ ≤ C * MeasureTheory.volume t := by
      rw [MeasureTheory.Measure.smul_apply]
      simp [smul_eq_mul]

/-- Translation on concrete phase space is quasi-measure-preserving for Lebesgue measure. -/
theorem phaseSpace_add_const_quasiMeasurePreserving (c : PhaseSpace d) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun p : PhaseSpace d => p + c) MeasureTheory.volume MeasureTheory.volume := by
  have htime :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => x + c.1) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume c.1).quasiMeasurePreserving
  have hfreq :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => x + c.2) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume c.2).quasiMeasurePreserving
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap htime hfreq
  simpa [MeasureTheory.Measure.volume_eq_prod, Prod.map_map, Prod.add_def] using hprod

/-- Subtraction on concrete phase space is quasi-measure-preserving for Lebesgue measure. -/
theorem phaseSpace_sub_const_quasiMeasurePreserving (c : PhaseSpace d) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun p : PhaseSpace d => p - c) MeasureTheory.volume MeasureTheory.volume := by
  have htime :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => x - c.1) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c.1).quasiMeasurePreserving
  have hfreq :
      MeasureTheory.Measure.QuasiMeasurePreserving
        (fun x : RealCoord d => x - c.2) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c.2).quasiMeasurePreserving
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap htime hfreq
  simpa [MeasureTheory.Measure.volume_eq_prod, Prod.map_map, Prod.sub_def] using hprod

/-- Translation by a fixed phase-space vector preserves Lebesgue measure on concrete phase
space. -/
theorem phaseSpace_sub_const_measurePreserving (c : PhaseSpace d) :
    MeasureTheory.MeasurePreserving
      (fun p : PhaseSpace d => p - c) MeasureTheory.volume MeasureTheory.volume := by
  have htime :
      MeasureTheory.MeasurePreserving
        (fun x : RealCoord d => x - c.1) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c.1
  have hfreq :
      MeasureTheory.MeasurePreserving
        (fun x : RealCoord d => x - c.2) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c.2
  have hprod := htime.prod hfreq
  simpa [MeasureTheory.Measure.volume_eq_prod, Prod.map_map, Prod.sub_def] using hprod

/-- Standard integer phase-space shifts do not change the `q = 1` torus point. -/
theorem phaseToTorus_one_sub_intVec_eq (n m : Fin d → ℤ) (p : PhaseSpace d) :
    let hq : 0 < (1 : ℕ) := by norm_num
    phaseToTorus hq p = phaseToTorus hq (p - (intVec n, intVec m)) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let v : PhaseSpace d := (intVec n, intVec m)
  have hp_eq :
      p = ((p - v).1 + intVec n, (p - v).2 + intVec m) := by
    ext i <;> simp [v]
  calc
    phaseToTorus hq p =
        phaseToTorus hq ((p - v).1 + intVec n, (p - v).2 + intVec m) := by
          exact congrArg (phaseToTorus hq) hp_eq
    _ = phaseToTorus hq ((p - v).1 + intVec n, (p - v).2) := by
          simpa using
            phaseToTorus_shift_freq (d := d) hq m
              (((p - v).1 + intVec n, (p - v).2) : PhaseSpace d)
    _ = phaseToTorus hq (p - v) := by
          simpa using phaseToTorus_shift_time (d := d) hq n (p - v)

/-- A torus set has the same preimage measure on every standard integer translate of the
fundamental phase rectangle. -/
theorem phaseToTorus_preimage_measure_on_int_shifted_fundamental_one_eq
    {s : Set (PhaseTorus d)} (hs : MeasurableSet s) (n m : Fin d → ℤ) :
    let hq : 0 < (1 : ℕ) := by norm_num
    let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
    let v : PhaseSpace d := (intVec n, intVec m)
    MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ {p : PhaseSpace d | p - v ∈ S}) =
      phaseTorusMeasure d s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  let v : PhaseSpace d := (intVec n, intVec m)
  have htarget_meas :
      MeasurableSet (((phaseToTorus hq) ⁻¹' s) ∩ S) := by
    exact (hs.preimage (phaseToTorus_continuous hq).measurable).inter
      ((measurableSet_Q hq).prod (measurableSet_Qdual hq))
  have hset :
      (((phaseToTorus hq) ⁻¹' s) ∩ {p : PhaseSpace d | p - v ∈ S}) =
        (fun p : PhaseSpace d => p - v) ⁻¹' (((phaseToTorus hq) ⁻¹' s) ∩ S) := by
    ext p
    have htor := phaseToTorus_one_sub_intVec_eq (d := d) n m p
    constructor
    · rintro ⟨hp_s, hpS⟩
      exact ⟨by simpa [htor] using hp_s, hpS⟩
    · rintro ⟨hp_s, hpS⟩
      exact ⟨by simpa [htor] using hp_s, hpS⟩
  change MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩
      {p : PhaseSpace d | p - v ∈ S}) = phaseTorusMeasure d s
  rw [hset]
  rw [(phaseSpace_sub_const_measurePreserving (d := d) v).measure_preimage
    htarget_meas.nullMeasurableSet]
  exact phaseToTorus_preimage_measure_fundamental_eq (d := d) hq hs

/-- A torus-null set has null preimage on any standard integer translate of the fundamental
phase rectangle. -/
theorem phaseToTorus_preimage_null_on_int_shifted_fundamental_one
    {s : Set (PhaseTorus d)} (hs : MeasurableSet s) (hzero : phaseTorusMeasure d s = 0)
    (n m : Fin d → ℤ) :
    let hq : 0 < (1 : ℕ) := by norm_num
    let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
    let v : PhaseSpace d := (intVec n, intVec m)
    MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ {p : PhaseSpace d | p - v ∈ S}) = 0 := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  let v : PhaseSpace d := (intVec n, intVec m)
  have hpre_meas : MeasurableSet ((phaseToTorus (d := d) hq) ⁻¹' s) :=
    hs.preimage (phaseToTorus_continuous hq).measurable
  have hrect_zero :
      MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ S) = 0 := by
    have hrestrict :=
      (phaseToTorus_quasiMeasurePreserving_restrict (d := d) hq).preimage_null hzero
    rw [MeasureTheory.Measure.restrict_apply hpre_meas] at hrestrict
    simpa [S, Set.inter_comm] using hrestrict
  have htranslate_zero :
      MeasureTheory.volume
        ((fun p : PhaseSpace d => p - v) ⁻¹' (((phaseToTorus hq) ⁻¹' s) ∩ S)) = 0 :=
    (phaseSpace_sub_const_quasiMeasurePreserving (d := d) v).preimage_null hrect_zero
  refine MeasureTheory.measure_mono_null ?_ htranslate_zero
  intro p hp
  rcases hp with ⟨hp_s, hpS⟩
  constructor
  · have hp_eq :
        p = ((p - v).1 + intVec n, (p - v).2 + intVec m) := by
      ext i <;> simp [v]
    have htor : phaseToTorus hq p = phaseToTorus hq (p - v) := by
      calc
        phaseToTorus hq p =
            phaseToTorus hq ((p - v).1 + intVec n, (p - v).2 + intVec m) := by
              exact congrArg (phaseToTorus hq) hp_eq
        _ = phaseToTorus hq ((p - v).1 + intVec n, (p - v).2) := by
              simpa using
                phaseToTorus_shift_freq (d := d) hq m
                  (((p - v).1 + intVec n, (p - v).2) : PhaseSpace d)
        _ = phaseToTorus hq (p - v) := by
              simpa using phaseToTorus_shift_time (d := d) hq n (p - v)
    simpa [htor] using hp_s
  · exact hpS

/-- A torus-null set has null preimage inside any set covered by finitely many standard integer
translates of the fundamental phase rectangle. -/
theorem phaseToTorus_preimage_null_on_finite_int_shift_cover_one
    {s : Set (PhaseTorus d)} {K : Set (PhaseSpace d)}
    (hs : MeasurableSet s) (hzero : phaseTorusMeasure d s = 0)
    (R : Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hcover :
      let hq : 0 < (1 : ℕ) := by norm_num
      let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
      K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
        if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
        else ∅) :
    let hq : 0 < (1 : ℕ) := by norm_num
    MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ K) = 0 := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  let E : ((Fin d → ℤ) × (Fin d → ℤ)) → Set (PhaseSpace d) := fun nm =>
    ((phaseToTorus hq) ⁻¹' s) ∩
      {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
  have hU_zero : MeasureTheory.volume (⋃ nm, if nm ∈ R then E nm else ∅) = 0 := by
    apply MeasureTheory.measure_iUnion_null
    intro nm
    by_cases hmem : nm ∈ R
    · have hnm :=
        phaseToTorus_preimage_null_on_int_shifted_fundamental_one
          (d := d) hs hzero nm.1 nm.2
      simpa [E, S, hmem] using hnm
    · simp [hmem]
  refine MeasureTheory.measure_mono_null ?_ hU_zero
  intro p hp
  rcases hp with ⟨hp_s, hpK⟩
  have hp_cover := hcover hpK
  simp only [Set.mem_iUnion] at hp_cover
  simp only [Set.mem_iUnion]
  rcases hp_cover with ⟨nm, hp_nm⟩
  by_cases hmem : nm ∈ R
  · refine ⟨nm, ?_⟩
    have hp_shift : p - (intVec nm.1, intVec nm.2) ∈ S := by
      simpa [hmem, S] using hp_nm
    simp [hmem, E, hp_s, hp_shift]
  · simp [hmem] at hp_nm

/-- Quantitative finite-cover form of
`phaseToTorus_preimage_null_on_finite_int_shift_cover_one`: if `K` is covered by `R.card`
standard integer translates of the fundamental phase rectangle, then the preimage of a measurable
torus set inside `K` has measure at most `R.card` times the torus measure of the set. -/
theorem phaseToTorus_preimage_measure_on_finite_int_shift_cover_one_le
    {s : Set (PhaseTorus d)} {K : Set (PhaseSpace d)}
    (hs : MeasurableSet s)
    (R : Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hcover :
      let hq : 0 < (1 : ℕ) := by norm_num
      let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
      K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
        if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
        else ∅) :
    let hq : 0 < (1 : ℕ) := by norm_num
    MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ K) ≤
      (R.card : ℝ≥0∞) * phaseTorusMeasure d s := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  let E : ((Fin d → ℤ) × (Fin d → ℤ)) → Set (PhaseSpace d) := fun nm =>
    ((phaseToTorus hq) ⁻¹' s) ∩
      {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
  have hsubset :
      (((phaseToTorus hq) ⁻¹' s) ∩ K) ⊆ ⋃ nm ∈ R, E nm := by
    intro p hp
    rcases hp with ⟨hp_s, hpK⟩
    have hp_cover := hcover hpK
    simp only [Set.mem_iUnion] at hp_cover
    rcases hp_cover with ⟨nm, hp_nm⟩
    by_cases hmem : nm ∈ R
    · refine Set.mem_iUnion.mpr ⟨nm, ?_⟩
      refine Set.mem_iUnion.mpr ⟨hmem, ?_⟩
      have hp_shift : p - (intVec nm.1, intVec nm.2) ∈ S := by
        simpa [hmem, S] using hp_nm
      exact ⟨hp_s, hp_shift⟩
    · simp [hmem] at hp_nm
  change MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ K) ≤
    (R.card : ℝ≥0∞) * phaseTorusMeasure d s
  calc
    MeasureTheory.volume (((phaseToTorus hq) ⁻¹' s) ∩ K) ≤
        MeasureTheory.volume (⋃ nm ∈ R, E nm) :=
      MeasureTheory.measure_mono hsubset
    _ ≤ ∑ nm ∈ R, MeasureTheory.volume (E nm) :=
      MeasureTheory.measure_biUnion_finset_le R E
    _ = ∑ nm ∈ R, phaseTorusMeasure d s := by
      refine Finset.sum_congr rfl ?_
      intro nm hnm
      simpa [E, S] using
        phaseToTorus_preimage_measure_on_int_shifted_fundamental_one_eq
          (d := d) hs nm.1 nm.2
    _ = (R.card : ℝ≥0∞) * phaseTorusMeasure d s := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul]

/-- A coordinatewise bounded set in phase space is covered by finitely many standard integer
translates of the standard fundamental rectangle. -/
theorem exists_finite_int_shift_cover_of_coord_bounds_one
    {K : Set (PhaseSpace d)} {L U : ℤ}
    (hK : ∀ p ∈ K, ∀ i : Fin d,
      (L : ℝ) ≤ p.1 i ∧ p.1 i < (U : ℝ) + 1 ∧
      (L : ℝ) ≤ p.2 i ∧ p.2 i < (U : ℝ) + 1) :
    ∃ R : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
      let hq : 0 < (1 : ℕ) := by norm_num
      let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
      K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
        if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
        else ∅ := by
  classical
  let B : Set (Fin d → ℤ) := {n | ∀ i : Fin d, L ≤ n i ∧ n i ≤ U}
  have hB_finite : B.Finite := by
    simpa [B, Set.mem_Icc] using
      (Set.Finite.pi' (t := fun _ : Fin d => Set.Icc L U)
        (fun _ => Set.finite_Icc L U))
  let Bfin : Finset (Fin d → ℤ) := hB_finite.toFinset
  let R : Finset ((Fin d → ℤ) × (Fin d → ℤ)) := Bfin.product Bfin
  refine ⟨R, ?_⟩
  let hq : 0 < (1 : ℕ) := by norm_num
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  change K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
    if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S} else ∅
  intro p hpK
  let n : Fin d → ℤ := fun i => ⌊p.1 i⌋
  let m : Fin d → ℤ := fun i => ⌊p.2 i⌋
  have hnB : n ∈ B := by
    intro i
    have hi := hK p hpK i
    exact ⟨Int.le_floor.mpr hi.1, Int.floor_le_iff.mpr hi.2.1⟩
  have hmB : m ∈ B := by
    intro i
    have hi := hK p hpK i
    exact ⟨Int.le_floor.mpr hi.2.2.1, Int.floor_le_iff.mpr hi.2.2.2⟩
  have hnR : (n, m) ∈ R := by
    simp [R, Bfin, hnB, hmB]
  have hpS : p - (intVec n, intVec m) ∈ S := by
    constructor
    · intro i
      have hfract : p.1 i - (⌊p.1 i⌋ : ℤ) = Int.fract (p.1 i) :=
        Int.self_sub_floor (p.1 i)
      have h0 : 0 ≤ p.1 i - (⌊p.1 i⌋ : ℤ) := by
        simp [hfract, Int.fract_nonneg]
      have h1 : p.1 i - (⌊p.1 i⌋ : ℤ) < 1 := by
        simpa [hfract] using Int.fract_lt_one (p.1 i)
      have hIco : p.1 i - (⌊p.1 i⌋ : ℤ) ∈ Set.Ico (0 : ℝ) 1 := ⟨h0, h1⟩
      simpa [S, Q, hq, intVec, n] using hIco
    · intro i
      have hfract : p.2 i - (⌊p.2 i⌋ : ℤ) = Int.fract (p.2 i) :=
        Int.self_sub_floor (p.2 i)
      have h0 : 0 ≤ p.2 i - (⌊p.2 i⌋ : ℤ) := by
        simp [hfract, Int.fract_nonneg]
      have h1 : p.2 i - (⌊p.2 i⌋ : ℤ) < 1 := by
        simpa [hfract] using Int.fract_lt_one (p.2 i)
      have hIco : p.2 i - (⌊p.2 i⌋ : ℤ) ∈ Set.Ico (0 : ℝ) 1 := ⟨h0, h1⟩
      simpa [S, Qdual, hq, intVec, m] using hIco
  simp only [Set.mem_iUnion]
  refine ⟨(n, m), ?_⟩
  simp [hnR, hpS]

/-- A coordinate of a phase-space time vector is bounded by the whole phase-space norm. -/
private theorem phaseSpace_time_abs_apply_le_norm (p : PhaseSpace d) (i : Fin d) :
    |p.1 i| ≤ ‖p‖ := by
  have hcoord : |p.1 i| ≤ ‖p.1‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm p.1 i)
  exact hcoord.trans (norm_fst_le p)

/-- A coordinate of a phase-space frequency vector is bounded by the whole phase-space norm. -/
private theorem phaseSpace_freq_abs_apply_le_norm (p : PhaseSpace d) (i : Fin d) :
    |p.2 i| ≤ ‖p‖ := by
  have hcoord : |p.2 i| ≤ ‖p.2‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm p.2 i)
  exact hcoord.trans (norm_snd_le p)

/-- A norm-bounded set in phase space is covered by finitely many standard integer translates of
the standard fundamental rectangle. -/
theorem exists_finite_int_shift_cover_of_norm_bound_one
    {K : Set (PhaseSpace d)} {B : ℝ}
    (hK : ∀ p ∈ K, ‖p‖ ≤ B) :
    ∃ R : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
      let hq : 0 < (1 : ℕ) := by norm_num
      let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
      K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
        if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
        else ∅ := by
  classical
  let M : ℤ := ⌈B⌉
  refine exists_finite_int_shift_cover_of_coord_bounds_one
    (K := K) (L := -M) (U := M) ?_
  intro p hpK i
  have htime_abs : |p.1 i| ≤ B := (phaseSpace_time_abs_apply_le_norm p i).trans (hK p hpK)
  have hfreq_abs : |p.2 i| ≤ B := (phaseSpace_freq_abs_apply_le_norm p i).trans (hK p hpK)
  have hBceil : B ≤ (M : ℝ) := by
    simpa [M] using (Int.le_ceil B)
  have hMlt : (M : ℝ) < (M : ℝ) + 1 := by linarith
  have htime_low : ((-M : ℤ) : ℝ) ≤ p.1 i := by
    have hlow : -B ≤ p.1 i := (abs_le.mp htime_abs).1
    have hM : ((-M : ℤ) : ℝ) ≤ -B := by
      simpa using (neg_le_neg hBceil)
    exact hM.trans hlow
  have htime_high : p.1 i < (M : ℝ) + 1 := by
    have hhigh : p.1 i ≤ B := (abs_le.mp htime_abs).2
    exact hhigh.trans hBceil |>.trans_lt hMlt
  have hfreq_low : ((-M : ℤ) : ℝ) ≤ p.2 i := by
    have hlow : -B ≤ p.2 i := (abs_le.mp hfreq_abs).1
    have hM : ((-M : ℤ) : ℝ) ≤ -B := by
      simpa using (neg_le_neg hBceil)
    exact hM.trans hlow
  have hfreq_high : p.2 i < (M : ℝ) + 1 := by
    have hhigh : p.2 i ≤ B := (abs_le.mp hfreq_abs).2
    exact hhigh.trans hBceil |>.trans_lt hMlt
  exact ⟨htime_low, htime_high, hfreq_low, hfreq_high⟩

/-- The affine image of the closed standard phase cube that occurs in one rational finite-coset
summand is covered by finitely many standard integer translates of the standard fundamental
rectangle. -/
theorem exists_finite_int_shift_cover_rationalSummandAffine_standardClosedPhaseCube
    (A : RealCoord d ≃L[ℝ] RealCoord d) (r : Fin d → ℤ) (η : RealCoord d) :
    ∃ R : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
      let hq : 0 < (1 : ℕ) := by norm_num
      let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
      ((fun p : PhaseSpace d =>
        (A p.1 - A (intVec r), standardTransposeContinuousLinearEquiv A.symm p.2 + η)) ''
          standardClosedPhaseCube d) ⊆
        ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
          if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
          else ∅ := by
  classical
  let φ : PhaseSpace d → PhaseSpace d := fun p =>
    (A p.1 - A (intVec r), standardTransposeContinuousLinearEquiv A.symm p.2 + η)
  have hφ_cont : Continuous φ :=
    Continuous.prodMk
      ((A.continuous.comp continuous_fst).sub continuous_const)
      (((standardTransposeContinuousLinearEquiv A.symm).continuous.comp continuous_snd).add
        continuous_const)
  have hcompact : IsCompact (φ '' standardClosedPhaseCube d) :=
    (isCompact_standardClosedPhaseCube (d := d)).image hφ_cont
  rcases hcompact.isBounded.exists_norm_le with ⟨B, hB⟩
  have hcover := exists_finite_int_shift_cover_of_norm_bound_one
    (K := φ '' standardClosedPhaseCube d) hB
  simpa [φ] using hcover

/-- The torus-valued map obtained by choosing the standard representative, applying one rational
finite-coset affine summand, and descending again to the torus is quasi-measure-preserving. -/
theorem rationalSummandTorusMap_quasiMeasurePreserving
    (A : RealCoord d ≃L[ℝ] RealCoord d) (r : Fin d → ℤ) (η : RealCoord d) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun z : PhaseTorus d =>
        let hq : 0 < (1 : ℕ) := by norm_num
        phaseToTorus hq
          (A (phaseRep hq z).1 - A (intVec r),
            standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 + η))
      (phaseTorusMeasure d) (phaseTorusMeasure d) := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  let φ : PhaseSpace d → PhaseSpace d := fun p =>
    (A p.1 - A (intVec r), standardTransposeContinuousLinearEquiv A.symm p.2 + η)
  let T : PhaseTorus d → PhaseTorus d := fun z => phaseToTorus hq (φ (phaseRep hq z))
  change MeasureTheory.Measure.QuasiMeasurePreserving T
    (phaseTorusMeasure d) (phaseTorusMeasure d)
  have hφ_cont : Continuous φ :=
    Continuous.prodMk
      ((A.continuous.comp continuous_fst).sub continuous_const)
      (((standardTransposeContinuousLinearEquiv A.symm).continuous.comp continuous_snd).add
        continuous_const)
  have hT_meas : Measurable T :=
    (phaseToTorus_continuous hq).measurable.comp
      (hφ_cont.measurable.comp (phaseRep_measurable hq))
  refine ⟨hT_meas, ?_⟩
  intro s hs_zero
  rcases MeasureTheory.exists_measurable_superset_of_null hs_zero with
    ⟨t, hst, ht_meas, ht_zero⟩
  have hT_t_zero : phaseTorusMeasure d (T ⁻¹' t) = 0 := by
    let K : Set (PhaseSpace d) := φ '' standardClosedPhaseCube d
    obtain ⟨R, hcover⟩ :=
      exists_finite_int_shift_cover_rationalSummandAffine_standardClosedPhaseCube A r η
    have hcoverK :
        let hq : 0 < (1 : ℕ) := by norm_num
        let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
        K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
          if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
          else ∅ := by
      simpa [K, φ] using hcover
    have hK_zero :
        MeasureTheory.volume (((phaseToTorus hq) ⁻¹' t) ∩ K) = 0 := by
      exact phaseToTorus_preimage_null_on_finite_int_shift_cover_one
        (d := d) ht_meas ht_zero R hcoverK
    have hφ_zero :
        MeasureTheory.volume
          (φ ⁻¹' (((phaseToTorus hq) ⁻¹' t) ∩ K)) = 0 := by
      simpa [φ] using
        (rationalSummandAffine_quasiMeasurePreserving (d := d) A r η).preimage_null hK_zero
    have hrep_zero :
        phaseTorusMeasure d
          ((phaseRep hq) ⁻¹' (φ ⁻¹' (((phaseToTorus hq) ⁻¹' t) ∩ K))) = 0 :=
      (phaseRep_quasiMeasurePreserving_volume (d := d) hq).preimage_null hφ_zero
    refine MeasureTheory.measure_mono_null ?_ hrep_zero
    intro z hz
    change φ (phaseRep hq z) ∈ ((phaseToTorus hq) ⁻¹' t) ∩ K
    constructor
    · exact hz
    · exact ⟨phaseRep hq z, phaseRep_one_mem_standardClosedPhaseCube z, rfl⟩
  have hmap_t_zero : MeasureTheory.Measure.map T (phaseTorusMeasure d) t = 0 := by
    rw [MeasureTheory.Measure.map_apply hT_meas ht_meas]
    exact hT_t_zero
  exact MeasureTheory.measure_mono_null hst hmap_t_zero

/-- Quantitative measure-domination for one torus-valued rational finite-coset summand. -/
theorem rationalSummandTorusMap_map_le_smul
    (A : RealCoord d ≃L[ℝ] RealCoord d) (r : Fin d → ℤ) (η : RealCoord d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      MeasureTheory.Measure.map
        (fun z : PhaseTorus d =>
          let hq : 0 < (1 : ℕ) := by norm_num
          phaseToTorus hq
            (A (phaseRep hq z).1 - A (intVec r),
              standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 + η))
        (phaseTorusMeasure d) ≤ C • phaseTorusMeasure d := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  let B : RealCoord d ≃L[ℝ] RealCoord d := standardTransposeContinuousLinearEquiv A.symm
  let φ : PhaseSpace d → PhaseSpace d := fun p => (A p.1 - A (intVec r), B p.2 + η)
  let T : PhaseTorus d → PhaseTorus d := fun z => phaseToTorus hq (φ (phaseRep hq z))
  have hφ_cont : Continuous φ :=
    Continuous.prodMk
      ((A.continuous.comp continuous_fst).sub continuous_const)
      ((B.continuous.comp continuous_snd).add continuous_const)
  have hT_meas : Measurable T :=
    (phaseToTorus_continuous hq).measurable.comp
      (hφ_cont.measurable.comp (phaseRep_measurable hq))
  let K : Set (PhaseSpace d) := φ '' standardClosedPhaseCube d
  have hK_compact : IsCompact K :=
    (isCompact_standardClosedPhaseCube (d := d)).image hφ_cont
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  obtain ⟨R, hcover⟩ :=
    exists_finite_int_shift_cover_rationalSummandAffine_standardClosedPhaseCube A r η
  have hcoverK :
      let hq : 0 < (1 : ℕ) := by norm_num
      let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
      K ⊆ ⋃ nm : (Fin d → ℤ) × (Fin d → ℤ),
        if nm ∈ R then {p : PhaseSpace d | p - (intVec nm.1, intVec nm.2) ∈ S}
        else ∅ := by
    simpa [K, φ, B] using hcover
  obtain ⟨Caff, hCaff_ne_top, hCaff⟩ :=
    rationalSummandAffine_preimage_measure_le_smul (d := d) A r η
  let Ctot : ℝ≥0∞ := Caff * (R.card : ℝ≥0∞)
  have hCtot_ne_top : Ctot ≠ ∞ := by
    exact ENNReal.mul_ne_top hCaff_ne_top (by simp)
  refine ⟨Ctot, hCtot_ne_top, ?_⟩
  refine MeasureTheory.Measure.le_iff.2 ?_
  intro s hs
  rw [MeasureTheory.Measure.map_apply hT_meas hs]
  let U : Set (PhaseSpace d) := φ ⁻¹' ((phaseToTorus hq) ⁻¹' s)
  have hU_meas : MeasurableSet U :=
    (hs.preimage (phaseToTorus_continuous hq).measurable).preimage hφ_cont.measurable
  have hrep_eq := phaseRep_preimage_measure_eq_inter_fundamental (d := d) hq hU_meas
  change phaseTorusMeasure d ((phaseRep hq) ⁻¹' U) ≤
    (Ctot • phaseTorusMeasure d) s
  rw [hrep_eq]
  let S : Set (PhaseSpace d) := Q hq ×ˢ Qdual hq
  let target : Set (PhaseSpace d) := ((phaseToTorus hq) ⁻¹' s) ∩ K
  have htarget_meas : MeasurableSet target :=
    (hs.preimage (phaseToTorus_continuous hq).measurable).inter hK_meas
  have hsubset : U ∩ S ⊆ φ ⁻¹' target := by
    intro p hp
    rcases hp with ⟨hpU, hpS⟩
    constructor
    · exact hpU
    · exact ⟨p, fundamentalRectangle_one_subset_standardClosedPhaseCube hpS, rfl⟩
  have hfinite_cover :
      MeasureTheory.volume target ≤ (R.card : ℝ≥0∞) * phaseTorusMeasure d s := by
    simpa [target] using
      phaseToTorus_preimage_measure_on_finite_int_shift_cover_one_le
        (d := d) hs R hcoverK
  calc
    MeasureTheory.volume (U ∩ S) ≤ MeasureTheory.volume (φ ⁻¹' target) :=
      MeasureTheory.measure_mono hsubset
    _ ≤ Caff * MeasureTheory.volume target := hCaff htarget_meas
    _ ≤ Caff * ((R.card : ℝ≥0∞) * phaseTorusMeasure d s) :=
      mul_le_mul_right hfinite_cover Caff
    _ = (Ctot • phaseTorusMeasure d) s := by
      rw [MeasureTheory.Measure.smul_apply]
      simp [Ctot, smul_eq_mul, mul_assoc]

/-- Quasi-measure-preservation for the exact torus-valued affine phase maps that occur in the
finite-coset rational dilation formula. -/
theorem rationalDilationAffinePhaseMap_quasiMeasurePreserving
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (fun z : PhaseTorus d =>
        let hq : 0 < (1 : ℕ) := by norm_num
        phaseToTorus hq
          (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
            standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
              rationalCharacterFrequency A χ))
      (phaseTorusMeasure d) (phaseTorusMeasure d) := by
  simpa using rationalSummandTorusMap_quasiMeasurePreserving
    (d := d) A (rationalTimeQuotientRep A.symm ρ) (rationalCharacterFrequency A χ)

/-- Quantitative measure-domination for the exact torus-valued affine phase maps that occur in
the finite-coset rational dilation formula. -/
theorem rationalDilationAffinePhaseMap_map_le_smul
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      MeasureTheory.Measure.map
        (fun z : PhaseTorus d =>
          let hq : 0 < (1 : ℕ) := by norm_num
          phaseToTorus hq
            (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
              standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                rationalCharacterFrequency A χ))
        (phaseTorusMeasure d) ≤ C • phaseTorusMeasure d := by
  simpa using rationalSummandTorusMap_map_le_smul
    (d := d) A (rationalTimeQuotientRep A.symm ρ) (rationalCharacterFrequency A χ)

/-- Composition with a torus map whose push-forward measure is dominated by a finite multiple of
Haar preserves `L²`. -/
theorem memLp_comp_of_map_le_smul_phaseTorus
    {T : PhaseTorus d → PhaseTorus d} (hT : Measurable T)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : MeasureTheory.Measure.map T (phaseTorusMeasure d) ≤ C • phaseTorusMeasure d)
    {F : PhaseTorus d → ℂ}
    (hF : MeasureTheory.MemLp F 2 (phaseTorusMeasure d)) :
    MeasureTheory.MemLp (fun z : PhaseTorus d => F (T z)) 2 (phaseTorusMeasure d) := by
  have hFmap : MeasureTheory.MemLp F 2
      (MeasureTheory.Measure.map T (phaseTorusMeasure d)) :=
    hF.of_measure_le_smul hC hle
  exact hFmap.comp_of_map hT.aemeasurable

private theorem lpNorm_comp_le_of_map_le_smul_phaseTorus
    {T : PhaseTorus d → PhaseTorus d} (hT : Measurable T)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : MeasureTheory.Measure.map T (phaseTorusMeasure d) ≤ C • phaseTorusMeasure d)
    (F : ZakCodomain d) :
    MeasureTheory.lpNorm (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
        2 (phaseTorusMeasure d) ≤
      ((C.toNNReal : ℝ) ^ (((2 : ℝ≥0∞).toReal)⁻¹)) *
        MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
  let cNN : NNReal := C.toNNReal
  have hCcoe : (cNN : ℝ≥0∞) = C := ENNReal.coe_toNNReal hC
  have hleNN :
      MeasureTheory.Measure.map T (phaseTorusMeasure d) ≤
        (cNN : ℝ≥0∞) • phaseTorusMeasure d := by
    simpa [hCcoe] using hle
  have hF : MeasureTheory.MemLp (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) :=
    MeasureTheory.Lp.memLp F
  have hFmap : MeasureTheory.MemLp (F : PhaseTorus d → ℂ) 2
      (MeasureTheory.Measure.map T (phaseTorusMeasure d)) :=
    hF.of_measure_le_smul hC hle
  have hcomp : MeasureTheory.MemLp
      (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
      2 (phaseTorusMeasure d) :=
    hFmap.comp_of_map hT.aemeasurable
  have hFsmul : MeasureTheory.MemLp (F : PhaseTorus d → ℂ) 2
      ((cNN : ℝ≥0∞) • phaseTorusMeasure d) :=
    hF.smul_measure ENNReal.coe_ne_top
  have hnorm_map :
      MeasureTheory.lpNorm (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
          2 (phaseTorusMeasure d) =
        MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2
          (MeasureTheory.Measure.map T (phaseTorusMeasure d)) := by
    rw [← MeasureTheory.toReal_eLpNorm hcomp.aestronglyMeasurable,
      ← MeasureTheory.toReal_eLpNorm hFmap.aestronglyMeasurable,
      MeasureTheory.eLpNorm_map_measure hFmap.aestronglyMeasurable hT.aemeasurable]
    simp [Function.comp_def]
  have hmono :
      MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2
          (MeasureTheory.Measure.map T (phaseTorusMeasure d)) ≤
        MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2
          ((cNN : ℝ≥0∞) • phaseTorusMeasure d) := by
    rw [← MeasureTheory.toReal_eLpNorm hFmap.aestronglyMeasurable,
      ← MeasureTheory.toReal_eLpNorm hFsmul.aestronglyMeasurable]
    exact ENNReal.toReal_mono hFsmul.2.ne
      (MeasureTheory.eLpNorm_mono_measure (F : PhaseTorus d → ℂ) hleNN)
  calc
    MeasureTheory.lpNorm (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
        2 (phaseTorusMeasure d) =
        MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2
          (MeasureTheory.Measure.map T (phaseTorusMeasure d)) := hnorm_map
    _ ≤ MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2
          ((cNN : ℝ≥0∞) • phaseTorusMeasure d) := hmono
    _ = ((C.toNNReal : ℝ) ^ (((2 : ℝ≥0∞).toReal)⁻¹)) *
          MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
      simpa [cNN] using
        (MeasureTheory.lpNorm_smul_measure_of_ne_top
          (p := (2 : ℝ≥0∞)) (μ := phaseTorusMeasure d)
          (f := (F : PhaseTorus d → ℂ)) (by simp) cNN)

private theorem dotProduct_measurable_local {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → RealCoord d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dotProduct (f a) (g a) := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private theorem intVec_measurable_local {α : Type*} [MeasurableSpace α] {d : ℕ}
    {nfun : α → Fin d → ℤ} (hn : Measurable nfun) :
    Measurable fun a => intVec (nfun a) := by
  unfold intVec
  refine measurable_pi_lambda _ fun i => ?_
  exact Int.cast_continuous.measurable.comp ((measurable_pi_apply i).comp hn)

private theorem memLp_finset_sum {ι : Type*} {s : Finset ι}
    {u : ι → PhaseTorus d → ℂ}
    (hu : ∀ i, i ∈ s → MeasureTheory.MemLp (u i) 2 (phaseTorusMeasure d)) :
    MeasureTheory.MemLp (fun z : PhaseTorus d => s.sum fun i => u i z)
      2 (phaseTorusMeasure d) := by
  classical
  revert hu
  refine Finset.induction_on s ?empty ?insert
  · intro _hu
    simp
  · intro a s has ih hu
    have ha : MeasureTheory.MemLp (u a) 2 (phaseTorusMeasure d) :=
      hu a (by simp [has])
    have hs : MeasureTheory.MemLp (fun z : PhaseTorus d => s.sum fun i => u i z)
        2 (phaseTorusMeasure d) :=
      ih fun i hi => hu i (by simp [hi])
    simpa [Finset.sum_insert, has, Pi.add_apply] using ha.add hs

private def rationalDilationPhaseArgument
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    PhaseTorus d → PhaseSpace d :=
  fun z =>
    let hq : 0 < (1 : ℕ) := by norm_num
    let r := rationalTimeQuotientRep A.symm ρ
    (A (phaseRep hq z).1 - A (intVec r),
      standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
        rationalCharacterFrequency A χ)

private def rationalDilationPhaseMap
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    PhaseTorus d → PhaseTorus d :=
  fun z =>
    let hq : 0 < (1 : ℕ) := by norm_num
    phaseToTorus hq (rationalDilationPhaseArgument A ρ χ z)

private def rationalDilationZakL2FormulaSummand
    (A : RealCoord d ≃L[ℝ] RealCoord d) (F : ZakCodomain d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    PhaseTorus d → ℂ :=
  fun z =>
    let hq : 0 < (1 : ℕ) := by norm_num
    let r := rationalTimeQuotientRep A.symm ρ
    modulationPhase (intVec r) (phaseRep hq z).2 *
      (twistPhase (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
        (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2 *
          (F : PhaseTorus d → ℂ) (rationalDilationPhaseMap A ρ χ z))

private def rationalDilationSummandLpConstant
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) : ℝ :=
  let C : ℝ≥0∞ :=
    Classical.choose (rationalDilationAffinePhaseMap_map_le_smul (d := d) A ρ χ)
  (C.toNNReal : ℝ) ^ (((2 : ℝ≥0∞).toReal)⁻¹)

private theorem rationalDilationPhaseArgument_measurable
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    Measurable (rationalDilationPhaseArgument (d := d) A ρ χ) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have hrep : Measurable (phaseRep (d := d) hq) := phaseRep_measurable hq
  have htime : Measurable fun z : PhaseTorus d =>
      A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)) :=
    (A.continuous.measurable.comp hrep.fst).sub measurable_const
  have hfreq : Measurable fun z : PhaseTorus d =>
      standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
        rationalCharacterFrequency A χ :=
    ((standardTransposeContinuousLinearEquiv A.symm).continuous.measurable.comp hrep.snd).add
      measurable_const
  exact htime.prodMk hfreq

private theorem rationalDilationPhaseMap_measurable
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    Measurable (rationalDilationPhaseMap (d := d) A ρ χ) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  exact (phaseToTorus_continuous hq).measurable.comp
    (rationalDilationPhaseArgument_measurable A ρ χ)

private theorem rationalDilationRewrapPhase_measurable
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    Measurable fun z : PhaseTorus d =>
      let hq : 0 < (1 : ℕ) := by norm_num
      twistPhase (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
        (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let pfun : PhaseTorus d → PhaseSpace d := rationalDilationPhaseArgument A ρ χ
  have hp : Measurable pfun := rationalDilationPhaseArgument_measurable A ρ χ
  have hn : Measurable fun z : PhaseTorus d => phaseRepTimeShift hq (pfun z) :=
    (phaseRepTimeShift_measurable hq).comp hp
  have hzrep : Measurable fun z : PhaseTorus d => phaseRep hq (phaseToTorus hq (pfun z)) :=
    (phaseRep_measurable hq).comp ((phaseToTorus_continuous hq).measurable.comp hp)
  have hint : Measurable fun z : PhaseTorus d => intVec (phaseRepTimeShift hq (pfun z)) :=
    intVec_measurable_local hn
  have hdot : Measurable fun z : PhaseTorus d =>
      dotProduct (intVec (phaseRepTimeShift hq (pfun z)))
        (phaseRep hq (phaseToTorus hq (pfun z))).2 :=
    dotProduct_measurable_local hint hzrep.snd
  unfold twistPhase
  change Measurable fun z : PhaseTorus d =>
    Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (intVec (phaseRepTimeShift hq (pfun z)))
        (phaseRep hq (phaseToTorus hq (pfun z))).2 : ℂ))
  measurability

private theorem memLp_mul_unit_phases
    {φ ψ g : PhaseTorus d → ℂ}
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_norm : ∀ z, ‖φ z‖ = 1) (hψ_norm : ∀ z, ‖ψ z‖ = 1)
    (hg : MeasureTheory.MemLp g 2 (phaseTorusMeasure d)) :
    MeasureTheory.MemLp (fun z : PhaseTorus d => φ z * (ψ z * g z))
      2 (phaseTorusMeasure d) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun z : PhaseTorus d => φ z * (ψ z * g z)) (phaseTorusMeasure d) :=
    hφ_meas.aestronglyMeasurable.mul
      (hψ_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  refine hg.norm.mono' hmeas ?_
  filter_upwards with z
  rw [norm_mul, norm_mul, hφ_norm z, hψ_norm z]
  simp

private theorem lpNorm_mul_unit_phases_le
    {φ ψ g : PhaseTorus d → ℂ}
    (hφ_norm : ∀ z, ‖φ z‖ = 1) (hψ_norm : ∀ z, ‖ψ z‖ = 1)
    (hg : MeasureTheory.MemLp g 2 (phaseTorusMeasure d)) :
    MeasureTheory.lpNorm (fun z : PhaseTorus d => φ z * (ψ z * g z))
        2 (phaseTorusMeasure d) ≤
      MeasureTheory.lpNorm g 2 (phaseTorusMeasure d) := by
  refine (MeasureTheory.lpNorm_mono_real
    (f := fun z : PhaseTorus d => φ z * (ψ z * g z))
    (g := fun z : PhaseTorus d => ‖g z‖) hg.norm ?_).trans_eq ?_
  · intro z
    rw [norm_mul, norm_mul, hφ_norm z, hψ_norm z]
    simp
  · exact MeasureTheory.lpNorm_norm hg.aestronglyMeasurable 2

private theorem rationalDilationZakL2Formula_summand_memLp
    (A : RealCoord d ≃L[ℝ] RealCoord d) (F : ZakCodomain d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    MeasureTheory.MemLp
      (fun z : PhaseTorus d =>
        let hq : 0 < (1 : ℕ) := by norm_num
        let r := rationalTimeQuotientRep A.symm ρ
        modulationPhase (intVec r) (phaseRep hq z).2 *
          (twistPhase (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
            (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2 *
              (F : PhaseTorus d → ℂ) (rationalDilationPhaseMap A ρ χ z)))
      2 (phaseTorusMeasure d) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let T : PhaseTorus d → PhaseTorus d := rationalDilationPhaseMap A ρ χ
  rcases rationalDilationAffinePhaseMap_map_le_smul (d := d) A ρ χ with ⟨C, hC, hle⟩
  have hleT : MeasureTheory.Measure.map T (phaseTorusMeasure d) ≤
      C • phaseTorusMeasure d := by
    simpa [T, rationalDilationPhaseMap, rationalDilationPhaseArgument] using hle
  have hcomp : MeasureTheory.MemLp (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
      2 (phaseTorusMeasure d) :=
    memLp_comp_of_map_le_smul_phaseTorus
      (T := T) (rationalDilationPhaseMap_measurable A ρ χ) hC hleT
      (MeasureTheory.Lp.memLp F)
  have hmod_meas : Measurable fun z : PhaseTorus d =>
      modulationPhase (intVec (rationalTimeQuotientRep A.symm ρ)) (phaseRep hq z).2 :=
    (modulationPhase_continuous (intVec (rationalTimeQuotientRep A.symm ρ))).measurable.comp
      (phaseRep_measurable hq).snd
  have htwist_meas : Measurable fun z : PhaseTorus d =>
      twistPhase (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
        (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2 :=
    rationalDilationRewrapPhase_measurable A ρ χ
  have hmain := memLp_mul_unit_phases
    (d := d) (φ := fun z : PhaseTorus d =>
      modulationPhase (intVec (rationalTimeQuotientRep A.symm ρ)) (phaseRep hq z).2)
    (ψ := fun z : PhaseTorus d =>
      twistPhase (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
        (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2)
    (g := fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
    hmod_meas htwist_meas
    (fun z => norm_modulationPhase _ _)
    (fun z => norm_twistPhase _ _)
    hcomp
  simpa [T] using hmain

private theorem rationalDilationZakL2FormulaSummand_memLp
    (A : RealCoord d ≃L[ℝ] RealCoord d) (F : ZakCodomain d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    MeasureTheory.MemLp (rationalDilationZakL2FormulaSummand A F ρ χ)
      2 (phaseTorusMeasure d) := by
  simpa [rationalDilationZakL2FormulaSummand] using
    rationalDilationZakL2Formula_summand_memLp (d := d) A F ρ χ

private theorem rationalDilationZakL2FormulaSummand_lpNorm_le
    (A : RealCoord d ≃L[ℝ] RealCoord d) (F : ZakCodomain d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) :
    MeasureTheory.lpNorm (rationalDilationZakL2FormulaSummand A F ρ χ)
        2 (phaseTorusMeasure d) ≤
      rationalDilationSummandLpConstant A ρ χ *
        MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let T : PhaseTorus d → PhaseTorus d := rationalDilationPhaseMap A ρ χ
  let C : ℝ≥0∞ :=
    Classical.choose (rationalDilationAffinePhaseMap_map_le_smul (d := d) A ρ χ)
  have hspec :
      C ≠ ∞ ∧
        MeasureTheory.Measure.map
          (fun z : PhaseTorus d =>
            let hq : 0 < (1 : ℕ) := by norm_num
            phaseToTorus hq
              (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
                standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                  rationalCharacterFrequency A χ))
          (phaseTorusMeasure d) ≤ C • phaseTorusMeasure d :=
    Classical.choose_spec (rationalDilationAffinePhaseMap_map_le_smul (d := d) A ρ χ)
  rcases hspec with ⟨hC, hle⟩
  have hleT :
      MeasureTheory.Measure.map T (phaseTorusMeasure d) ≤ C • phaseTorusMeasure d := by
    simpa [T, rationalDilationPhaseMap, rationalDilationPhaseArgument] using hle
  have hcompNorm := lpNorm_comp_le_of_map_le_smul_phaseTorus
    (T := T) (rationalDilationPhaseMap_measurable A ρ χ) hC hleT F
  have hcompMem : MeasureTheory.MemLp
      (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
      2 (phaseTorusMeasure d) :=
    memLp_comp_of_map_le_smul_phaseTorus
      (T := T) (rationalDilationPhaseMap_measurable A ρ χ) hC hleT
      (MeasureTheory.Lp.memLp F)
  have hphase := lpNorm_mul_unit_phases_le
    (d := d) (φ := fun z : PhaseTorus d =>
      modulationPhase (intVec (rationalTimeQuotientRep A.symm ρ)) (phaseRep hq z).2)
    (ψ := fun z : PhaseTorus d =>
      twistPhase (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
        (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2)
    (g := fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
    (fun z => norm_modulationPhase _ _)
    (fun z => norm_twistPhase _ _)
    hcompMem
  calc
    MeasureTheory.lpNorm (rationalDilationZakL2FormulaSummand A F ρ χ)
        2 (phaseTorusMeasure d) ≤
        MeasureTheory.lpNorm (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) (T z))
          2 (phaseTorusMeasure d) := by
          simpa [rationalDilationZakL2FormulaSummand, T] using hphase
    _ ≤ rationalDilationSummandLpConstant A ρ χ *
        MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
          simpa [rationalDilationSummandLpConstant, C] using hcompNorm

/-- Rewrapping formula for any standard Zak-quasiperiodic representative. -/
theorem IsZakQuasiperiodic.eq_rewrap_phase_phaseToTorus_one {F : PhaseSpace d → ℂ}
    (hF : IsZakQuasiperiodic F) (p : PhaseSpace d) :
    let hq : 0 < (1 : ℕ) := by norm_num
    F p =
      twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
        F (phaseRep hq (phaseToTorus hq p)) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let p₀ : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  let n : Fin d → ℤ := phaseRepTimeShift hq p
  let m : Fin d → ℤ := phaseRepFreqShift hq p
  have hp : p = (p₀.1 + lambdaOfInt hq n, p₀.2 + muOfInt hq m) := by
    simpa [p₀, n, m] using phaseRep_phaseToTorus_eq_add hq p
  have hshift : phaseShift n m p₀ = p := by
    rw [hp]
    simp [phaseShift]
  calc
    F p = F (phaseShift n m p₀) := by rw [hshift]
    _ = twistPhase n p₀.2 * F p₀ := hF n m p₀

/-- Pull back a bundled `CZWindow`'s Zak a.e. representative equality through one rational
finite-coset affine phase map. -/
theorem CZWindow.zakL2_comp_rationalDilationAffinePhaseMap_ae_eq
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) (g : CZWindow d) :
    (fun z : PhaseTorus d =>
      (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal :
        PhaseTorus d → ℂ)
        (let hq : 0 < (1 : ℕ) := by norm_num
         phaseToTorus hq
          (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
            standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
              rationalCharacterFrequency A χ))) =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        let hq : 0 < (1 : ℕ) := by norm_num
        g.Z (phaseRep hq
          (phaseToTorus hq
            (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
              standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                rationalCharacterFrequency A χ))) := by
  simpa [Function.comp_def] using
    (rationalDilationAffinePhaseMap_quasiMeasurePreserving (d := d) A ρ χ).ae_eq
      (g.zak_ae_eq hd)

/-- Pullback form of `CZWindow.zak_ae_eq` rewritten to the unwrapped Euclidean phase-space
argument used by `finiteCosetDilationZak`. -/
theorem CZWindow.rewrap_zakL2_comp_rationalDilationAffinePhaseMap_ae_eq
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A) (g : CZWindow d) :
    (fun z : PhaseTorus d =>
      let hq : 0 < (1 : ℕ) := by norm_num
      let p : PhaseSpace d :=
        (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
          standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
            rationalCharacterFrequency A χ)
      twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
        (zakL2 (d := d) (q := 1) hq hd g.toSignal : PhaseTorus d → ℂ)
          (phaseToTorus hq p)) =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        let hq : 0 < (1 : ℕ) := by norm_num
        g.Z
          (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
            standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
              rationalCharacterFrequency A χ) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have hpull :=
    CZWindow.zakL2_comp_rationalDilationAffinePhaseMap_ae_eq
      (d := d) hd A ρ χ g
  filter_upwards [hpull] with z hz
  let p : PhaseSpace d :=
    (A (phaseRep hq z).1 - A (intVec (rationalTimeQuotientRep A.symm ρ)),
      standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
        rationalCharacterFrequency A χ)
  have hrewrap :=
    IsZakQuasiperiodic.eq_rewrap_phase_phaseToTorus_one g.quasiperiodic_Z p
  calc
    twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
        (zakL2 (d := d) (q := 1) hq hd g.toSignal : PhaseTorus d → ℂ)
          (phaseToTorus hq p) =
      twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
        g.Z (phaseRep hq (phaseToTorus hq p)) := by
          rw [hz]
    _ = g.Z p := hrewrap.symm

/-- The rewrapped finite-coset formula as a function of an arbitrary torus representative `F`.
This is the pointwise formula that will become the rational-dilation Zak-side `L²` operator after
the remaining boundedness estimate is packaged. -/
def rationalDilationZakL2Formula
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : PhaseTorus d → ℂ) : PhaseTorus d → ℂ :=
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  fun z =>
    let hq : 0 < (1 : ℕ) := by norm_num
    determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
      ∑ ρ : RationalTimeQuotient A.symm,
        let r := rationalTimeQuotientRep A.symm ρ
        modulationPhase (intVec r) (phaseRep hq z).2 *
          ∑ χ : RationalTimeCharacter A,
            let p : PhaseSpace d :=
              (A (phaseRep hq z).1 - A (intVec r),
                standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                  rationalCharacterFrequency A χ)
            twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
              F (phaseToTorus hq p)

/-- The rewrapped finite-coset formula respects a.e. equality of its torus input. -/
theorem rationalDilationZakL2Formula_congr_ae
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    {F G : PhaseTorus d → ℂ}
    (hFG : F =ᵐ[phaseTorusMeasure d] G) :
    rationalDilationZakL2Formula A hA F =ᵐ[phaseTorusMeasure d]
      rationalDilationZakL2Formula A hA G := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  have hall :
      ∀ᵐ z : PhaseTorus d ∂phaseTorusMeasure d,
        ∀ ρ : RationalTimeQuotient A.symm, ∀ χ : RationalTimeCharacter A,
          let r := rationalTimeQuotientRep A.symm ρ
          let p : PhaseSpace d :=
            (A (phaseRep hq z).1 - A (intVec r),
              standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                rationalCharacterFrequency A χ)
          F (phaseToTorus hq p) = G (phaseToTorus hq p) := by
    rw [Filter.eventually_all]
    intro ρ
    rw [Filter.eventually_all]
    intro χ
    simpa [Function.comp_def] using
      (rationalDilationAffinePhaseMap_quasiMeasurePreserving (d := d) A ρ χ).ae_eq hFG
  filter_upwards [hall] with z hz
  simp [rationalDilationZakL2Formula, hz]

/-- The rational finite-coset Zak-side formula represents an `L²` function whenever its input is
an `L²` torus function. -/
theorem rationalDilationZakL2Formula_memLp
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) :
    MeasureTheory.MemLp
      (rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ))
      2 (phaseTorusMeasure d) := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  have hχsum :
      ∀ ρ : RationalTimeQuotient A.symm,
        MeasureTheory.MemLp
          (fun z : PhaseTorus d =>
            let r := rationalTimeQuotientRep A.symm ρ
            modulationPhase (intVec r) (phaseRep hq z).2 *
              ∑ χ : RationalTimeCharacter A,
                let p : PhaseSpace d :=
                  (A (phaseRep hq z).1 - A (intVec r),
                    standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                      rationalCharacterFrequency A χ)
                twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
                  (F : PhaseTorus d → ℂ) (phaseToTorus hq p))
          2 (phaseTorusMeasure d) := by
    intro ρ
    have hsum := memLp_finset_sum
      (d := d) (s := (Finset.univ : Finset (RationalTimeCharacter A)))
      (u := fun χ z =>
        let r := rationalTimeQuotientRep A.symm ρ
        modulationPhase (intVec r) (phaseRep hq z).2 *
          (twistPhase
            (phaseRepTimeShift hq (rationalDilationPhaseArgument A ρ χ z))
            (phaseRep hq (rationalDilationPhaseMap A ρ χ z)).2 *
              (F : PhaseTorus d → ℂ) (rationalDilationPhaseMap A ρ χ z))) ?_
    · simpa [rationalDilationPhaseArgument, rationalDilationPhaseMap, Finset.mul_sum,
        mul_assoc] using hsum
    · intro χ _hχ
      simpa using rationalDilationZakL2Formula_summand_memLp (d := d) A F ρ χ
  have hρsum := memLp_finset_sum
    (d := d) (s := (Finset.univ : Finset (RationalTimeQuotient A.symm)))
    (u := fun ρ z =>
      let r := rationalTimeQuotientRep A.symm ρ
      modulationPhase (intVec r) (phaseRep hq z).2 *
        ∑ χ : RationalTimeCharacter A,
          let p : PhaseSpace d :=
            (A (phaseRep hq z).1 - A (intVec r),
              standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                rationalCharacterFrequency A χ)
          twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
            (F : PhaseTorus d → ℂ) (phaseToTorus hq p)) ?_
  · have hconst := hρsum.const_mul
      (determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹)
    change MeasureTheory.MemLp
      (fun z : PhaseTorus d =>
        determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
          ∑ ρ : RationalTimeQuotient A.symm,
            let r := rationalTimeQuotientRep A.symm ρ
            modulationPhase (intVec r) (phaseRep hq z).2 *
              ∑ χ : RationalTimeCharacter A,
                let p : PhaseSpace d :=
                  (A (phaseRep hq z).1 - A (intVec r),
                    standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                      rationalCharacterFrequency A χ)
                twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
                  (F : PhaseTorus d → ℂ) (phaseToTorus hq p))
        2 (phaseTorusMeasure d)
    simpa [Nat.card_eq_fintype_card] using hconst
  · intro ρ _hρ
    exact hχsum ρ

/-- The `L²` element represented by the rational finite-coset Zak-side formula. -/
def rationalDilationZakL2FormulaLp
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) : ZakCodomain d :=
  (rationalDilationZakL2Formula_memLp A hA F).toLp
    (rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ))

theorem rationalDilationZakL2FormulaLp_ae_eq
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) :
    (rationalDilationZakL2FormulaLp A hA F : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) := by
  simpa [rationalDilationZakL2FormulaLp] using
    (MeasureTheory.MemLp.coeFn_toLp (rationalDilationZakL2Formula_memLp A hA F))

private theorem rationalDilationZakL2Formula_add_pointwise
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F G : PhaseTorus d → ℂ) :
    rationalDilationZakL2Formula A hA (fun z => F z + G z) =
      fun z : PhaseTorus d =>
        rationalDilationZakL2Formula A hA F z + rationalDilationZakL2Formula A hA G z := by
  classical
  funext z
  simp [rationalDilationZakL2Formula, mul_add, Finset.sum_add_distrib]

theorem rationalDilationZakL2FormulaLp_add
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F G : ZakCodomain d) :
    rationalDilationZakL2FormulaLp A hA (F + G) =
      rationalDilationZakL2FormulaLp A hA F + rationalDilationZakL2FormulaLp A hA G := by
  apply MeasureTheory.Lp.ext
  have hleft := rationalDilationZakL2FormulaLp_ae_eq A hA (F + G)
  have hinput :
      rationalDilationZakL2Formula A hA ((F + G : ZakCodomain d) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
      rationalDilationZakL2Formula A hA
        (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) z + (G : PhaseTorus d → ℂ) z) :=
    rationalDilationZakL2Formula_congr_ae A hA (MeasureTheory.Lp.coeFn_add F G)
  have hpoint :
      rationalDilationZakL2Formula A hA
          (fun z : PhaseTorus d => (F : PhaseTorus d → ℂ) z + (G : PhaseTorus d → ℂ) z) =
        fun z : PhaseTorus d =>
          rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) z +
            rationalDilationZakL2Formula A hA (G : PhaseTorus d → ℂ) z :=
    rationalDilationZakL2Formula_add_pointwise A hA
      (F : PhaseTorus d → ℂ) (G : PhaseTorus d → ℂ)
  have hright :
      ((rationalDilationZakL2FormulaLp A hA F +
          rationalDilationZakL2FormulaLp A hA G : ZakCodomain d) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) z +
          rationalDilationZakL2Formula A hA (G : PhaseTorus d → ℂ) z :=
    (MeasureTheory.Lp.coeFn_add
      (rationalDilationZakL2FormulaLp A hA F)
      (rationalDilationZakL2FormulaLp A hA G)).trans
      ((rationalDilationZakL2FormulaLp_ae_eq A hA F).add
        (rationalDilationZakL2FormulaLp_ae_eq A hA G))
  exact hleft.trans (hinput.trans ((Filter.EventuallyEq.of_eq hpoint).trans hright.symm))

private theorem rationalDilationZakL2Formula_smul_pointwise
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (c : ℂ) (F : PhaseTorus d → ℂ) :
    rationalDilationZakL2Formula A hA (fun z => c * F z) =
      fun z : PhaseTorus d => c * rationalDilationZakL2Formula A hA F z := by
  classical
  funext z
  simp only [rationalDilationZakL2Formula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _hρ
  apply Finset.sum_congr rfl
  intro χ _hχ
  ring

theorem rationalDilationZakL2FormulaLp_smul
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (c : ℂ) (F : ZakCodomain d) :
    rationalDilationZakL2FormulaLp A hA (c • F) =
      c • rationalDilationZakL2FormulaLp A hA F := by
  apply MeasureTheory.Lp.ext
  have hleft := rationalDilationZakL2FormulaLp_ae_eq A hA (c • F)
  have hinput :
      rationalDilationZakL2Formula A hA ((c • F : ZakCodomain d) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
      rationalDilationZakL2Formula A hA
        (fun z : PhaseTorus d => c * (F : PhaseTorus d → ℂ) z) := by
    simpa [Pi.smul_apply] using
      rationalDilationZakL2Formula_congr_ae A hA (MeasureTheory.Lp.coeFn_smul c F)
  have hpoint :
      rationalDilationZakL2Formula A hA
          (fun z : PhaseTorus d => c * (F : PhaseTorus d → ℂ) z) =
        fun z : PhaseTorus d =>
          c * rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) z :=
    rationalDilationZakL2Formula_smul_pointwise A hA c (F : PhaseTorus d → ℂ)
  have hright :
      ((c • rationalDilationZakL2FormulaLp A hA F : ZakCodomain d) :
          PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        c * rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) z := by
    refine (MeasureTheory.Lp.coeFn_smul c (rationalDilationZakL2FormulaLp A hA F)).trans ?_
    filter_upwards [rationalDilationZakL2FormulaLp_ae_eq A hA F] with z hz
    simp [hz]
  exact hleft.trans (hinput.trans ((Filter.EventuallyEq.of_eq hpoint).trans hright.symm))

/-- The rational finite-coset Zak-side formula as a linear map on torus `L²`.  Continuity is
proved separately from the quantitative norm estimate. -/
def rationalDilationZakL2LinearMap
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A) :
    ZakCodomain d →ₗ[ℂ] ZakCodomain d where
  toFun := rationalDilationZakL2FormulaLp A hA
  map_add' := rationalDilationZakL2FormulaLp_add A hA
  map_smul' := rationalDilationZakL2FormulaLp_smul A hA

theorem rationalDilationZakL2LinearMap_apply_ae_eq
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) :
    (rationalDilationZakL2LinearMap A hA F : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) :=
  rationalDilationZakL2FormulaLp_ae_eq A hA F

/-- A concrete finite operator-bound constant for the rational finite-coset Zak-side linear map. -/
def rationalDilationZakL2OperatorNormConstant
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A) : ℝ :=
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  ‖determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹‖ *
    ∑ ρ : RationalTimeQuotient A.symm,
      ∑ χ : RationalTimeCharacter A, rationalDilationSummandLpConstant A ρ χ

theorem rationalDilationZakL2OperatorNormConstant_nonneg
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A) :
    0 ≤ rationalDilationZakL2OperatorNormConstant A hA := by
  classical
  unfold rationalDilationZakL2OperatorNormConstant rationalDilationSummandLpConstant
  positivity

theorem rationalDilationZakL2FormulaLp_norm_le
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) :
    ‖rationalDilationZakL2FormulaLp A hA F‖ ≤
      rationalDilationZakL2OperatorNormConstant A hA * ‖F‖ := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  let outer : ℂ :=
    determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹
  let S : PhaseTorus d → ℂ := fun z =>
    ∑ ρ : RationalTimeQuotient A.symm,
      ∑ χ : RationalTimeCharacter A, rationalDilationZakL2FormulaSummand A F ρ χ z
  have hformula :
      rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) =
        fun z : PhaseTorus d => outer * S z := by
    funext z
    simp [rationalDilationZakL2Formula, rationalDilationZakL2FormulaSummand,
      rationalDilationPhaseArgument, rationalDilationPhaseMap, outer, S, Finset.mul_sum]
  have hnorm_formula :
      ‖rationalDilationZakL2FormulaLp A hA F‖ =
        MeasureTheory.lpNorm (rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ))
          2 (phaseTorusMeasure d) := by
    rw [rationalDilationZakL2FormulaLp, MeasureTheory.Lp.norm_toLp]
    exact MeasureTheory.toReal_eLpNorm
      (p := (2 : ℝ≥0∞))
      (rationalDilationZakL2Formula_memLp A hA F).aestronglyMeasurable
  have hS_mem :
      MeasureTheory.MemLp S 2 (phaseTorusMeasure d) := by
    dsimp [S]
    refine memLp_finset_sum (d := d) (s := Finset.univ) ?_
    intro ρ _hρ
    refine memLp_finset_sum (d := d) (s := Finset.univ) ?_
    intro χ _hχ
    exact rationalDilationZakL2FormulaSummand_memLp A F ρ χ
  have hχ_bound :
      ∀ ρ : RationalTimeQuotient A.symm,
        MeasureTheory.lpNorm
            (fun z : PhaseTorus d =>
              ∑ χ : RationalTimeCharacter A, rationalDilationZakL2FormulaSummand A F ρ χ z)
            2 (phaseTorusMeasure d) ≤
          ∑ χ : RationalTimeCharacter A,
            rationalDilationSummandLpConstant A ρ χ *
              MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
    intro ρ
    have hsum := MeasureTheory.lpNorm_sum_le
      (μ := phaseTorusMeasure d) (p := (2 : ℝ≥0∞))
      (s := (Finset.univ : Finset (RationalTimeCharacter A)))
      (f := fun χ z => rationalDilationZakL2FormulaSummand A F ρ χ z)
      (by intro χ _hχ; exact rationalDilationZakL2FormulaSummand_memLp A F ρ χ)
      (by norm_num)
    convert
      hsum.trans (Finset.sum_le_sum fun χ _hχ =>
        rationalDilationZakL2FormulaSummand_lpNorm_le A F ρ χ) using 1
    congr 1
    ext z
    simp
  have hS_bound :
      MeasureTheory.lpNorm S 2 (phaseTorusMeasure d) ≤
        (∑ ρ : RationalTimeQuotient A.symm,
          ∑ χ : RationalTimeCharacter A, rationalDilationSummandLpConstant A ρ χ) *
          MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
    dsimp [S]
    have hsumρ := MeasureTheory.lpNorm_sum_le
      (μ := phaseTorusMeasure d) (p := (2 : ℝ≥0∞))
      (s := (Finset.univ : Finset (RationalTimeQuotient A.symm)))
      (f := fun ρ z =>
        ∑ χ : RationalTimeCharacter A, rationalDilationZakL2FormulaSummand A F ρ χ z)
      (by
        intro ρ _hρ
        refine memLp_finset_sum (d := d) (s := Finset.univ) ?_
        intro χ _hχ
        exact rationalDilationZakL2FormulaSummand_memLp A F ρ χ)
      (by norm_num)
    have hsumρ' :
        MeasureTheory.lpNorm
            (fun z : PhaseTorus d =>
              ∑ ρ : RationalTimeQuotient A.symm,
                ∑ χ : RationalTimeCharacter A,
                  rationalDilationZakL2FormulaSummand A F ρ χ z)
            2 (phaseTorusMeasure d) ≤
          ∑ ρ : RationalTimeQuotient A.symm,
            MeasureTheory.lpNorm
              (fun z : PhaseTorus d =>
                ∑ χ : RationalTimeCharacter A,
                  rationalDilationZakL2FormulaSummand A F ρ χ z)
              2 (phaseTorusMeasure d) := by
      convert hsumρ using 1
      congr 1
      ext z
      simp
    calc
      MeasureTheory.lpNorm
          (fun z : PhaseTorus d =>
            ∑ ρ : RationalTimeQuotient A.symm,
              ∑ χ : RationalTimeCharacter A,
                rationalDilationZakL2FormulaSummand A F ρ χ z)
          2 (phaseTorusMeasure d) ≤
          ∑ ρ : RationalTimeQuotient A.symm,
            MeasureTheory.lpNorm
              (fun z : PhaseTorus d =>
                ∑ χ : RationalTimeCharacter A,
                  rationalDilationZakL2FormulaSummand A F ρ χ z)
              2 (phaseTorusMeasure d) := hsumρ'
      _ ≤ ∑ ρ : RationalTimeQuotient A.symm,
            ∑ χ : RationalTimeCharacter A,
              rationalDilationSummandLpConstant A ρ χ *
                MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) :=
          Finset.sum_le_sum fun ρ _hρ => hχ_bound ρ
      _ = (∑ ρ : RationalTimeQuotient A.symm,
            ∑ χ : RationalTimeCharacter A, rationalDilationSummandLpConstant A ρ χ) *
          MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) := by
          simp [Finset.sum_mul]
  have hF_norm :
      MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d) = ‖F‖ := by
    rw [← MeasureTheory.toReal_eLpNorm (MeasureTheory.Lp.aestronglyMeasurable F)]
    rw [MeasureTheory.Lp.norm_def]
  have hmain :
      MeasureTheory.lpNorm (rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ))
          2 (phaseTorusMeasure d) ≤
        ‖outer‖ *
          ((∑ ρ : RationalTimeQuotient A.symm,
            ∑ χ : RationalTimeCharacter A, rationalDilationSummandLpConstant A ρ χ) *
            MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d)) := by
    rw [hformula]
    calc
      MeasureTheory.lpNorm (fun z : PhaseTorus d => outer * S z)
          2 (phaseTorusMeasure d) =
          ‖outer‖ * MeasureTheory.lpNorm S 2 (phaseTorusMeasure d) := by
          simpa [Pi.smul_apply] using
            (MeasureTheory.lpNorm_const_smul
              (p := (2 : ℝ≥0∞)) outer S (phaseTorusMeasure d))
      _ ≤ ‖outer‖ *
          ((∑ ρ : RationalTimeQuotient A.symm,
            ∑ χ : RationalTimeCharacter A, rationalDilationSummandLpConstant A ρ χ) *
            MeasureTheory.lpNorm (F : PhaseTorus d → ℂ) 2 (phaseTorusMeasure d)) :=
          mul_le_mul_of_nonneg_left hS_bound (norm_nonneg outer)
  rw [hnorm_formula]
  refine hmain.trans_eq ?_
  simp [rationalDilationZakL2OperatorNormConstant, outer, hF_norm, mul_assoc]

/-- The rational finite-coset Zak-side formula as a continuous linear operator on torus `L²`. -/
def rationalDilationZakL2Operator
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A) :
    ZakCodomain d →L[ℂ] ZakCodomain d :=
  (rationalDilationZakL2LinearMap A hA).mkContinuous
    (rationalDilationZakL2OperatorNormConstant A hA)
    (rationalDilationZakL2FormulaLp_norm_le A hA)

@[simp] theorem rationalDilationZakL2Operator_apply
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) :
    rationalDilationZakL2Operator A hA F = rationalDilationZakL2FormulaLp A hA F := by
  rfl

theorem rationalDilationZakL2Operator_apply_ae_eq
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (F : ZakCodomain d) :
    (rationalDilationZakL2Operator A hA F : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        rationalDilationZakL2Formula A hA (F : PhaseTorus d → ℂ) := by
  simpa using rationalDilationZakL2LinearMap_apply_ae_eq A hA F

/-- The finite character/coset sum built from the pulled-back `zakL2` representative agrees a.e.
with the continuous finite-coset representative of the bundled `CZWindow`. -/
theorem finiteCosetDilationZak_phaseRep_ae_eq_rewrapped_zakL2_formula
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) :
    (fun z : PhaseTorus d =>
      let hq : 0 < (1 : ℕ) := by norm_num
      letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
      letI : Fintype (RationalTimeQuotient A.symm) :=
        rationalTimeQuotientFintype A.symm hA.symm
      determinantDilationScale A * (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ ρ : RationalTimeQuotient A.symm,
          let r := rationalTimeQuotientRep A.symm ρ
          modulationPhase (intVec r) (phaseRep hq z).2 *
            ∑ χ : RationalTimeCharacter A,
              let p : PhaseSpace d :=
                (A (phaseRep hq z).1 - A (intVec r),
                  standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                    rationalCharacterFrequency A χ)
              twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
                (zakL2 (d := d) (q := 1) hq hd g.toSignal : PhaseTorus d → ℂ)
                  (phaseToTorus hq p)) =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        finiteCosetDilationZak A hA g
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
  classical
  let hq : 0 < (1 : ℕ) := by norm_num
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  have hall :
      ∀ᵐ z : PhaseTorus d ∂phaseTorusMeasure d,
        ∀ ρ : RationalTimeQuotient A.symm, ∀ χ : RationalTimeCharacter A,
          let r := rationalTimeQuotientRep A.symm ρ
          let p : PhaseSpace d :=
            (A (phaseRep hq z).1 - A (intVec r),
              standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                rationalCharacterFrequency A χ)
          twistPhase (phaseRepTimeShift hq p) (phaseRep hq (phaseToTorus hq p)).2 *
              (zakL2 (d := d) (q := 1) hq hd g.toSignal : PhaseTorus d → ℂ)
                (phaseToTorus hq p) =
            g.Z
              (A (phaseRep hq z).1 - A (intVec r),
                standardTransposeContinuousLinearEquiv A.symm (phaseRep hq z).2 +
                  rationalCharacterFrequency A χ) := by
    rw [Filter.eventually_all]
    intro ρ
    rw [Filter.eventually_all]
    intro χ
    simpa using
      CZWindow.rewrap_zakL2_comp_rationalDilationAffinePhaseMap_ae_eq
        (d := d) hd A ρ χ g
  filter_upwards [hall] with z hz
  simp [finiteCosetDilationZak, hz]

/-- Compact form of `finiteCosetDilationZak_phaseRep_ae_eq_rewrapped_zakL2_formula` using the
packaged rewrapped finite-coset formula. -/
theorem finiteCosetDilationZak_phaseRep_ae_eq_rationalDilationZakL2Formula
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) :
    rationalDilationZakL2Formula A hA
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal :
          PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        finiteCosetDilationZak A hA g
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
  simpa [rationalDilationZakL2Formula] using
    finiteCosetDilationZak_phaseRep_ae_eq_rewrapped_zakL2_formula
      (d := d) hd A hA g

/-- For a bundled `CZWindow`, the Zak-side rational finite-coset linear map lands on the
continuous finite-coset representative packaged as an `L²` element. -/
theorem rationalDilationZakL2LinearMap_zakL2_eq_finiteCosetDilationZakLp
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) :
    rationalDilationZakL2LinearMap A hA
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal) =
      finiteCosetDilationZakLp A hA g := by
  apply MeasureTheory.Lp.ext
  exact
    (rationalDilationZakL2LinearMap_apply_ae_eq A hA
      (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal)).trans
      ((finiteCosetDilationZak_phaseRep_ae_eq_rationalDilationZakL2Formula
        (d := d) hd A hA g).trans (finiteCosetDilationZakLp_ae_eq A hA g).symm)

theorem rationalDilationZakL2Operator_zakL2_eq_finiteCosetDilationZakLp
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (g : CZWindow d) :
    rationalDilationZakL2Operator A hA
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal) =
      finiteCosetDilationZakLp A hA g := by
  simpa using rationalDilationZakL2LinearMap_zakL2_eq_finiteCosetDilationZakLp
    (d := d) hd A hA g

/-- Two standard Zak-quasiperiodic representatives that agree on the standard fundamental
rectangle agree everywhere. -/
theorem IsZakQuasiperiodic.eq_of_eqOn_fundamental_one {F G : PhaseSpace d → ℂ}
    (hF : IsZakQuasiperiodic F) (hG : IsZakQuasiperiodic G)
    (hfund : Set.EqOn F G
      (Q (d := d) (show 0 < (1 : ℕ) by norm_num) ×ˢ
        Qdual (d := d) (show 0 < (1 : ℕ) by norm_num))) :
    F = G := by
  funext p
  let hq : 0 < (1 : ℕ) := by norm_num
  let p₀ : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  let n : Fin d → ℤ := phaseRepTimeShift hq p
  let m : Fin d → ℤ := phaseRepFreqShift hq p
  have hp₀_mem : p₀ ∈ Q hq ×ˢ Qdual hq :=
    phaseRep_mem_fundamentalRectangle hq (phaseToTorus hq p)
  have hp : p = (p₀.1 + lambdaOfInt hq n, p₀.2 + muOfInt hq m) := by
    simpa [p₀, n, m] using phaseRep_phaseToTorus_eq_add hq p
  have hshift : phaseShift n m p₀ = p := by
    rw [hp]
    simp [phaseShift]
  calc
    F p = F (phaseShift n m p₀) := by rw [hshift]
    _ = twistPhase n p₀.2 * F p₀ := hF n m p₀
    _ = twistPhase n p₀.2 * G p₀ := by rw [hfund hp₀_mem]
    _ = G (phaseShift n m p₀) := by rw [hG n m p₀]
    _ = G p := by rw [hshift]

/-- The concrete determinant-normalized L² precomposition obeys the expected conjugation law for
time-frequency shifts, provided the frequency map is the dual transpose of `A`. -/
theorem determinantNormalizedCompL2_timeFreqShift_of_pairing
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), dotProduct (dualTranspose ω) t = dotProduct ω (A t))
    (x ω : RealCoord d) (f : SignalSpace d) :
    determinantNormalizedCompL2LinearIsometryEquiv A (timeFreqShiftL2 x ω f) =
      timeFreqShiftL2 (A.symm x) (dualTranspose ω)
        (determinantNormalizedCompL2LinearIsometryEquiv A f) := by
  let c : ℂ := ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ)
  apply MeasureTheory.Lp.ext
  have hmap :
      MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) • MeasureTheory.volume :=
    continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
  have hshift_map :
      ↑↑(timeFreqShiftL2 x ω f : SignalSpace d)
        =ᵐ[MeasureTheory.Measure.map A MeasureTheory.volume]
          fun u => modulationPhase ω u * (f : RealCoord d → ℂ) (u - x) := by
    rw [hmap]
    exact MeasureTheory.Measure.ae_smul_measure (timeFreqShiftL2_eq_fun x ω f) _
  have hshift_comp :
      (fun t : RealCoord d => (timeFreqShiftL2 x ω f : SignalSpace d) (A t))
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase ω (A t) * (f : RealCoord d → ℂ) (A t - x) := by
    simpa [Function.comp_def] using
      MeasureTheory.ae_eq_comp A.continuous.aemeasurable hshift_map
  have hleft := coeFn_determinantNormalizedCompL2 A (timeFreqShiftL2 x ω f)
  have hleft' :
      ↑↑(determinantNormalizedCompL2LinearIsometryEquiv A
        (timeFreqShiftL2 x ω f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => c * (modulationPhase ω (A t) * (f : RealCoord d → ℂ) (A t - x)) := by
    refine hleft.trans ?_
    filter_upwards [hshift_comp] with t ht
    simp [c, ht]
  have hD_shift :
      (fun t : RealCoord d =>
        (determinantNormalizedCompL2LinearIsometryEquiv A f : SignalSpace d)
          (t - A.symm x)) =ᵐ[MeasureTheory.volume]
          fun t => c * (f : RealCoord d → ℂ) (A (t - A.symm x)) := by
    have hD := coeFn_determinantNormalizedCompL2 A f
    have hsub : MeasureTheory.MeasurePreserving (fun t : RealCoord d => t - A.symm x)
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_sub_right MeasureTheory.volume (A.symm x)
    exact hsub.quasiMeasurePreserving.ae_eq hD
  have hright0 := timeFreqShiftL2_eq_fun (A.symm x) (dualTranspose ω)
    (determinantNormalizedCompL2LinearIsometryEquiv A f)
  have hright :
      ↑↑(timeFreqShiftL2 (A.symm x) (dualTranspose ω)
        (determinantNormalizedCompL2LinearIsometryEquiv A f) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase (dualTranspose ω) t *
            (c * (f : RealCoord d → ℂ) (A (t - A.symm x))) := by
    refine hright0.trans ?_
    filter_upwards [hD_shift] with t ht
    simp [timeFreqShiftFun, modulateFun, translateFun, ht]
  have hpoint :
      (fun t : RealCoord d =>
        c * (modulationPhase ω (A t) * (f : RealCoord d → ℂ) (A t - x)))
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase (dualTranspose ω) t *
            (c * (f : RealCoord d → ℂ) (A (t - A.symm x))) := by
    filter_upwards with t
    have hphase : modulationPhase ω (A t) = modulationPhase (dualTranspose ω) t := by
      unfold modulationPhase
      rw [hpairing]
    have harg : A (t - A.symm x) = A t - x := by
      simp [map_sub]
    rw [hphase, harg]
    ring
  exact hleft'.trans (hpoint.trans hright.symm)

/-- The concrete determinant-normalized L² precomposition obeys the expected conjugation law for
time-frequency shifts. -/
theorem determinantNormalizedCompL2_timeFreqShift
    (x ω : RealCoord d) (f : SignalSpace d) :
    determinantNormalizedCompL2LinearIsometryEquiv M.A (timeFreqShiftL2 x ω f) =
      timeFreqShiftL2 (M.A.symm x) (M.dualTranspose ω)
        (determinantNormalizedCompL2LinearIsometryEquiv M.A f) := by
  let c : ℂ := ((Real.sqrt (abs (LinearMap.det M.A.toLinearMap)) : ℝ) : ℂ)
  apply MeasureTheory.Lp.ext
  have hmap :
      MeasureTheory.Measure.map M.A MeasureTheory.volume =
        ENNReal.ofReal ((abs (LinearMap.det M.A.toLinearMap))⁻¹) • MeasureTheory.volume :=
    continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume M.A
  have hshift_map :
      ↑↑(timeFreqShiftL2 x ω f : SignalSpace d)
        =ᵐ[MeasureTheory.Measure.map M.A MeasureTheory.volume]
          fun u => modulationPhase ω u * (f : RealCoord d → ℂ) (u - x) := by
    rw [hmap]
    exact MeasureTheory.Measure.ae_smul_measure (timeFreqShiftL2_eq_fun x ω f) _
  have hshift_comp :
      (fun t : RealCoord d => (timeFreqShiftL2 x ω f : SignalSpace d) (M.A t))
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase ω (M.A t) *
            (f : RealCoord d → ℂ) (M.A t - x) := by
    simpa [Function.comp_def] using
      MeasureTheory.ae_eq_comp M.A.continuous.aemeasurable hshift_map
  have hleft := coeFn_determinantNormalizedCompL2 M.A (timeFreqShiftL2 x ω f)
  have hleft' :
      ↑↑(determinantNormalizedCompL2LinearIsometryEquiv M.A
        (timeFreqShiftL2 x ω f) : SignalSpace d) =ᵐ[MeasureTheory.volume]
        fun t => c *
          (modulationPhase ω (M.A t) * (f : RealCoord d → ℂ) (M.A t - x)) := by
    refine hleft.trans ?_
    filter_upwards [hshift_comp] with t ht
    simp [c, ht]
  have hD_shift :
      (fun t : RealCoord d =>
        (determinantNormalizedCompL2LinearIsometryEquiv M.A f : SignalSpace d)
          (t - M.A.symm x)) =ᵐ[MeasureTheory.volume]
          fun t => c * (f : RealCoord d → ℂ) (M.A (t - M.A.symm x)) := by
    have hD := coeFn_determinantNormalizedCompL2 M.A f
    have hsub : MeasureTheory.MeasurePreserving (fun t : RealCoord d => t - M.A.symm x)
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_sub_right MeasureTheory.volume (M.A.symm x)
    exact hsub.quasiMeasurePreserving.ae_eq hD
  have hright0 := timeFreqShiftL2_eq_fun (M.A.symm x) (M.dualTranspose ω)
    (determinantNormalizedCompL2LinearIsometryEquiv M.A f)
  have hright :
      ↑↑(timeFreqShiftL2 (M.A.symm x) (M.dualTranspose ω)
        (determinantNormalizedCompL2LinearIsometryEquiv M.A f) : SignalSpace d)
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase (M.dualTranspose ω) t *
            (c * (f : RealCoord d → ℂ) (M.A (t - M.A.symm x))) := by
    refine hright0.trans ?_
    filter_upwards [hD_shift] with t ht
    simp [timeFreqShiftFun, modulateFun, translateFun, ht]
  have hpoint :
      (fun t : RealCoord d => c *
        (modulationPhase ω (M.A t) * (f : RealCoord d → ℂ) (M.A t - x)))
        =ᵐ[MeasureTheory.volume]
          fun t => modulationPhase (M.dualTranspose ω) t *
            (c * (f : RealCoord d → ℂ) (M.A (t - M.A.symm x))) := by
    filter_upwards with t
    have hphase : modulationPhase ω (M.A t) = modulationPhase (M.dualTranspose ω) t := by
      unfold modulationPhase
      rw [M.dualTranspose_pairing]
    have harg : M.A (t - M.A.symm x) = M.A t - x := by
      simp [map_sub]
    rw [hphase, harg]
    ring
  exact hleft'.trans (hpoint.trans hright.symm)

/-- The exact missing analytic theorem needed to turn determinant-normalized rational coordinate
dilation into `C_Z` preservation.

For each bundled `C_Z` window, it asks for a continuous Zak-quasiperiodic representative of the
standard `q = 1` Zak transform of the determinant-normalized precomposition.  The intended proof is
the finite-coset Zak formula for rational coordinate matrices. -/
def HasDeterminantNormalizedCZRepresentative
    (A : RealCoord d ≃L[ℝ] RealCoord d) : Prop :=
  ∀ g : CZWindow d,
    ∃ ZD : PhaseSpace d → ℂ,
      Continuous ZD ∧
        IsZakQuasiperiodic ZD ∧
          ∀ hd : 0 < d,
            (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
                (determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal) :
                ZakCodomain d)
              =ᵐ[phaseTorusMeasure d]
                fun z =>
                  ZD
                    (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z)

/-- Once the representative theorem is available, determinant-normalized precomposition becomes a
one-way `C_Z` dilation.  This is the preservation direction needed by the negative rational
lattice theorem. -/
def determinantNormalizedCZOfRepresentative
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hcz : HasDeterminantNormalizedCZRepresentative A) (g : CZWindow d) :
    CZWindow d where
  toSignal := determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal
  Z := Classical.choose (hcz g)
  continuous_Z := (Classical.choose_spec (hcz g)).1
  quasiperiodic_Z := (Classical.choose_spec (hcz g)).2.1
  zak_ae_eq := (Classical.choose_spec (hcz g)).2.2

theorem determinantNormalizedCZOfRepresentative_toSignal
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hcz : HasDeterminantNormalizedCZRepresentative A) (g : CZWindow d) :
    (determinantNormalizedCZOfRepresentative A hcz g).toSignal =
      determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal :=
  rfl

theorem determinantNormalizedCZPreservation_of_representative
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hcz : HasDeterminantNormalizedCZRepresentative A) :
    ∀ g : CZWindow d,
      ∃ h : CZWindow d,
        h.toSignal = determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal := by
  intro g
  exact ⟨determinantNormalizedCZOfRepresentative A hcz g, rfl⟩

/-- Canonical rational-dilation base built from the determinant-normalized L² operator and the
one-way `C_Z` representative theorem.  This constructor avoids requiring a global `CZWindow`
equivalence as data. -/
def canonicalBaseOfRepresentative
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), dotProduct (dualTranspose ω) t = dotProduct ω (A t))
    (hcz : HasDeterminantNormalizedCZRepresentative A) :
    RationalCoordinateDilation d where
  timeMap := A.symm
  freqMap := dualTranspose
  dilationL2 := determinantNormalizedCompL2LinearIsometryEquiv A
  dilationCZ := determinantNormalizedCZOfRepresentative A hcz
  dilationCZ_toSignal := determinantNormalizedCZOfRepresentative_toSignal A hcz
  dilation_timeFreqShift := by
    intro x ω f
    exact determinantNormalizedCompL2_timeFreqShift_of_pairing
      A dualTranspose hpairing x ω f

/-- Canonical rational-dilation base whose L² operator is determinant-normalized
precomposition by the matrix map.  The remaining input is the `C_Z` action and its compatibility
with this concrete L² operator. -/
def canonicalBase
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), dotProduct (dualTranspose ω) t = dotProduct ω (A t))
    (dilationCZEquiv : CZWindow d ≃ CZWindow d)
    (hdilationCZEquiv_toSignal : ∀ g : CZWindow d,
      (dilationCZEquiv g).toSignal =
        determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal) :
    RationalCoordinateDilation d where
  timeMap := A.symm
  freqMap := dualTranspose
  dilationL2 := determinantNormalizedCompL2LinearIsometryEquiv A
  dilationCZ := dilationCZEquiv
  dilationCZ_toSignal := hdilationCZEquiv_toSignal
  dilation_timeFreqShift := by
    intro x ω f
    exact determinantNormalizedCompL2_timeFreqShift_of_pairing
      A dualTranspose hpairing x ω f

/-- Build matrix-backed rational dilation data in the canonical L² case.  This packages the
analytic L² operator proved above, so only the `C_Z` equivalence and its signal compatibility
remain as inputs. -/
def ofCanonicalL2
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), dotProduct (dualTranspose ω) t = dotProduct ω (A t))
    (dilationCZEquiv : CZWindow d ≃ CZWindow d)
    (hdilationCZEquiv_toSignal : ∀ g : CZWindow d,
      (dilationCZEquiv g).toSignal =
        determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal) :
    MatrixBackedRationalDilation d where
  A := A
  dualTranspose := dualTranspose
  dualTranspose_pairing := hpairing
  base := canonicalBase A dualTranspose hpairing dilationCZEquiv hdilationCZEquiv_toSignal
  timeMap_eq := by
    intro x
    rfl
  freqMap_eq := by
    intro ω
    rfl
  dilationCZEquiv := dilationCZEquiv
  dilationCZEquiv_apply := by
    intro g
    rfl
  dilationCZEquiv_toSignal := hdilationCZEquiv_toSignal

/-- The L² dilation attached to the matrix-backed structure. -/
def matrixDilationL2 : SignalSpace d ≃ₗᵢ[ℂ] SignalSpace d :=
  M.base.dilationL2

theorem ofCanonicalL2_matrixDilationL2
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), dotProduct (dualTranspose ω) t = dotProduct ω (A t))
    (dilationCZEquiv : CZWindow d ≃ CZWindow d)
    (hdilationCZEquiv_toSignal : ∀ g : CZWindow d,
      (dilationCZEquiv g).toSignal =
        determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal) :
    (ofCanonicalL2 A dualTranspose hpairing dilationCZEquiv
      hdilationCZEquiv_toSignal).matrixDilationL2 =
      determinantNormalizedCompL2LinearIsometryEquiv A := by
  rfl

theorem matrixDilationL2_timeFreqShift
    (x ω : RealCoord d) (f : SignalSpace d) :
    M.matrixDilationL2 (timeFreqShiftL2 x ω f) =
      timeFreqShiftL2 (M.A.symm x) (M.dualTranspose ω) (M.matrixDilationL2 f) := by
  calc
    M.matrixDilationL2 (timeFreqShiftL2 x ω f) =
        timeFreqShiftL2 (M.base.timeMap x) (M.base.freqMap ω) (M.matrixDilationL2 f) :=
      M.base.dilation_timeFreqShift x ω f
    _ = timeFreqShiftL2 (M.A.symm x) (M.dualTranspose ω) (M.matrixDilationL2 f) := by
      rw [M.timeMap_eq x, M.freqMap_eq ω]

theorem matrixDilationL2_timeFreqShift_phaseMapInv
    (p : PhaseSpace d) (f : SignalSpace d) :
    M.matrixDilationL2
        (timeFreqShiftL2 (M.base.phaseMapInv p).1 (M.base.phaseMapInv p).2 f) =
      timeFreqShiftL2 p.1 p.2 (M.matrixDilationL2 f) :=
  M.base.dilation_timeFreqShift_phaseMapInv p f

/-- The `C_Z` window equivalence attached to the matrix-backed dilation. -/
def dilationCZEquiv' : CZWindow d ≃ CZWindow d :=
  M.dilationCZEquiv

theorem dilationCZEquiv'_apply (g : CZWindow d) :
    M.dilationCZEquiv' g = CZWindow.dilation M.base g := by
  simp [dilationCZEquiv', CZWindow.dilation, M.dilationCZEquiv_apply]

theorem dilationCZEquiv'_toSignal (g : CZWindow d) :
    (M.dilationCZEquiv' g).toSignal = M.matrixDilationL2 g.toSignal :=
  M.dilationCZEquiv_toSignal g

/-- Schwartz precomposition by an invertible linear coordinate map, with a nonzero scalar
normalization.  The scalar is represented as a unit because the inverse map must divide by it. -/
def schwartzScalePrecompEquiv (A : RealCoord d ≃L[ℝ] RealCoord d) (c : ℂˣ) :
    SchwartzMap (RealCoord d) ℂ ≃ SchwartzMap (RealCoord d) ℂ where
  toFun f := c • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f)
  invFun f := c⁻¹ • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm f)
  left_inv := by
    intro f
    ext t
    simp
  right_inv := by
    intro f
    ext t
    simp

theorem schwartzScalePrecompEquiv_apply (A : RealCoord d ≃L[ℝ] RealCoord d) (c : ℂˣ)
    (f : SchwartzMap (RealCoord d) ℂ) (t : RealCoord d) :
    schwartzScalePrecompEquiv A c f t = c • f (A t) := by
  rfl

theorem schwartzScalePrecompEquiv_symm_apply (A : RealCoord d ≃L[ℝ] RealCoord d) (c : ℂˣ)
    (f : SchwartzMap (RealCoord d) ℂ) (t : RealCoord d) :
    (schwartzScalePrecompEquiv A c).symm f t = c⁻¹ • f (A.symm t) := by
  rfl

/-- The canonical scaled Schwartz precomposition equivalence preserves the `L²` seminorm. -/
theorem eLpNorm_schwartzScalePrecompEquiv_canonical
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SchwartzMap (RealCoord d) ℂ) :
    MeasureTheory.eLpNorm
        (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f : RealCoord d → ℂ)
        (2 : ℝ≥0∞) MeasureTheory.volume =
      MeasureTheory.eLpNorm (fun t => f t) (2 : ℝ≥0∞) MeasureTheory.volume := by
  simpa [schwartzScalePrecompEquiv_apply, schwartzDilationScaleUnit_coe] using
    eLpNorm_schwartz_determinantNormalized_comp_continuousLinearEquiv A f

/-- The canonical scaled Schwartz precomposition agrees after `toLp` with the concrete
determinant-normalized L² precomposition equivalence. -/
theorem schwartzScalePrecompEquiv_toLp_canonical
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SchwartzMap (RealCoord d) ℂ) :
    (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f).toLp 2
        MeasureTheory.volume =
      determinantNormalizedCompL2LinearIsometryEquiv A (f.toLp 2 MeasureTheory.volume) := by
  let c : ℂ := ((Real.sqrt (abs (LinearMap.det A.toLinearMap)) : ℝ) : ℂ)
  apply MeasureTheory.Lp.ext
  have hmap :
      MeasureTheory.Measure.map A MeasureTheory.volume =
        ENNReal.ofReal ((abs (LinearMap.det A.toLinearMap))⁻¹) • MeasureTheory.volume :=
    continuousLinearEquiv_map_volume_eq_ofReal_inv_smul_volume A
  have hf_toLp_map :
      ↑↑(f.toLp 2 MeasureTheory.volume : SignalSpace d)
        =ᵐ[MeasureTheory.Measure.map A MeasureTheory.volume]
          fun t => (f : RealCoord d → ℂ) t := by
    rw [hmap]
    exact MeasureTheory.Measure.ae_smul_measure (SchwartzMap.coeFn_toLp _ _ _) _
  have hf_toLp_comp :
      (fun t : RealCoord d => (f.toLp 2 MeasureTheory.volume : SignalSpace d) (A t))
        =ᵐ[MeasureTheory.volume] fun t => (f : RealCoord d → ℂ) (A t) := by
    simpa [Function.comp_def] using
      MeasureTheory.ae_eq_comp A.continuous.aemeasurable hf_toLp_map
  have hleft :
      ↑↑(((schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f).toLp 2
        MeasureTheory.volume) : SignalSpace d)
        =ᵐ[MeasureTheory.volume] fun t => c * (f : RealCoord d → ℂ) (A t) := by
    refine (SchwartzMap.coeFn_toLp _ _ _).trans ?_
    filter_upwards with t
    simp [c, schwartzScalePrecompEquiv_apply, schwartzDilationScaleUnit_coe, Units.smul_def]
  have hright :
      ↑↑((determinantNormalizedCompL2LinearIsometryEquiv A
        (f.toLp 2 MeasureTheory.volume)) : SignalSpace d)
        =ᵐ[MeasureTheory.volume] fun t => c * (f : RealCoord d → ℂ) (A t) := by
    refine (coeFn_determinantNormalizedCompL2 A (f.toLp 2 MeasureTheory.volume)).trans ?_
    filter_upwards [hf_toLp_comp] with t ht
    simp [c, ht]
  exact hleft.trans hright.symm

/-- Pointwise reindexed summand for the raw Zak transform of the determinant-normalized Schwartz
precomposition. -/
theorem schwartzScalePrecompEquiv_coset_zak_summand
    (A : RealCoord d ≃L[ℝ] RealCoord d) (f : SchwartzMap (RealCoord d) ℂ)
    (x ω : RealCoord d) (ρ : RationalTimeQuotient A.symm)
    (s : rationalTimeIntersection A) :
    schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f
        (x - intVec (rationalTimeQuotientRep A.symm ρ +
          (((rationalTimeIntersectionSymmEquiv A).symm s : rationalTimeIntersection A.symm) :
            Fin d → ℤ))) *
        modulationPhase
          (intVec (rationalTimeQuotientRep A.symm ρ +
            (((rationalTimeIntersectionSymmEquiv A).symm s : rationalTimeIntersection A.symm) :
              Fin d → ℤ))) ω =
      determinantDilationScale A *
        modulationPhase (intVec (rationalTimeQuotientRep A.symm ρ)) ω *
          (f (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)) - intVec s) *
            twistPhase s (standardTransposeContinuousLinearEquiv A.symm ω)) := by
  rw [schwartzScalePrecompEquiv_apply]
  simp only [Units.smul_def, schwartzDilationScaleUnit_coe, determinantDilationScale, smul_eq_mul]
  rw [rationalTimeIntersectionSymmEquiv_source_arg]
  rw [rationalTimeIntersectionSymmEquiv_phase_factor]
  ring_nf

/-- Raw Zak formula for determinant-normalized Schwartz precomposition, reindexed into source
cosets and the target intersection subgroup.  The remaining conversion from the subgroup sum to
the finite character average is `tsum_rationalTimeIntersection_filter_eq_character_average`. -/
theorem zakRaw_schwartzScalePrecompEquiv_eq_finiteCosetDilationZakSchwartzSubgroup_of_summable
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d)
    (hsum : Summable fun n : Fin d → ℤ =>
      schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f (x - intVec n) *
        modulationPhase (intVec n) ω) :
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f) (x, ω) =
      finiteCosetDilationZakSchwartzSubgroup A hA f (x, ω) := by
  classical
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  let Df : SchwartzMap (RealCoord d) ℂ :=
    schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f
  let u : (Fin d → ℤ) → ℂ := fun n =>
    Df (x - intVec n) * modulationPhase (intVec n) ω
  have hsumu : Summable u := by
    simpa [u, Df] using hsum
  have hreindex := tsum_rationalTimeQuotient_symm_image_subgroup A u hsumu
  calc
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) Df (x, ω) =
        ∑' n : Fin d → ℤ, u n := by
      simp only [zakRaw, u, Df, lambdaOfInt_one]
      norm_num
      refine tsum_congr ?_
      intro n
      congr 1
      rw [modulationPhase]
      congr 1
      have hcast :
          ((2 * Real.pi * dotProduct (intVec n) ω : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * (dotProduct (intVec n) ω : ℂ) := by
        norm_num
      rw [hcast]
      ring
    _ = ∑ ρ : RationalTimeQuotient A.symm,
        ∑' s : rationalTimeIntersection A,
          u (rationalTimeQuotientRep A.symm ρ +
            (rationalTimeIntersectionSymmEquiv A).symm s) := by
      exact hreindex
    _ = ∑ ρ : RationalTimeQuotient A.symm,
        ∑' s : rationalTimeIntersection A,
          determinantDilationScale A *
            modulationPhase (intVec (rationalTimeQuotientRep A.symm ρ)) ω *
              (f (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)) - intVec s) *
                twistPhase s (standardTransposeContinuousLinearEquiv A.symm ω)) := by
      refine Finset.sum_congr rfl ?_
      intro ρ _hρ
      refine tsum_congr ?_
      intro s
      simpa [u, Df] using schwartzScalePrecompEquiv_coset_zak_summand A f x ω ρ s
    _ = determinantDilationScale A *
        ∑ ρ : RationalTimeQuotient A.symm,
          let r := rationalTimeQuotientRep A.symm ρ
          modulationPhase (intVec r) ω *
            ∑' s : rationalTimeIntersection A,
              f (A x - A (intVec r) - intVec s) *
                twistPhase s (standardTransposeContinuousLinearEquiv A.symm ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ρ _hρ
      rw [← tsum_mul_left]
      rw [← tsum_mul_left]
      refine tsum_congr ?_
      intro s
      ring_nf
    _ = finiteCosetDilationZakSchwartzSubgroup A hA f (x, ω) := by
      rfl

/-- The target-intersection subgroup sum of one Schwartz Zak series is the finite character
average of frequency-shifted ordinary Zak transforms. -/
theorem tsum_rationalTimeIntersection_schwartz_twist_eq_character_average_of_summable
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (f : SchwartzMap (RealCoord d) ℂ) (x η : RealCoord d)
    (hsumm : ∀ χ : RationalTimeCharacter A,
      Summable fun n : Fin d → ℤ =>
        χ (QuotientAddGroup.mk n : RationalTimeQuotient A) *
          (f (x - intVec n) * twistPhase n η)) :
    (∑' s : rationalTimeIntersection A, f (x - intVec s) * twistPhase s η) =
      (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ χ : RationalTimeCharacter A,
          zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
            (x, η + rationalCharacterFrequency A χ) := by
  classical
  let u : (Fin d → ℤ) → ℂ := fun n => f (x - intVec n) * twistPhase n η
  have hfilter := tsum_rationalTimeIntersection_filter_eq_character_average A u hsumm
  calc
    (∑' s : rationalTimeIntersection A, f (x - intVec s) * twistPhase s η) =
        ∑' n : Fin d → ℤ, if n ∈ rationalTimeIntersection A then u n else 0 := by
      change (∑' s : rationalTimeIntersection A, u s) =
        ∑' n : Fin d → ℤ, if n ∈ rationalTimeIntersection A then u n else 0
      simpa [Set.indicator] using
        (tsum_subtype (s := (rationalTimeIntersection A : Set (Fin d → ℤ))) (f := u))
    _ = (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ χ : RationalTimeCharacter A,
          ∑' n : Fin d → ℤ,
            χ (QuotientAddGroup.mk n : RationalTimeQuotient A) * u n := by
      exact hfilter
    _ = (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹ *
        ∑ χ : RationalTimeCharacter A,
          zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
            (x, η + rationalCharacterFrequency A χ) := by
      congr 1
      refine Finset.sum_congr rfl ?_
      intro χ _hχ
      simpa [u, twistPhase] using
        (zakRaw_one_frequency_shift_eq_character_weighted A χ f x η).symm

/-- The subgroup-sum and finite-character-average Schwartz representatives agree, assuming the
weighted ordinary Zak series are summable. -/
theorem finiteCosetDilationZakSchwartzSubgroup_eq_finiteCosetDilationZakSchwartz_of_summable
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d)
    (hsumm : ∀ (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A),
      Summable fun n : Fin d → ℤ =>
        χ (QuotientAddGroup.mk n : RationalTimeQuotient A) *
          (f (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)) - intVec n) *
            twistPhase n (standardTransposeContinuousLinearEquiv A.symm ω))) :
    finiteCosetDilationZakSchwartzSubgroup A hA f (x, ω) =
      finiteCosetDilationZakSchwartz A hA f (x, ω) := by
  classical
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Fintype (RationalTimeQuotient A.symm) :=
    rationalTimeQuotientFintype A.symm hA.symm
  letI : Finite (RationalTimeQuotient A) := by infer_instance
  let c : ℂ := (Nat.card (RationalTimeQuotient A) : ℂ)⁻¹
  let η : RealCoord d := standardTransposeContinuousLinearEquiv A.symm ω
  have hseries : ∀ ρ : RationalTimeQuotient A.symm,
      (∑' s : rationalTimeIntersection A,
        f (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)) - intVec s) *
          twistPhase s η) =
        c * ∑ χ : RationalTimeCharacter A,
          zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
            (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)),
              η + rationalCharacterFrequency A χ) := by
    intro ρ
    simpa [c, η] using
      tsum_rationalTimeIntersection_schwartz_twist_eq_character_average_of_summable
        A f (A x - A (intVec (rationalTimeQuotientRep A.symm ρ))) η (hsumm ρ)
  have hinner : ∀ ρ : RationalTimeQuotient A.symm,
      finiteCosetDilationZakSchwartzSubgroupSummand A f (x, ω) ρ =
        c * finiteCosetDilationZakSchwartzCharacterSummand A f (x, ω) ρ := by
    intro ρ
    simp [finiteCosetDilationZakSchwartzSubgroupSummand,
      finiteCosetDilationZakSchwartzCharacterSummand, hseries ρ, c, η]
    ring_nf
  calc
    finiteCosetDilationZakSchwartzSubgroup A hA f (x, ω) =
        determinantDilationScale A *
          ∑ ρ : RationalTimeQuotient A.symm,
            c * finiteCosetDilationZakSchwartzCharacterSummand A f (x, ω) ρ := by
      rw [finiteCosetDilationZakSchwartzSubgroup]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro ρ _hρ
      exact hinner ρ
    _ = determinantDilationScale A * c *
        ∑ ρ : RationalTimeQuotient A.symm,
          finiteCosetDilationZakSchwartzCharacterSummand A f (x, ω) ρ := by
      rw [mul_assoc, ← Finset.mul_sum]
    _ = finiteCosetDilationZakSchwartz A hA f (x, ω) := by
      rw [finiteCosetDilationZakSchwartz]

/-- Raw Zak formula for determinant-normalized Schwartz precomposition, reindexed into the
finite character-average representative. -/
theorem zakRaw_schwartzScalePrecompEquiv_eq_finiteCosetDilationZakSchwartz_of_summable
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d)
    (hsum : Summable fun n : Fin d → ℤ =>
      schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f (x - intVec n) *
        modulationPhase (intVec n) ω)
    (hsumm : ∀ (ρ : RationalTimeQuotient A.symm) (χ : RationalTimeCharacter A),
      Summable fun n : Fin d → ℤ =>
        χ (QuotientAddGroup.mk n : RationalTimeQuotient A) *
          (f (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)) - intVec n) *
            twistPhase n (standardTransposeContinuousLinearEquiv A.symm ω))) :
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f) (x, ω) =
      finiteCosetDilationZakSchwartz A hA f (x, ω) := by
  calc
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f) (x, ω) =
      finiteCosetDilationZakSchwartzSubgroup A hA f (x, ω) := by
        exact zakRaw_schwartzScalePrecompEquiv_eq_finiteCosetDilationZakSchwartzSubgroup_of_summable
          A hA f x ω hsum
    _ = finiteCosetDilationZakSchwartz A hA f (x, ω) := by
        exact finiteCosetDilationZakSchwartzSubgroup_eq_finiteCosetDilationZakSchwartz_of_summable
          A hA f x ω hsumm

/-- Schwartz functions are summable along the standard Zak time lattice. -/
theorem summable_schwartz_sub_lambda {q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    Summable fun n : Fin d → ℤ => f (x - lambdaOfInt hq n) := by
  letI : DiscreteTopology (timeLattice (d := d) hq) := by
    rw [timeLattice_eq_span_timeLatticeBasis (d := d) hq]
    infer_instance
  let fneg : SchwartzMap (RealCoord d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
  let fx : SchwartzMap (RealCoord d) ℂ := translateSchwartz x fneg
  have hfx : ∀ t : RealCoord d, fx t = f (x - t) := by
    intro t
    simp [fx, fneg, translateSchwartz_apply]
  have hcof :
      Tendsto ((↑) : timeLattice (d := d) hq → RealCoord d) cofinite (cocompact _) := by
    have hclosed : IsClosed (timeLattice (d := d) hq : Set (RealCoord d)) := by
      rw [← Submodule.coe_toAddSubgroup]
      exact AddSubgroup.isClosed_of_discrete
    exact hclosed.tendsto_coe_cofinite_of_isDiscrete
      (DiscreteTopology.isDiscrete (s := (timeLattice (d := d) hq : Set (RealCoord d))))
  have hbig :
      (fun v : timeLattice (d := d) hq => f (x - (v : RealCoord d))) =O[cofinite]
        (fun v => ‖(v : RealCoord d)‖ ^ (-(d + 1 : ℕ) : ℤ)) := by
    have hfx_big : fx =O[cocompact (RealCoord d)]
        (fun t => ‖t‖ ^ (-(d + 1 : ℕ) : ℤ)) :=
      fx.isBigO_cocompact_zpow (-(d + 1 : ℕ) : ℤ)
    exact (hfx_big.comp_tendsto hcof).congr
      (fun v => hfx (v : RealCoord d))
      (fun _ => rfl)
  have hsumL : Summable (fun v : timeLattice (d := d) hq => f (x - (v : RealCoord d))) := by
    refine summable_of_isBigO ?_ hbig
    have hfinrank_le : Module.finrank ℤ (timeLattice (d := d) hq) ≤ d := by
      rw [timeLattice_eq_span_timeLatticeBasis (d := d) hq]
      refine (finrank_span_le_card (R := ℤ)
        (s := Set.range
          (fun i : Fin d => (timeLatticeBasis (d := d) hq i : RealCoord d)))).trans ?_
      have hcard :
          (Finset.image
            (fun i : Fin d => if (i : ℕ) + 1 = d then Pi.single i (q : ℝ) else Pi.single i (1 : ℝ))
            Finset.univ).card = d := by
        simpa using Finset.card_image_of_injective
          (s := Finset.univ)
          (f := fun i : Fin d => (timeLatticeBasis (d := d) hq i : RealCoord d))
          (timeLatticeBasis (d := d) hq).injective
      simp [hcard]
    exact ZLattice.summable_norm_zpow (L := timeLattice (d := d) hq)
      (-(d + 1 : ℕ) : ℤ) (by
        have hlt : Module.finrank ℤ (timeLattice (d := d) hq) < d + 1 :=
          lt_of_le_of_lt hfinrank_le (Nat.lt_succ_self d)
        have hlt' : (Module.finrank ℤ (timeLattice (d := d) hq) : ℤ) < d + 1 := by
          exact_mod_cast hlt
        simpa using neg_lt_neg hlt')
  simpa using (lambdaOfIntTimeLatticeEquiv (d := d) hq).summable_iff.mpr hsumL

/-- Multiplying a Schwartz integer-lattice translate by a Zak twist phase preserves summability. -/
theorem summable_schwartz_twist_terms
    (f : SchwartzMap (RealCoord d) ℂ) (x η : RealCoord d) :
    Summable fun n : Fin d → ℤ => f (x - intVec n) * twistPhase n η := by
  have hsumNorm : Summable fun n : Fin d → ℤ => ‖f (x - intVec n)‖ := by
    simpa [lambdaOfInt_one] using
      (summable_schwartz_sub_lambda (d := d) (q := 1) (by norm_num) f x).norm
  refine Summable.of_norm_bounded hsumNorm ?_
  intro n
  rw [norm_mul, norm_twistPhase, mul_one]

/-- Multiplying a Schwartz Zak summand by a finite rational character preserves summability. -/
theorem summable_rationalCharacter_schwartz_twist_terms
    (A : RealCoord d ≃L[ℝ] RealCoord d) [Finite (RationalTimeQuotient A)]
    (χ : RationalTimeCharacter A) (f : SchwartzMap (RealCoord d) ℂ) (x η : RealCoord d) :
    Summable fun n : Fin d → ℤ =>
      χ (QuotientAddGroup.mk n : RationalTimeQuotient A) *
        (f (x - intVec n) * twistPhase n η) := by
  have hsumNorm : Summable fun n : Fin d → ℤ => ‖f (x - intVec n)‖ := by
    simpa [lambdaOfInt_one] using
      (summable_schwartz_sub_lambda (d := d) (q := 1) (by norm_num) f x).norm
  refine Summable.of_norm_bounded hsumNorm ?_
  intro n
  rw [norm_mul, norm_mul, AddChar.norm_apply, norm_twistPhase, one_mul, mul_one]

/-- Multiplying a Schwartz integer-lattice translate by a modulation phase preserves summability. -/
theorem summable_schwartz_modulation_terms
    (f : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d) :
    Summable fun n : Fin d → ℤ => f (x - intVec n) * modulationPhase (intVec n) ω := by
  have hsumNorm : Summable fun n : Fin d → ℤ => ‖f (x - intVec n)‖ := by
    simpa [lambdaOfInt_one] using
      (summable_schwartz_sub_lambda (d := d) (q := 1) (by norm_num) f x).norm
  refine Summable.of_norm_bounded hsumNorm ?_
  intro n
  rw [norm_mul, norm_modulationPhase, mul_one]

/-- Raw Zak formula for determinant-normalized Schwartz precomposition, reindexed into the
finite character-average representative. -/
theorem zakRaw_schwartzScalePrecompEquiv_eq_finiteCosetDilationZakSchwartz
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d) :
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f) (x, ω) =
      finiteCosetDilationZakSchwartz A hA f (x, ω) := by
  classical
  letI : Fintype (RationalTimeQuotient A) := rationalTimeQuotientFintype A hA
  letI : Finite (RationalTimeQuotient A) := by infer_instance
  refine zakRaw_schwartzScalePrecompEquiv_eq_finiteCosetDilationZakSchwartz_of_summable
    A hA f x ω ?_ ?_
  · exact summable_schwartz_modulation_terms
      (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f) x ω
  · intro ρ χ
    exact summable_rationalCharacter_schwartz_twist_terms A χ f
      (A x - A (intVec (rationalTimeQuotientRep A.symm ρ)))
      (standardTransposeContinuousLinearEquiv A.symm ω)

/-- L² Zak formula for determinant-normalized rational dilation on Schwartz inputs. -/
theorem zakL2_determinantNormalizedCompL2_schwartz_ae_eq_finiteCosetDilationZakSchwartz
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (f : SchwartzMap (RealCoord d) ℂ) :
    (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (determinantNormalizedCompL2LinearIsometryEquiv A
          (f.toLp 2 MeasureTheory.volume)) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z =>
          finiteCosetDilationZakSchwartz A hA f
            (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have htoLp := schwartzScalePrecompEquiv_toLp_canonical A f
  have hzak := zakL2_eq_zakTorus_ae (d := d) (q := 1) hq hd
    (schwartzScalePrecompEquiv A (schwartzDilationScaleUnit A) f)
  rw [htoLp] at hzak
  refine hzak.trans ?_
  filter_upwards with z
  exact zakRaw_schwartzScalePrecompEquiv_eq_finiteCosetDilationZakSchwartz
    A hA f (phaseRep hq z).1 (phaseRep hq z).2

private theorem zakRaw_one_quasiperiodic_local
    (f : SchwartzMap (RealCoord d) ℂ) :
    IsZakQuasiperiodic
      (zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f) := by
  intro n m p
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases p with ⟨x, ω⟩
  change zakRaw hq f (x + intVec n, ω + intVec m) =
    twistPhase n ω * zakRaw hq f (x, ω)
  calc
    zakRaw hq f (x + intVec n, ω + intVec m) =
        zakRaw hq f (x + intVec n, ω) := by
      simpa [muOfInt_one] using
        zakRaw_shift_freq (d := d) (q := 1) hq f m (x + intVec n) ω
    _ = twistPhase n ω * zakRaw hq f (x, ω) := by
      simpa [lambdaOfInt_one, twistPhase] using
        zakRaw_shift_time (d := d) (q := 1) hq f n x ω

private def schwartzRawCZWindow
    (f : SchwartzMap (RealCoord d) ℂ) : CZWindow d where
  toSignal := f.toLp 2 MeasureTheory.volume
  Z := zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
  continuous_Z := (zakRaw_contDiff (d := d) (q := 1)
    (show 0 < (1 : ℕ) by norm_num) f).continuous
  quasiperiodic_Z := zakRaw_one_quasiperiodic_local f
  zak_ae_eq := by
    intro hd
    let hq : 0 < (1 : ℕ) := by norm_num
    simpa [zakTorus, hq] using zakL2_eq_zakTorus_ae (d := d) (q := 1) hq hd f

/-- If a bundled `CZWindow` uses the raw Zak transform of a Schwartz function as representative,
then the existing `CZWindow` finite-coset representative is the Schwartz finite-coset
representative. -/
theorem finiteCosetDilationZak_eq_finiteCosetDilationZakSchwartz_of_Z_eq_zakRaw
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A)
    (f : SchwartzMap (RealCoord d) ℂ) (g : CZWindow d)
    (hZ : g.Z = zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f) :
    finiteCosetDilationZak A hA g = finiteCosetDilationZakSchwartz A hA f := by
  classical
  funext p
  unfold finiteCosetDilationZak finiteCosetDilationZakSchwartz
    finiteCosetDilationZakSchwartzCharacterSummand
  simp [hZ]

/-- L² rational-dilation Zak formula for a `CZWindow` presented by a Schwartz raw Zak transform. -/
theorem zakL2_determinantNormalizedCompL2_schwartzCZ_ae_eq_finiteCosetDilationZak
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (f : SchwartzMap (RealCoord d) ℂ)
    (g : CZWindow d)
    (htoSignal : g.toSignal = f.toLp 2 MeasureTheory.volume)
    (hZ : g.Z = zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f) :
    (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z =>
          finiteCosetDilationZak A hA g
            (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
  rw [htoSignal]
  have hsch :=
    zakL2_determinantNormalizedCompL2_schwartz_ae_eq_finiteCosetDilationZakSchwartz
      hd A hA f
  refine hsch.trans ?_
  have hfinite :=
    finiteCosetDilationZak_eq_finiteCosetDilationZakSchwartz_of_Z_eq_zakRaw A hA f g hZ
  filter_upwards with z
  exact (congrFun hfinite
    (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z)).symm

/-- `L²` equality form of the rational-dilation Zak formula for a `CZWindow` presented by a
Schwartz raw Zak transform. -/
theorem zakL2_determinantNormalizedCompL2_schwartzCZ_eq_finiteCosetDilationZakLp
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (f : SchwartzMap (RealCoord d) ℂ)
    (g : CZWindow d)
    (htoSignal : g.toSignal = f.toLp 2 MeasureTheory.volume)
    (hZ : g.Z = zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f) :
    zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (determinantNormalizedCompL2LinearIsometryEquiv A g.toSignal) =
      finiteCosetDilationZakLp A hA g := by
  apply MeasureTheory.Lp.ext
  exact
    (zakL2_determinantNormalizedCompL2_schwartzCZ_ae_eq_finiteCosetDilationZak
      hd A hA f g htoSignal hZ).trans
      (finiteCosetDilationZakLp_ae_eq A hA g).symm

/-- On Schwartz inputs, determinant-normalized rational dilation is implemented on the Zak side by
the continuous finite-coset operator. -/
theorem zakL2_determinantNormalizedCompL2_schwartz_eq_rationalDilationZakL2Operator
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (f : SchwartzMap (RealCoord d) ℂ) :
    zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (determinantNormalizedCompL2LinearIsometryEquiv A
          (f.toLp 2 MeasureTheory.volume)) =
      rationalDilationZakL2Operator A hA
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
          (f.toLp 2 MeasureTheory.volume)) := by
  let g : CZWindow d := schwartzRawCZWindow f
  have hleft :
      zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
          (determinantNormalizedCompL2LinearIsometryEquiv A
            (f.toLp 2 MeasureTheory.volume)) =
        finiteCosetDilationZakLp A hA g := by
    simpa [g, schwartzRawCZWindow] using
      zakL2_determinantNormalizedCompL2_schwartzCZ_eq_finiteCosetDilationZakLp
        (d := d) hd A hA f g rfl rfl
  have hright :
      rationalDilationZakL2Operator A hA
          (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
            (f.toLp 2 MeasureTheory.volume)) =
        finiteCosetDilationZakLp A hA g := by
    simpa [g, schwartzRawCZWindow] using
      rationalDilationZakL2Operator_zakL2_eq_finiteCosetDilationZakLp
        (d := d) hd A hA g
  exact hleft.trans hright.symm

/-- Determinant-normalized rational dilation is implemented on the Zak side by the continuous
finite-coset operator, for every `L²` signal. -/
theorem zakL2_determinantNormalizedCompL2_eq_rationalDilationZakL2Operator
    (hd : 0 < d) (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hA : HasRationalCoordinateMatrix A) (f : SignalSpace d) :
    zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (determinantNormalizedCompL2LinearIsometryEquiv A f) =
      rationalDilationZakL2Operator A hA
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f) := by
  let p : SignalSpace d → Prop := fun f =>
    zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (determinantNormalizedCompL2LinearIsometryEquiv A f) =
      rationalDilationZakL2Operator A hA
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f)
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · change Continuous
        (fun y : SignalSpace d =>
          zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
            (determinantNormalizedCompL2LinearIsometryEquiv A y))
      exact (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).continuous.comp
        (determinantNormalizedCompL2LinearIsometryEquiv A).continuous
    · change Continuous
        (fun y : SignalSpace d =>
          rationalDilationZakL2Operator A hA
            (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd y))
      exact (rationalDilationZakL2Operator A hA).continuous.comp
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).continuous
  · intro g
    exact zakL2_determinantNormalizedCompL2_schwartz_eq_rationalDilationZakL2Operator
      (d := d) hd A hA g

/-- Determinant-normalized coordinate dilation by a rational invertible matrix preserves `C_Z`
windows. -/
theorem hasDeterminantNormalizedCZRepresentative_of_rational
    (A : RealCoord d ≃L[ℝ] RealCoord d) (hA : HasRationalCoordinateMatrix A) :
    HasDeterminantNormalizedCZRepresentative A := by
  intro g
  refine ⟨finiteCosetDilationZak A hA g,
    finiteCosetDilationZak_continuous A hA g,
    finiteCosetDilationZak_quasiperiodic A hA g, ?_⟩
  intro hd
  rw [zakL2_determinantNormalizedCompL2_eq_rationalDilationZakL2Operator
    (d := d) hd A hA g.toSignal]
  rw [rationalDilationZakL2Operator_zakL2_eq_finiteCosetDilationZakLp
    (d := d) hd A hA g]
  exact finiteCosetDilationZakLp_ae_eq A hA g

theorem schwartzScalePrecompEquiv_timeFreqShift
    (c : ℂˣ) (x ω : RealCoord d) (f : SchwartzMap (RealCoord d) ℂ) :
    schwartzScalePrecompEquiv M.A c (timeFreqShiftSchwartz x ω f) =
      timeFreqShiftSchwartz (M.A.symm x) (M.dualTranspose ω)
        (schwartzScalePrecompEquiv M.A c f) := by
  ext t
  simp [schwartzScalePrecompEquiv_apply, timeFreqShiftSchwartz, modulateSchwartz_apply,
    translateSchwartz_apply, modulationPhase, M.dualTranspose_pairing, map_sub, Units.smul_def,
    mul_assoc, mul_comm]

/-- Forget matrix-specific data and retain the abstract invertible rational dilation. -/
def toInvertibleRationalCoordinateDilation : InvertibleRationalCoordinateDilation d where
  base := M.base
  dilationCZEquiv := M.dilationCZEquiv
  dilationCZEquiv_apply := M.dilationCZEquiv_apply
  dilationCZEquiv_toSignal := M.dilationCZEquiv_toSignal

end MatrixBackedRationalDilation

namespace CZWindow

/-- The continuous Zak representative stored in a `CZWindow` is uniquely determined by the
underlying signal. -/
theorem Z_eq_of_toSignal_eq {d : ℕ} (hd : 0 < d) {g h : CZWindow d}
    (hsignal : g.toSignal = h.toSignal) :
    g.Z = h.Z := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have hzak :
      zakL2 (d := d) (q := 1) hq hd g.toSignal =
        zakL2 (d := d) (q := 1) hq hd h.toSignal := by
    rw [hsignal]
  have hzak_fun :
      ((zakL2 (d := d) (q := 1) hq hd g.toSignal : ZakCodomain d) :
          PhaseTorus d → ℂ) =
        ((zakL2 (d := d) (q := 1) hq hd h.toSignal : ZakCodomain d) :
          PhaseTorus d → ℂ) := by
    rw [hzak]
  have hae :
      (fun z : PhaseTorus d => g.Z (phaseRep (d := d) hq z))
        =ᵐ[phaseTorusMeasure d]
          fun z : PhaseTorus d => h.Z (phaseRep (d := d) hq z) := by
    exact (g.zak_ae_eq hd).symm.trans
      ((Filter.EventuallyEq.of_eq hzak_fun).trans (h.zak_ae_eq hd))
  exact MatrixBackedRationalDilation.IsZakQuasiperiodic.eq_of_eqOn_fundamental_one
    g.quasiperiodic_Z h.quasiperiodic_Z
    (MatrixBackedRationalDilation.continuous_eqOn_fundamental_of_phaseRep_ae_eq hq
      g.continuous_Z h.continuous_Z hae)

end CZWindow

end

end Common
end SchwartzGaborFrames
