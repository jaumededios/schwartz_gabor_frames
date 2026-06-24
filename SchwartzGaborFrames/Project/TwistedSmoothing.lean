/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.QuasiperiodicCommonZero
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Project/TwistedSmoothing

Integral smoothing operators that preserve the twisted-periodicity law.

This file proves the algebraic/equivariant part of the continuous-to-smooth strategy.  Ordinary
ambient smoothing does not preserve `IsTwistedPeriodic`; the frequency smoothing below includes the
magnetic phase factor needed to commute with the twist.

The analytic convergence and smoothness estimates for these operators are intentionally separate:
the declarations here establish that the proposed operators have the right symmetry before those
harder estimates are formalized.
-/

namespace SchwartzGaborFrames
namespace Project

open Common Filter MeasureTheory
open scoped Real Complex Convolution Topology

noncomputable section

/-- Complex scalar multiplication as a real continuous bilinear map. -/
private def complexScalarCLM {d : ℕ} :
    ℂ →L[ℝ] ComplexCoord d →L[ℝ] ComplexCoord d :=
  @ContinuousLinearMap.lsmul ℝ (ComplexCoord d) _ _ _ ℂ _ _ _ _
    (Pi.isScalarTower : IsScalarTower ℝ ℂ (ComplexCoord d))

@[simp] private theorem complexScalarCLM_apply {d : ℕ} (c : ℂ) (v : ComplexCoord d) :
    complexScalarCLM c v = c • v := by
  change ((@ContinuousLinearMap.lsmul ℝ (ComplexCoord d) _ _ _ ℂ _ _ _ _
    (Pi.isScalarTower : IsScalarTower ℝ ℂ (ComplexCoord d))) c) v = c • v
  rw [@ContinuousLinearMap.lsmul_apply ℝ (ComplexCoord d) _ _ _ ℂ _ _ _ _
    (Pi.isScalarTower : IsScalarTower ℝ ℂ (ComplexCoord d))]

private theorem ofReal_mul_smul_complexCoord {d : ℕ}
    (a : ℝ) (c : ℂ) (v : ComplexCoord d) :
    ((a : ℂ) * c) • v = a • (c • v) := by
  ext i
  simp [mul_assoc]

/-- Smoothness of the real dot-product with a fixed vector. -/
private theorem dotProduct_const_contDiff {d : ℕ} (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun η : RealCoord d => Common.dotProduct x η) := by
  unfold Common.dotProduct
  refine ContDiff.sum ?_
  intro i _hi
  simpa using (contDiff_const.mul (contDiff_apply ℝ ℝ i))

/-- A compactly-supported real kernel remains compactly supported after coercion to `ℂ`. -/
private theorem hasCompactSupport_ofReal {d : ℕ} {φ : RealCoord d → ℝ}
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun η : RealCoord d => (φ η : ℂ)) := by
  rcases exists_compact_iff_hasCompactSupport.2 hφ with ⟨K, hK, hKzero⟩
  refine HasCompactSupport.intro hK ?_
  intro η hη
  simp [hKzero η hη]

/-- Smoothness of a real kernel after coercion to `ℂ`. -/
private theorem contDiff_ofReal {d : ℕ} {φ : RealCoord d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞)) φ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun η : RealCoord d => (φ η : ℂ)) := by
  simpa using Complex.ofRealCLM.contDiff.comp hφ

private theorem integrable_of_hasCompactSupport_contDiff {d : ℕ} {φ : RealCoord d → ℝ}
    (hφcomp : HasCompactSupport φ) (hφsmooth : ContDiff ℝ ((⊤ : ℕ∞)) φ) :
    Integrable φ :=
  hφsmooth.continuous.integrable_of_hasCompactSupport hφcomp

/-- Product Lebesgue measure on phase space, used when applying convolution theorems directly on
`RealCoord d × RealCoord d`. -/
def phaseVolume (d : ℕ) : MeasureTheory.Measure (PhaseSpace d) :=
  Measure.prod (volume : MeasureTheory.Measure (RealCoord d))
    (volume : MeasureTheory.Measure (RealCoord d))

instance phaseVolume_isAddLeftInvariant (d : ℕ) :
    (phaseVolume d).IsAddLeftInvariant := by
  dsimp [phaseVolume]
  infer_instance

instance phaseVolume_isAddHaarMeasure (d : ℕ) :
    (phaseVolume d).IsAddHaarMeasure := by
  dsimp [phaseVolume]
  exact Measure.prod.instIsAddHaarMeasure (volume : MeasureTheory.Measure (RealCoord d))
    (volume : MeasureTheory.Measure (RealCoord d))

instance phaseVolume_isNegInvariant (d : ℕ) :
    (phaseVolume d).IsNegInvariant := by
  constructor
  unfold Measure.neg phaseVolume
  change Measure.map (Prod.map Neg.neg Neg.neg) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map]
  · simp
  · fun_prop
  · fun_prop

/-- Time-coordinate convolution integrand.  Time smoothing alone preserves the twist law. -/
def timeSmoothIntegrand {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (φ : RealCoord d → ℝ) (p : PhaseSpace d) (ξ : RealCoord d) : ComplexCoord d :=
  (φ ξ : ℂ) • F (p.1 - ξ, p.2)

theorem timeSmoothIntegrand_twist {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (φ : RealCoord d → ℝ) (n m : Fin d → ℤ)
    (p : PhaseSpace d) (ξ : RealCoord d) :
    timeSmoothIntegrand F φ (phaseShift n m p) ξ =
      twistPhase n p.2 • timeSmoothIntegrand F φ p ξ := by
  unfold timeSmoothIntegrand
  rw [show F ((phaseShift n m p).1 - ξ, (phaseShift n m p).2) =
      twistPhase n p.2 • F (p.1 - ξ, p.2) by
    convert hF n m (p.1 - ξ, p.2) using 2
    ext i <;> simp [phaseShift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]]
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem norm_timeSmoothIntegrand {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (φ : RealCoord d → ℝ) (p : PhaseSpace d) (ξ : RealCoord d) :
    ‖timeSmoothIntegrand F φ p ξ‖ = ‖φ ξ‖ * ‖F (p.1 - ξ, p.2)‖ := by
  unfold timeSmoothIntegrand
  rw [norm_smul]
  simp

theorem integrable_timeSmoothIntegrand {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    {φ : RealCoord d → ℝ} (hφ : Integrable φ) (p : PhaseSpace d) :
    Integrable (fun ξ => timeSmoothIntegrand F φ p ξ) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_twisted hcont hperiod
  have hmap : Continuous (fun ξ : RealCoord d => (p.1 - ξ, p.2)) := by
    fun_prop
  have hFmeas :
      AEStronglyMeasurable (fun ξ : RealCoord d => F (p.1 - ξ, p.2)) volume :=
    (hcont.comp hmap).aestronglyMeasurable
  have hbound : ∀ᵐ ξ ∂(volume : MeasureTheory.Measure (RealCoord d)),
      ‖F (p.1 - ξ, p.2)‖ ≤ C :=
    Filter.Eventually.of_forall fun ξ => hC (p.1 - ξ, p.2)
  simpa [timeSmoothIntegrand] using
    (hφ.ofReal (𝕜 := ℂ)).smul_bdd C hFmeas hbound

/-- Time-coordinate smoothing by a scalar kernel. -/
def timeSmooth {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (φ : RealCoord d → ℝ) : PhaseSpace d → ComplexCoord d :=
  fun p => ∫ ξ, timeSmoothIntegrand F φ p ξ

theorem timeSmooth_twistedPeriodic {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (φ : RealCoord d → ℝ) :
    IsTwistedPeriodic (timeSmooth F φ) := by
  intro n m p
  unfold timeSmooth
  calc
    (∫ ξ, timeSmoothIntegrand F φ (phaseShift n m p) ξ) =
        ∫ ξ, twistPhase n p.2 • timeSmoothIntegrand F φ p ξ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ =>
        timeSmoothIntegrand_twist hF φ n m p ξ
    _ = twistPhase n p.2 • ∫ ξ, timeSmoothIntegrand F φ p ξ := by
      rw [integral_smul]

theorem timeSmooth_continuous {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    {φ : RealCoord d → ℝ} (hφ : Integrable φ) :
    Continuous (timeSmooth F φ) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_twisted hcont hperiod
  let bound : RealCoord d → ℝ := fun ξ => max C 0 * ‖φ ξ‖
  have hbound_int : Integrable bound :=
    hφ.norm.const_mul (max C 0)
  have hmeas : ∀ p : PhaseSpace d,
      AEStronglyMeasurable (fun ξ => timeSmoothIntegrand F φ p ξ) volume := by
    intro p
    exact (integrable_timeSmoothIntegrand hcont hperiod hφ p).aestronglyMeasurable
  have hbound : ∀ p : PhaseSpace d,
      ∀ᵐ ξ ∂(volume : MeasureTheory.Measure (RealCoord d)),
        ‖timeSmoothIntegrand F φ p ξ‖ ≤ bound ξ := by
    intro p
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_timeSmoothIntegrand]
    have hle :
        ‖φ ξ‖ * ‖F (p.1 - ξ, p.2)‖ ≤ ‖φ ξ‖ * max C 0 :=
      mul_le_mul_of_nonneg_left
        ((hC (p.1 - ξ, p.2)).trans (le_max_left C 0)) (norm_nonneg (φ ξ))
    simpa [bound, mul_comm] using hle
  have hcont_integrand : ∀ᵐ ξ ∂(volume : MeasureTheory.Measure (RealCoord d)),
      Continuous fun p : PhaseSpace d => timeSmoothIntegrand F φ p ξ := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    unfold timeSmoothIntegrand
    fun_prop
  unfold timeSmooth
  exact continuous_of_dominated hmeas hbound hbound_int hcont_integrand

/-- With a compactly supported smooth time kernel, time smoothing is smooth in each time slice. -/
theorem timeSmooth_time_slice_contDiff {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) {φ : RealCoord d → ℝ} (hφcomp : HasCompactSupport φ)
    (hφsmooth : ContDiff ℝ ((⊤ : ℕ∞)) φ) (ω : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun x : RealCoord d => timeSmooth F φ (x, ω)) := by
  have hsliceCont : Continuous (fun x : RealCoord d => F (x, ω)) := by
    fun_prop
  have hconv : ContDiff ℝ ((⊤ : ℕ∞))
      (φ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ComplexCoord d →L[ℝ] ComplexCoord d), volume]
        (fun x : RealCoord d => F (x, ω))) :=
    hφcomp.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ComplexCoord d →L[ℝ] ComplexCoord d)
      hφsmooth hsliceCont.locallyIntegrable
  simpa [timeSmooth, timeSmoothIntegrand, MeasureTheory.convolution_def] using hconv

/-- Normalized bump time smoothing is smooth in each time slice. -/
theorem timeSmooth_time_slice_contDiff_normedBump {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d} (hcont : Continuous F)
    (φ : ContDiffBump (0 : RealCoord d)) (ω : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞))
      (fun x : RealCoord d => timeSmooth F (φ.normed volume) (x, ω)) :=
  timeSmooth_time_slice_contDiff hcont φ.hasCompactSupport_normed φ.contDiff_normed ω

/-- Normalized bump time kernels converge pointwise to the original continuous map. -/
theorem timeSmooth_tendsto_of_contDiffBump {d : ℕ} {ι : Type}
    {φ : ι → ContDiffBump (0 : RealCoord d)} {l : Filter ι}
    {F : PhaseSpace d → ComplexCoord d}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hcont : Continuous F)
    (p : PhaseSpace d) :
    Tendsto (fun i => timeSmooth F ((φ i).normed volume) p) l (𝓝 (F p)) := by
  have hsliceCont : Continuous (fun x : RealCoord d => F (x, p.2)) := by
    fun_prop
  have ht := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : MeasureTheory.Measure (RealCoord d))) hφ hsliceCont p.1
  simpa [timeSmooth, timeSmoothIntegrand, MeasureTheory.convolution_def] using ht

/-- Quantitative bump estimate for time smoothing at one phase-space point. -/
theorem dist_timeSmooth_normedBump_le {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (φ : ContDiffBump (0 : RealCoord d))
    {p : PhaseSpace d} {ε : ℝ}
    (hε : ∀ x ∈ Metric.ball p.1 φ.rOut, dist (F (x, p.2)) (F p) ≤ ε) :
    dist (timeSmooth F (φ.normed volume) p) (F p) ≤ ε := by
  let g : RealCoord d → ComplexCoord d := fun x => F (x, p.2)
  have hgcont : Continuous g := by
    fun_prop
  have hdist :
      dist ((φ.normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ComplexCoord d →L[ℝ] ComplexCoord d), volume] g) p.1)
        (g p.1) ≤ ε :=
    φ.dist_normed_convolution_le (μ := (volume : MeasureTheory.Measure (RealCoord d)))
      hgcont.aestronglyMeasurable hε
  simpa [timeSmooth, timeSmoothIntegrand, g, MeasureTheory.convolution_def] using hdist

/-- Magnetic phase identity used by frequency smoothing. -/
theorem freqSmooth_phase_factor {d : ℕ} (n m : Fin d → ℤ)
    (p : PhaseSpace d) (η : RealCoord d) :
    Complex.exp
        (2 * Real.pi * Complex.I * (Common.dotProduct (phaseShift n m p).1 η : ℂ)) *
      twistPhase n (p.2 - η) =
        twistPhase n p.2 *
          Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ)) := by
  unfold twistPhase
  have hdot :
      (Common.dotProduct (phaseShift n m p).1 η : ℂ) +
          (Common.dotProduct (intVec n) (p.2 - η) : ℂ) =
        (Common.dotProduct (intVec n) p.2 : ℂ) +
          (Common.dotProduct p.1 η : ℂ) := by
    have hreal :
        Common.dotProduct (phaseShift n m p).1 η +
            Common.dotProduct (intVec n) (p.2 - η) =
          Common.dotProduct (intVec n) p.2 + Common.dotProduct p.1 η := by
      unfold Common.dotProduct phaseShift
      simp [Finset.sum_add_distrib, add_mul, mul_sub]
      ring
    exact_mod_cast hreal
  rw [← Complex.exp_add]
  rw [← Complex.exp_add]
  congr 1
  calc
    2 * Real.pi * Complex.I * (Common.dotProduct (phaseShift n m p).1 η : ℂ) +
        2 * Real.pi * Complex.I * (Common.dotProduct (intVec n) (p.2 - η) : ℂ)
        = 2 * Real.pi * Complex.I *
            ((Common.dotProduct (phaseShift n m p).1 η : ℂ) +
              (Common.dotProduct (intVec n) (p.2 - η) : ℂ)) := by ring
    _ = 2 * Real.pi * Complex.I *
            ((Common.dotProduct (intVec n) p.2 : ℂ) +
              (Common.dotProduct p.1 η : ℂ)) := by rw [hdot]
    _ = 2 * Real.pi * Complex.I * (Common.dotProduct (intVec n) p.2 : ℂ) +
        2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ) := by ring

/-- The carrier being averaged by magnetic smoothing, normalized so it equals `F p` at `t = p`. -/
def magneticCarrier {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (p t : PhaseSpace d) : ComplexCoord d :=
  Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - t.2) : ℂ)) • F t

/-- Local coordinates for the magnetic carrier near the diagonal. -/
def magneticCarrierLocal {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (p u : PhaseSpace d) : ComplexCoord d :=
  magneticCarrier F p (p + u)

theorem magneticCarrierLocal_zero {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (p : PhaseSpace d) :
    magneticCarrierLocal F p 0 = F p := by
  simp [magneticCarrierLocal, magneticCarrier, Common.dotProduct]

theorem magneticCarrierLocal_continuous {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) :
    Continuous (fun z : PhaseSpace d × PhaseSpace d => magneticCarrierLocal F z.1 z.2) := by
  have hdot : Continuous fun z : PhaseSpace d × PhaseSpace d =>
      Common.dotProduct z.1.1 (z.1.2 - (z.1 + z.2).2) := by
    unfold Common.dotProduct
    refine continuous_finset_sum _ ?_
    intro i _hi
    fun_prop
  have hphase : Continuous fun z : PhaseSpace d × PhaseSpace d =>
      Complex.exp (2 * Real.pi * Complex.I *
        (Common.dotProduct z.1.1 (z.1.2 - (z.1 + z.2).2) : ℂ)) := by
    fun_prop
  have harg : Continuous fun z : PhaseSpace d × PhaseSpace d => z.1 + z.2 := by
    fun_prop
  exact hphase.smul (hcont.comp harg)

/-- Uniform local control of the magnetic carrier over the compact standard phase cube. -/
theorem exists_radius_magneticCarrierLocal_dist_lt {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d} (hcont : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ p ∈ standardClosedPhaseCube d, ∀ u : PhaseSpace d,
        dist u 0 < δ → dist (magneticCarrierLocal F p u) (F p) < ε := by
  let K : Set (PhaseSpace d × PhaseSpace d) :=
    standardClosedPhaseCube d ×ˢ Metric.closedBall (0 : PhaseSpace d) 1
  have hK : IsCompact K :=
    (isCompact_standardClosedPhaseCube (d := d)).prod
      (isCompact_closedBall (0 : PhaseSpace d) 1)
  have hcontOn : ContinuousOn (fun z : PhaseSpace d × PhaseSpace d =>
      magneticCarrierLocal F z.1 z.2) K :=
    (magneticCarrierLocal_continuous hcont).continuousOn
  have hUC := hK.uniformContinuousOn_of_continuous hcontOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ0, hδ0pos, hδ0⟩ := hUC ε hε
  refine ⟨min δ0 (1 / 2), lt_min hδ0pos (by norm_num), ?_, ?_⟩
  · nlinarith [min_le_right δ0 (1 / 2)]
  intro p hp u hu
  have hδle : min δ0 (1 / 2) ≤ δ0 := min_le_left _ _
  have hdist_u_δ0 : dist u 0 < δ0 := lt_of_lt_of_le hu hδle
  have hdist_u_one : dist u 0 ≤ 1 := by
    have hhalf : min δ0 (1 / 2) ≤ (1 : ℝ) := by
      nlinarith [min_le_right δ0 (1 / 2)]
    exact (le_of_lt hu).trans hhalf
  have hz : (p, u) ∈ K := by
    constructor
    · exact hp
    · simpa [Metric.mem_closedBall, dist_comm] using hdist_u_one
  have hz0 : (p, (0 : PhaseSpace d)) ∈ K := by
    constructor
    · exact hp
    · simp [Metric.mem_closedBall]
  have hdist_pair : dist (p, u) (p, (0 : PhaseSpace d)) < δ0 := by
    simpa [Prod.dist_eq] using hdist_u_δ0
  have h := hδ0 (p, u) hz (p, (0 : PhaseSpace d)) hz0 hdist_pair
  simpa [magneticCarrierLocal_zero] using h

theorem magneticCarrier_phaseShift {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (n m : Fin d → ℤ) (p t : PhaseSpace d) :
    magneticCarrier F (phaseShift n m p) (phaseShift n m t) =
      twistPhase n p.2 • magneticCarrier F p t := by
  unfold magneticCarrier
  rw [hF n m t]
  repeat rw [smul_smul]
  congr 1
  have hfreq : (phaseShift n m p).2 - (phaseShift n m t).2 = p.2 - t.2 := by
    ext i
    simp [phaseShift]
  have htphase : p.2 - (p.2 - t.2) = t.2 := by
    ext i
    simp
  calc
    Complex.exp
        (2 * Real.pi * Complex.I *
          (Common.dotProduct
            (phaseShift n m p).1 ((phaseShift n m p).2 - (phaseShift n m t).2) : ℂ)) *
      twistPhase n t.2
      = Complex.exp
          (2 * Real.pi * Complex.I *
            (Common.dotProduct (phaseShift n m p).1 (p.2 - t.2) : ℂ)) *
        twistPhase n t.2 := by
        rw [hfreq]
    _ = Complex.exp
          (2 * Real.pi * Complex.I *
            (Common.dotProduct (phaseShift n m p).1 (p.2 - t.2) : ℂ)) *
        twistPhase n (p.2 - (p.2 - t.2)) := by
        rw [htphase]
    _ = twistPhase n p.2 *
          Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - t.2) : ℂ)) := by
      rw [freqSmooth_phase_factor]

theorem dist_magneticCarrier_phaseShift {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (n m : Fin d → ℤ) (p t : PhaseSpace d) :
    dist (magneticCarrier F (phaseShift n m p) (phaseShift n m t)) (F (phaseShift n m p)) =
      dist (magneticCarrier F p t) (F p) := by
  rw [magneticCarrier_phaseShift hF n m p t, hF n m p]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, norm_twistPhase, one_mul]

/-- Magnetic frequency kernel associated to a real scalar kernel and a fixed time coordinate. -/
def freqSmoothPhaseKernel {d : ℕ} (ψ : RealCoord d → ℝ)
    (x : RealCoord d) : RealCoord d → ℂ :=
  fun η =>
    (ψ η : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ))

theorem freqSmoothPhaseKernel_hasCompactSupport {d : ℕ} {ψ : RealCoord d → ℝ}
    (hψ : HasCompactSupport ψ) (x : RealCoord d) :
    HasCompactSupport (freqSmoothPhaseKernel ψ x) := by
  simpa [freqSmoothPhaseKernel] using
    (hasCompactSupport_ofReal hψ).mul_right

theorem freqSmoothPhaseKernel_contDiff {d : ℕ} {ψ : RealCoord d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞)) (freqSmoothPhaseKernel ψ x) := by
  have hψC : ContDiff ℝ ((⊤ : ℕ∞)) (fun η : RealCoord d => (ψ η : ℂ)) :=
    contDiff_ofReal hψ
  have hdot : ContDiff ℝ ((⊤ : ℕ∞)) (fun η : RealCoord d => Common.dotProduct x η) :=
    dotProduct_const_contDiff x
  have hdotC : ContDiff ℝ ((⊤ : ℕ∞))
      (fun η : RealCoord d => (Common.dotProduct x η : ℂ)) :=
    contDiff_ofReal hdot
  have harg : ContDiff ℝ ((⊤ : ℕ∞)) (fun η : RealCoord d =>
      2 * Real.pi * Complex.I * (Common.dotProduct x η : ℂ)) := by
    simpa using (contDiff_const.mul hdotC)
  exact hψC.mul (Complex.contDiff_exp.comp harg)

/-- Frequency-coordinate smoothing integrand with the magnetic correction factor. -/
def freqSmoothIntegrand {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (ψ : RealCoord d → ℝ) (p : PhaseSpace d) (η : RealCoord d) : ComplexCoord d :=
  (ψ η : ℂ) •
    (Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ)) •
      F (p.1, p.2 - η))

theorem freqSmoothIntegrand_twist {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (ψ : RealCoord d → ℝ) (n m : Fin d → ℤ)
    (p : PhaseSpace d) (η : RealCoord d) :
    freqSmoothIntegrand F ψ (phaseShift n m p) η =
      twistPhase n p.2 • freqSmoothIntegrand F ψ p η := by
  unfold freqSmoothIntegrand
  rw [show F ((phaseShift n m p).1, (phaseShift n m p).2 - η) =
      twistPhase n (p.2 - η) • F (p.1, p.2 - η) by
    convert hF n m (p.1, p.2 - η) using 2
    ext i <;> simp [phaseShift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]]
  repeat rw [smul_smul]
  congr 1
  calc
    (ψ η : ℂ) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              (Common.dotProduct (phaseShift n m p).1 η : ℂ)) *
          twistPhase n (p.2 - η)
        = (ψ η : ℂ) *
            (Complex.exp
              (2 * Real.pi * Complex.I *
                (Common.dotProduct (phaseShift n m p).1 η : ℂ)) *
              twistPhase n (p.2 - η)) := by ring
    _ = (ψ η : ℂ) *
          (twistPhase n p.2 *
            Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ))) := by
      rw [freqSmooth_phase_factor]
    _ = twistPhase n p.2 *
          ((ψ η : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ))) := by
      ring
    _ =
        twistPhase n p.2 * (ψ η : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ)) := by
      rw [← mul_assoc]

theorem norm_freqSmoothIntegrand {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (ψ : RealCoord d → ℝ) (p : PhaseSpace d) (η : RealCoord d) :
    ‖freqSmoothIntegrand F ψ p η‖ = ‖ψ η‖ * ‖F (p.1, p.2 - η)‖ := by
  unfold freqSmoothIntegrand
  rw [norm_smul, norm_smul]
  simp [Complex.norm_exp]

theorem integrable_freqSmoothIntegrand {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    {ψ : RealCoord d → ℝ} (hψ : Integrable ψ) (p : PhaseSpace d) :
    Integrable (fun η => freqSmoothIntegrand F ψ p η) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_twisted hcont hperiod
  let carrier : RealCoord d → ComplexCoord d := fun η =>
    Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ)) •
      F (p.1, p.2 - η)
  have hdot : Continuous (fun η : RealCoord d => Common.dotProduct p.1 η) := by
    simpa [Common.dotProduct] using
      (Continuous.dotProduct continuous_const continuous_id :
        Continuous fun η : RealCoord d => Common.dotProduct p.1 η)
  have hphase : Continuous fun η : RealCoord d =>
      Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ)) := by
    fun_prop
  have harg : Continuous (fun η : RealCoord d => (p.1, p.2 - η)) := by
    fun_prop
  have hcarrier_cont : Continuous carrier := by
    dsimp [carrier]
    exact hphase.smul (hcont.comp harg)
  have hcarrier_meas : AEStronglyMeasurable carrier volume :=
    hcarrier_cont.aestronglyMeasurable
  have hbound : ∀ᵐ η ∂(volume : MeasureTheory.Measure (RealCoord d)),
      ‖carrier η‖ ≤ C := by
    refine Filter.Eventually.of_forall fun η => ?_
    dsimp [carrier]
    rw [norm_smul]
    have hexp :
        ‖Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ))‖ = 1 := by
      simp [Complex.norm_exp]
    rw [hexp, one_mul]
    exact hC (p.1, p.2 - η)
  simpa [freqSmoothIntegrand, carrier] using
    (hψ.ofReal (𝕜 := ℂ)).smul_bdd C hcarrier_meas hbound

/-- Frequency-coordinate smoothing by a scalar kernel with magnetic correction. -/
def freqSmooth {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (ψ : RealCoord d → ℝ) : PhaseSpace d → ComplexCoord d :=
  fun p => ∫ η, freqSmoothIntegrand F ψ p η

theorem freqSmooth_twistedPeriodic {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (ψ : RealCoord d → ℝ) :
    IsTwistedPeriodic (freqSmooth F ψ) := by
  intro n m p
  unfold freqSmooth
  calc
    (∫ η, freqSmoothIntegrand F ψ (phaseShift n m p) η) =
        ∫ η, twistPhase n p.2 • freqSmoothIntegrand F ψ p η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun η =>
        freqSmoothIntegrand_twist hF ψ n m p η
    _ = twistPhase n p.2 • ∫ η, freqSmoothIntegrand F ψ p η := by
      rw [integral_smul]

theorem freqSmooth_continuous {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    {ψ : RealCoord d → ℝ} (hψ : Integrable ψ) :
    Continuous (freqSmooth F ψ) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_twisted hcont hperiod
  let bound : RealCoord d → ℝ := fun η => max C 0 * ‖ψ η‖
  have hbound_int : Integrable bound :=
    hψ.norm.const_mul (max C 0)
  have hmeas : ∀ p : PhaseSpace d,
      AEStronglyMeasurable (fun η => freqSmoothIntegrand F ψ p η) volume := by
    intro p
    exact (integrable_freqSmoothIntegrand hcont hperiod hψ p).aestronglyMeasurable
  have hbound : ∀ p : PhaseSpace d,
      ∀ᵐ η ∂(volume : MeasureTheory.Measure (RealCoord d)),
        ‖freqSmoothIntegrand F ψ p η‖ ≤ bound η := by
    intro p
    refine Filter.Eventually.of_forall fun η => ?_
    rw [norm_freqSmoothIntegrand]
    have hle :
        ‖ψ η‖ * ‖F (p.1, p.2 - η)‖ ≤ ‖ψ η‖ * max C 0 :=
      mul_le_mul_of_nonneg_left
        ((hC (p.1, p.2 - η)).trans (le_max_left C 0)) (norm_nonneg (ψ η))
    simpa [bound, mul_comm] using hle
  have hcont_integrand : ∀ᵐ η ∂(volume : MeasureTheory.Measure (RealCoord d)),
      Continuous fun p : PhaseSpace d => freqSmoothIntegrand F ψ p η := by
    refine Filter.Eventually.of_forall fun η => ?_
    have hdot : Continuous fun p : PhaseSpace d => Common.dotProduct p.1 η := by
      simpa [Common.dotProduct] using
        (Continuous.dotProduct continuous_fst continuous_const :
          Continuous fun p : PhaseSpace d => Common.dotProduct p.1 η)
    have hphase : Continuous fun p : PhaseSpace d =>
        Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 η : ℂ)) := by
      fun_prop
    have harg : Continuous (fun p : PhaseSpace d => (p.1, p.2 - η)) := by
      fun_prop
    unfold freqSmoothIntegrand
    exact continuous_const.smul (hphase.smul (hcont.comp harg))
  unfold freqSmooth
  exact continuous_of_dominated hmeas hbound hbound_int hcont_integrand

/-- With a compactly supported smooth frequency kernel, frequency smoothing is smooth in each
frequency slice. -/
theorem freqSmooth_freq_slice_contDiff {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) {ψ : RealCoord d → ℝ} (hψcomp : HasCompactSupport ψ)
    (hψsmooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun ω : RealCoord d => freqSmooth F ψ (x, ω)) := by
  have hkernel_comp : HasCompactSupport (freqSmoothPhaseKernel ψ x) :=
    freqSmoothPhaseKernel_hasCompactSupport hψcomp x
  have hkernel_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (freqSmoothPhaseKernel ψ x) :=
    freqSmoothPhaseKernel_contDiff hψsmooth x
  have hsliceCont : Continuous (fun ω : RealCoord d => F (x, ω)) := by
    fun_prop
  have hconv : ContDiff ℝ ((⊤ : ℕ∞))
      (freqSmoothPhaseKernel ψ x ⋆[(complexScalarCLM (d := d)), volume]
        (fun ω : RealCoord d => F (x, ω))) :=
    hkernel_comp.contDiff_convolution_left (complexScalarCLM (d := d))
      hkernel_smooth hsliceCont.locallyIntegrable
  simpa [freqSmoothPhaseKernel, freqSmooth, freqSmoothIntegrand,
    MeasureTheory.convolution_def, smul_smul] using hconv

/-- Normalized bump frequency smoothing is smooth in each frequency slice. -/
theorem freqSmooth_freq_slice_contDiff_normedBump {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d} (hcont : Continuous F)
    (ψ : ContDiffBump (0 : RealCoord d)) (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞))
      (fun ω : RealCoord d => freqSmooth F (ψ.normed volume) (x, ω)) :=
  freqSmooth_freq_slice_contDiff hcont ψ.hasCompactSupport_normed ψ.contDiff_normed x

/-- Normalized bump frequency kernels converge pointwise to the original continuous map. -/
theorem freqSmooth_tendsto_of_contDiffBump {d : ℕ} {ι : Type}
    {ψ : ι → ContDiffBump (0 : RealCoord d)} {l : Filter ι}
    {F : PhaseSpace d → ComplexCoord d}
    (hψ : Tendsto (fun i => (ψ i).rOut) l (𝓝 0)) (hcont : Continuous F)
    (p : PhaseSpace d) :
    Tendsto (fun i => freqSmooth F ((ψ i).normed volume) p) l (𝓝 (F p)) := by
  let carrier : RealCoord d → ComplexCoord d := fun ω =>
    Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - ω) : ℂ)) •
      F (p.1, ω)
  have hcarrierCont : Continuous carrier := by
    have hdot : Continuous fun ω : RealCoord d => Common.dotProduct p.1 (p.2 - ω) :=
      (dotProduct_const_contDiff p.1).continuous.comp (continuous_const.sub continuous_id)
    have hphase : Continuous fun ω : RealCoord d =>
        Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - ω) : ℂ)) := by
      fun_prop
    have harg : Continuous (fun ω : RealCoord d => (p.1, ω)) := by
      fun_prop
    dsimp [carrier]
    exact hphase.smul (hcont.comp harg)
  have ht := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : MeasureTheory.Measure (RealCoord d))) hψ hcarrierCont p.2
  simpa [freqSmooth, freqSmoothIntegrand, carrier, MeasureTheory.convolution_def,
    Common.dotProduct,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using ht

/-- Quantitative bump estimate for magnetic frequency smoothing at one phase-space point. -/
theorem dist_freqSmooth_normedBump_le {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (ψ : ContDiffBump (0 : RealCoord d))
    {p : PhaseSpace d} {ε : ℝ}
    (hε : ∀ ω ∈ Metric.ball p.2 ψ.rOut,
      dist
        (Complex.exp
          (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - ω) : ℂ)) •
            F (p.1, ω))
        (F p) ≤ ε) :
    dist (freqSmooth F (ψ.normed volume) p) (F p) ≤ ε := by
  let carrier : RealCoord d → ComplexCoord d := fun ω =>
    Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - ω) : ℂ)) •
      F (p.1, ω)
  have hcarrierCont : Continuous carrier := by
    have hdot : Continuous fun ω : RealCoord d => Common.dotProduct p.1 (p.2 - ω) :=
      (dotProduct_const_contDiff p.1).continuous.comp (continuous_const.sub continuous_id)
    have hphase : Continuous fun ω : RealCoord d =>
        Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - ω) : ℂ)) := by
      fun_prop
    have harg : Continuous (fun ω : RealCoord d => (p.1, ω)) := by
      fun_prop
    dsimp [carrier]
    exact hphase.smul (hcont.comp harg)
  have hcarrier_self : carrier p.2 = F p := by
    simp [carrier, Common.dotProduct]
  have hdist_local : ∀ ω ∈ Metric.ball p.2 ψ.rOut,
      dist (carrier ω) (carrier p.2) ≤ ε := by
    intro ω hω
    simpa [carrier, hcarrier_self] using hε ω hω
  have hdist :
      dist ((ψ.normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ComplexCoord d →L[ℝ] ComplexCoord d), volume] carrier) p.2)
        (carrier p.2) ≤ ε :=
    ψ.dist_normed_convolution_le (μ := (volume : MeasureTheory.Measure (RealCoord d)))
      hcarrierCont.aestronglyMeasurable hdist_local
  simpa [freqSmooth, freqSmoothIntegrand, carrier, hcarrier_self,
    MeasureTheory.convolution_def, Common.dotProduct,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hdist

/-- Smooth magnetic kernel for full phase-space convolution.

The convolution theorem is applied in right-convolution form, so the eventual integrand is
`F t` multiplied by this kernel at `p - t`. -/
def twistedFullSmoothKernel {d : ℕ} (φ ψ : RealCoord d → ℝ)
    (p q : PhaseSpace d) : ℂ :=
  (φ q.1 : ℂ) * (ψ q.2 : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 q.2 : ℂ))

theorem twistedFullSmoothKernel_phase_factor {d : ℕ} (φ ψ : RealCoord d → ℝ)
    (n m : Fin d → ℤ) (p q : PhaseSpace d) :
    twistedFullSmoothKernel φ ψ (phaseShift n m p) q * twistPhase n (p.2 - q.2) =
      twistPhase n p.2 * twistedFullSmoothKernel φ ψ p q := by
  unfold twistedFullSmoothKernel
  calc
    ((φ q.1 : ℂ) * (ψ q.2 : ℂ) *
          Complex.exp
            (2 * Real.pi * Complex.I * (Common.dotProduct (phaseShift n m p).1 q.2 : ℂ))) *
        twistPhase n (p.2 - q.2)
        = ((φ q.1 : ℂ) * (ψ q.2 : ℂ)) *
            (Complex.exp
              (2 * Real.pi * Complex.I *
                (Common.dotProduct (phaseShift n m p).1 q.2 : ℂ)) *
              twistPhase n (p.2 - q.2)) := by ring
    _ = ((φ q.1 : ℂ) * (ψ q.2 : ℂ)) *
          (twistPhase n p.2 *
            Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 q.2 : ℂ))) := by
      rw [freqSmooth_phase_factor]
    _ = twistPhase n p.2 *
          ((φ q.1 : ℂ) * (ψ q.2 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 q.2 : ℂ))) := by
      ring

theorem twistedFullSmooth_integrand_twist {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (φ ψ : RealCoord d → ℝ) (n m : Fin d → ℤ)
    (p q : PhaseSpace d) :
    twistedFullSmoothKernel φ ψ (phaseShift n m p) q • F (phaseShift n m p - q) =
      twistPhase n p.2 • (twistedFullSmoothKernel φ ψ p q • F (p - q)) := by
  change twistedFullSmoothKernel φ ψ (phaseShift n m p) q •
        F ((phaseShift n m p).1 - q.1, (phaseShift n m p).2 - q.2) =
      twistPhase n p.2 •
        (twistedFullSmoothKernel φ ψ p q • F (p.1 - q.1, p.2 - q.2))
  rw [show F ((phaseShift n m p).1 - q.1, (phaseShift n m p).2 - q.2) =
      twistPhase n (p.2 - q.2) • F (p.1 - q.1, p.2 - q.2) by
    convert hF n m (p.1 - q.1, p.2 - q.2) using 2
    ext i <;> simp [phaseShift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]]
  repeat rw [smul_smul]
  exact congrFun
    (congrArg HSMul.hSMul (twistedFullSmoothKernel_phase_factor φ ψ n m p q))
    (F (p.1 - q.1, p.2 - q.2))

/-- Full phase-space magnetic smoothing, formulated as one convolution on phase space.

This is separate from the iterated `twistedSmooth`: it is arranged so that mathlib's parametric
convolution smoothness theorem differentiates the compactly-supported smooth kernel rather than the
input map `F`. -/
def twistedFullSmooth {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (φ ψ : RealCoord d → ℝ) : PhaseSpace d → ComplexCoord d :=
  fun p =>
    (twistedFullSmoothKernel φ ψ p ⋆[(complexScalarCLM (d := d)), phaseVolume d] F) p

theorem twistedFullSmooth_contDiff {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) {φ ψ : RealCoord d → ℝ} (hφcomp : HasCompactSupport φ)
    (hφsmooth : ContDiff ℝ ((⊤ : ℕ∞)) φ) (hψcomp : HasCompactSupport ψ)
    (hψsmooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (twistedFullSmooth F φ ψ) := by
  obtain ⟨Kφ, hKφ, hφzero⟩ := exists_compact_iff_hasCompactSupport.2 hφcomp
  obtain ⟨Kψ, hKψ, hψzero⟩ := exists_compact_iff_hasCompactSupport.2 hψcomp
  let K : Set (PhaseSpace d) := Kφ ×ˢ Kψ
  have hK : IsCompact K := hKφ.prod hKψ
  have hsupport : ∀ p : PhaseSpace d, ∀ q : PhaseSpace d,
      p ∈ (Set.univ : Set (PhaseSpace d)) → q ∉ K →
        twistedFullSmoothKernel φ ψ p q = 0 := by
    intro p q _ hq
    by_cases hqφ : q.1 ∈ Kφ
    · have hqψ : q.2 ∉ Kψ := by
        intro hqψ
        exact hq ⟨hqφ, hqψ⟩
      simp [twistedFullSmoothKernel, hψzero q.2 hqψ]
    · simp [twistedFullSmoothKernel, hφzero q.1 hqφ]
  have hFli : LocallyIntegrable F (phaseVolume d) := by
    dsimp [phaseVolume]
    exact hcont.locallyIntegrable
  have hkernel_smooth : ContDiffOn ℝ ((⊤ : ℕ∞))
      (↿(twistedFullSmoothKernel φ ψ)) (Set.univ ×ˢ (Set.univ : Set (PhaseSpace d))) := by
    refine (show ContDiff ℝ ((⊤ : ℕ∞))
      (fun z : PhaseSpace d × PhaseSpace d => twistedFullSmoothKernel φ ψ z.1 z.2) from
        ?_).contDiffOn
    have hφpart : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d => (φ z.2.1 : ℂ)) := by
      exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have hψpart : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d => (ψ z.2.2 : ℂ)) := by
      exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have hscalarC : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d => (φ z.2.1 : ℂ) * (ψ z.2.2 : ℂ)) :=
      hφpart.mul hψpart
    have hdot : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d => Common.dotProduct z.1.1 z.2.2) := by
      unfold Common.dotProduct
      refine ContDiff.sum ?_
      intro i _hi
      fun_prop
    have hdotC : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d =>
          (Common.dotProduct z.1.1 z.2.2 : ℂ)) := by
      simpa using Complex.ofRealCLM.contDiff.comp hdot
    have harg : ContDiff ℝ ((⊤ : ℕ∞)) (fun z : PhaseSpace d × PhaseSpace d =>
        2 * Real.pi * Complex.I * (Common.dotProduct z.1.1 z.2.2 : ℂ)) := by
      simpa using (contDiff_const.mul hdotC)
    simpa [twistedFullSmoothKernel] using hscalarC.mul (Complex.contDiff_exp.comp harg)
  have hsmoothOn := MeasureTheory.contDiffOn_convolution_left_with_param_comp
    (complexScalarCLM (d := d)) (s := (Set.univ : Set (PhaseSpace d)))
    (v := fun p : PhaseSpace d => p) contDiffOn_id isOpen_univ hK hsupport hFli
    hkernel_smooth
  simpa [twistedFullSmooth] using (contDiffOn_univ.mp hsmoothOn)

theorem twistedFullSmooth_twistedPeriodic {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (φ ψ : RealCoord d → ℝ) :
    IsTwistedPeriodic (twistedFullSmooth F φ ψ) := by
  intro n m p
  unfold twistedFullSmooth
  change (∫ q : PhaseSpace d,
      twistedFullSmoothKernel φ ψ (phaseShift n m p) q • F (phaseShift n m p - q)
        ∂phaseVolume d) =
    twistPhase n p.2 •
      ∫ q : PhaseSpace d, twistedFullSmoothKernel φ ψ p q • F (p - q) ∂phaseVolume d
  calc
    (∫ q : PhaseSpace d,
        twistedFullSmoothKernel φ ψ (phaseShift n m p) q • F (phaseShift n m p - q)
          ∂phaseVolume d) =
        ∫ q : PhaseSpace d,
          twistPhase n p.2 • (twistedFullSmoothKernel φ ψ p q • F (p - q))
          ∂phaseVolume d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q =>
        twistedFullSmooth_integrand_twist hF φ ψ n m p q
    _ = twistPhase n p.2 •
        ∫ q : PhaseSpace d, twistedFullSmoothKernel φ ψ p q • F (p - q)
          ∂phaseVolume d := by
      rw [integral_smul]

/-- Magnetic kernel for smoothing by one scalar kernel on full phase space. -/
def magneticSmoothKernel {d : ℕ} (β : PhaseSpace d → ℝ)
    (p q : PhaseSpace d) : ℂ :=
  (β q : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 q.2 : ℂ))

/-- Full phase-space magnetic smoothing by one scalar kernel. -/
def magneticSmooth {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (β : PhaseSpace d → ℝ) : PhaseSpace d → ComplexCoord d :=
  fun p => (magneticSmoothKernel β p ⋆[(complexScalarCLM (d := d)), phaseVolume d] F) p

/-- Uniform local control of the magnetic carrier on all phase space, using twisted-periodicity to
reduce to the compact standard phase cube. -/
theorem exists_radius_magneticCarrier_dist_lt {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d} (hcont : Continuous F)
    (hperiod : IsTwistedPeriodic F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ p t : PhaseSpace d,
        dist t p < δ → dist (magneticCarrier F p t) (F p) < ε := by
  obtain ⟨δ, hδpos, hδle_one, hδ⟩ := exists_radius_magneticCarrierLocal_dist_lt hcont hε
  refine ⟨δ, hδpos, hδle_one, ?_⟩
  intro p t htp
  let hq : 0 < (1 : ℕ) := by norm_num
  let rep : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  let n : Fin d → ℤ := phaseRepTimeShift hq p
  let m : Fin d → ℤ := phaseRepFreqShift hq p
  let t0 : PhaseSpace d := (t.1 - intVec n, t.2 - intVec m)
  let u : PhaseSpace d := t0 - rep
  have hpShift : p = phaseShift n m rep := by
    have hp := phaseRep_phaseToTorus_eq_add hq p
    simpa [n, m, rep, phaseShift] using hp
  have htShift : t = phaseShift n m t0 := by
    ext i <;> simp [t0, phaseShift, sub_eq_add_neg, add_comm, add_left_comm]
  have hrepMem : rep ∈ standardClosedPhaseCube d :=
    phaseRep_one_mem_standardClosedPhaseCube (phaseToTorus hq p)
  have hu_dist : dist u 0 < δ := by
    have hdist_eq : dist u 0 = dist t p := by
      calc
        dist u 0 = dist (phaseShift n m t0) (phaseShift n m rep) := by
          simp [u, dist_eq_norm, phaseShift, Prod.norm_def, sub_eq_add_neg, add_assoc,
            add_comm, add_left_comm]
        _ = dist t p := by rw [← htShift, ← hpShift]
    rw [hdist_eq]
    exact htp
  have hlocal := hδ rep hrepMem u hu_dist
  have hcarrier_eq : magneticCarrierLocal F rep u = magneticCarrier F rep t0 := by
    simp [magneticCarrierLocal, u]
  have hdist_rep : dist (magneticCarrier F rep t0) (F rep) < ε := by
    simpa [hcarrier_eq] using hlocal
  have hdist_shift := dist_magneticCarrier_phaseShift hperiod n m rep t0
  rw [hpShift, htShift]
  rw [hdist_shift]
  exact hdist_rep

theorem magneticSmoothKernel_phase_factor {d : ℕ} (β : PhaseSpace d → ℝ)
    (n m : Fin d → ℤ) (p q : PhaseSpace d) :
    magneticSmoothKernel β (phaseShift n m p) q * twistPhase n (p.2 - q.2) =
      twistPhase n p.2 * magneticSmoothKernel β p q := by
  unfold magneticSmoothKernel
  calc
    ((β q : ℂ) *
          Complex.exp
            (2 * Real.pi * Complex.I * (Common.dotProduct (phaseShift n m p).1 q.2 : ℂ))) *
        twistPhase n (p.2 - q.2)
        = (β q : ℂ) *
            (Complex.exp
              (2 * Real.pi * Complex.I *
                (Common.dotProduct (phaseShift n m p).1 q.2 : ℂ)) *
              twistPhase n (p.2 - q.2)) := by ring
    _ = (β q : ℂ) *
          (twistPhase n p.2 *
            Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 q.2 : ℂ))) := by
      rw [freqSmooth_phase_factor]
    _ = twistPhase n p.2 *
          ((β q : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 q.2 : ℂ))) := by
      ring

theorem magneticSmooth_integrand_twist {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (β : PhaseSpace d → ℝ) (n m : Fin d → ℤ)
    (p q : PhaseSpace d) :
    magneticSmoothKernel β (phaseShift n m p) q • F (phaseShift n m p - q) =
      twistPhase n p.2 • (magneticSmoothKernel β p q • F (p - q)) := by
  change magneticSmoothKernel β (phaseShift n m p) q •
        F ((phaseShift n m p).1 - q.1, (phaseShift n m p).2 - q.2) =
      twistPhase n p.2 •
        (magneticSmoothKernel β p q • F (p.1 - q.1, p.2 - q.2))
  rw [show F ((phaseShift n m p).1 - q.1, (phaseShift n m p).2 - q.2) =
      twistPhase n (p.2 - q.2) • F (p.1 - q.1, p.2 - q.2) by
    convert hF n m (p.1 - q.1, p.2 - q.2) using 2
    ext i <;> simp [phaseShift, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]]
  repeat rw [smul_smul]
  exact congrFun
    (congrArg HSMul.hSMul (magneticSmoothKernel_phase_factor β n m p q))
    (F (p.1 - q.1, p.2 - q.2))

theorem magneticSmooth_twistedPeriodic {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (β : PhaseSpace d → ℝ) :
    IsTwistedPeriodic (magneticSmooth F β) := by
  intro n m p
  unfold magneticSmooth
  change (∫ q : PhaseSpace d,
      magneticSmoothKernel β (phaseShift n m p) q • F (phaseShift n m p - q)
        ∂phaseVolume d) =
    twistPhase n p.2 •
      ∫ q : PhaseSpace d, magneticSmoothKernel β p q • F (p - q) ∂phaseVolume d
  calc
    (∫ q : PhaseSpace d,
        magneticSmoothKernel β (phaseShift n m p) q • F (phaseShift n m p - q)
          ∂phaseVolume d) =
        ∫ q : PhaseSpace d,
          twistPhase n p.2 • (magneticSmoothKernel β p q • F (p - q))
          ∂phaseVolume d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q =>
        magneticSmooth_integrand_twist hF β n m p q
    _ = twistPhase n p.2 •
        ∫ q : PhaseSpace d, magneticSmoothKernel β p q • F (p - q)
          ∂phaseVolume d := by
      rw [integral_smul]

theorem magneticSmooth_contDiff {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) {β : PhaseSpace d → ℝ}
    (hβcomp : HasCompactSupport β) (hβsmooth : ContDiff ℝ ((⊤ : ℕ∞)) β) :
    ContDiff ℝ ((⊤ : ℕ∞)) (magneticSmooth F β) := by
  obtain ⟨K, hK, hβzero⟩ := exists_compact_iff_hasCompactSupport.2 hβcomp
  have hsupport : ∀ p : PhaseSpace d, ∀ q : PhaseSpace d,
      p ∈ (Set.univ : Set (PhaseSpace d)) → q ∉ K → magneticSmoothKernel β p q = 0 := by
    intro p q _ hq
    simp [magneticSmoothKernel, hβzero q hq]
  have hFli : LocallyIntegrable F (phaseVolume d) := by
    dsimp [phaseVolume]
    exact hcont.locallyIntegrable
  have hkernel_smooth : ContDiffOn ℝ ((⊤ : ℕ∞))
      (↿(magneticSmoothKernel β)) (Set.univ ×ˢ (Set.univ : Set (PhaseSpace d))) := by
    refine (show ContDiff ℝ ((⊤ : ℕ∞))
      (fun z : PhaseSpace d × PhaseSpace d => magneticSmoothKernel β z.1 z.2) from
        ?_).contDiffOn
    have hβpart : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d => (β z.2 : ℂ)) := by
      exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have hdot : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d => Common.dotProduct z.1.1 z.2.2) := by
      unfold Common.dotProduct
      refine ContDiff.sum ?_
      intro i _hi
      fun_prop
    have hdotC : ContDiff ℝ ((⊤ : ℕ∞))
        (fun z : PhaseSpace d × PhaseSpace d =>
          (Common.dotProduct z.1.1 z.2.2 : ℂ)) := by
      simpa using Complex.ofRealCLM.contDiff.comp hdot
    have harg : ContDiff ℝ ((⊤ : ℕ∞)) (fun z : PhaseSpace d × PhaseSpace d =>
        2 * Real.pi * Complex.I * (Common.dotProduct z.1.1 z.2.2 : ℂ)) := by
      simpa using (contDiff_const.mul hdotC)
    simpa [magneticSmoothKernel] using hβpart.mul (Complex.contDiff_exp.comp harg)
  have hsmoothOn := MeasureTheory.contDiffOn_convolution_left_with_param_comp
    (complexScalarCLM (d := d)) (s := (Set.univ : Set (PhaseSpace d)))
    (v := fun p : PhaseSpace d => p) contDiffOn_id isOpen_univ hK hsupport hFli
    hkernel_smooth
  simpa [magneticSmooth] using (contDiffOn_univ.mp hsmoothOn)

theorem dist_magneticSmooth_normedBump_le {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (β : ContDiffBump (0 : PhaseSpace d))
    {p : PhaseSpace d} {ε : ℝ}
    (hε : ∀ t ∈ Metric.ball p β.rOut,
      dist
        (Complex.exp
          (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - t.2) : ℂ)) • F t)
        (F p) ≤ ε) :
    dist (magneticSmooth F (β.normed (phaseVolume d)) p) (F p) ≤ ε := by
  let carrier : PhaseSpace d → ComplexCoord d := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - t.2) : ℂ)) • F t
  have hcarrierCont : Continuous carrier := by
    have hdot : Continuous fun t : PhaseSpace d => Common.dotProduct p.1 (p.2 - t.2) :=
      (dotProduct_const_contDiff p.1).continuous.comp (continuous_const.sub continuous_snd)
    have hphase : Continuous fun t : PhaseSpace d =>
        Complex.exp (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - t.2) : ℂ)) := by
      fun_prop
    dsimp [carrier]
    exact hphase.smul hcont
  have hcarrier_self : carrier p = F p := by
    simp [carrier, Common.dotProduct]
  have hdist_local : ∀ t ∈ Metric.ball p β.rOut, dist (carrier t) (carrier p) ≤ ε := by
    intro t ht
    simpa [carrier, hcarrier_self] using hε t ht
  have hdist :
      dist ((β.normed (phaseVolume d) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ComplexCoord d →L[ℝ] ComplexCoord d), phaseVolume d] carrier) p)
        (carrier p) ≤ ε :=
    β.dist_normed_convolution_le (μ := phaseVolume d)
      hcarrierCont.aestronglyMeasurable hdist_local
  simpa [magneticSmooth, magneticSmoothKernel, carrier, hcarrier_self,
    MeasureTheory.convolution_def, Common.dotProduct, ofReal_mul_smul_complexCoord,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hdist

/-- A continuous nonvanishing twisted-periodic map admits a smooth nonvanishing twisted-periodic
magnetic smoothing. -/
theorem exists_contDiff_nonzero_twisted_of_continuous_twisted_nonzero {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F) (hnonzero : ∀ p, F p ≠ 0) :
    ∃ G : PhaseSpace d → ComplexCoord d,
      ContDiff ℝ ((⊤ : ℕ∞)) G ∧ IsTwistedPeriodic G ∧ ∀ p, G p ≠ 0 := by
  obtain ⟨ε, hεpos, hεle⟩ :=
    exists_pos_le_norm_of_continuous_twisted_nonzero hcont hperiod hnonzero
  obtain ⟨δ, hδpos, _hδle, hδ⟩ :=
    exists_radius_magneticCarrier_dist_lt hcont hperiod (half_pos hεpos)
  let β : ContDiffBump (0 : PhaseSpace d) :=
    { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith,
      rIn_lt_rOut := by linarith }
  let G : PhaseSpace d → ComplexCoord d := magneticSmooth F (β.normed (phaseVolume d))
  refine ⟨G, ?_, ?_, ?_⟩
  · exact magneticSmooth_contDiff hcont β.hasCompactSupport_normed β.contDiff_normed
  · exact magneticSmooth_twistedPeriodic hperiod (β.normed (phaseVolume d))
  · apply nonzero_of_dist_lt_lower_norm_bound hεle
    intro p
    have hlocal : ∀ t ∈ Metric.ball p β.rOut,
        dist
          (Complex.exp
            (2 * Real.pi * Complex.I * (Common.dotProduct p.1 (p.2 - t.2) : ℂ)) • F t)
          (F p) ≤ ε / 2 := by
      intro t ht
      have htp : dist t p < δ := by
        have ht' : dist t p < δ / 2 := by
          simpa [β, Metric.mem_ball] using ht
        linarith
      exact le_of_lt (by simpa [magneticCarrier] using hδ p t htp)
    have hdist_le : dist (G p) (F p) ≤ ε / 2 := by
      simpa [G] using dist_magneticSmooth_normedBump_le hcont β (p := p) hlocal
    linarith

/-- Two-step twisted smoothing: first in time, then in frequency with magnetic correction. -/
def twistedSmooth {d : ℕ} (F : PhaseSpace d → ComplexCoord d)
    (φ ψ : RealCoord d → ℝ) : PhaseSpace d → ComplexCoord d :=
  freqSmooth (timeSmooth F φ) ψ

theorem twistedSmooth_twistedPeriodic {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hF : IsTwistedPeriodic F) (φ ψ : RealCoord d → ℝ) :
    IsTwistedPeriodic (twistedSmooth F φ ψ) :=
  freqSmooth_twistedPeriodic (timeSmooth_twistedPeriodic hF φ) ψ

theorem twistedSmooth_continuous {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    {φ ψ : RealCoord d → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) :
    Continuous (twistedSmooth F φ ψ) :=
  freqSmooth_continuous
    (timeSmooth_continuous hcont hperiod hφ) (timeSmooth_twistedPeriodic hperiod φ) hψ

/-- Compactly supported smooth kernels make the two-step smoother smooth in each frequency slice. -/
theorem twistedSmooth_freq_slice_contDiff {d : ℕ} {F : PhaseSpace d → ComplexCoord d}
    (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    {φ ψ : RealCoord d → ℝ} (hφcomp : HasCompactSupport φ)
    (hφsmooth : ContDiff ℝ ((⊤ : ℕ∞)) φ) (hψcomp : HasCompactSupport ψ)
    (hψsmooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun ω : RealCoord d => twistedSmooth F φ ψ (x, ω)) := by
  have hφint : Integrable φ :=
    integrable_of_hasCompactSupport_contDiff hφcomp hφsmooth
  exact freqSmooth_freq_slice_contDiff
    (timeSmooth_continuous hcont hperiod hφint) hψcomp hψsmooth x

/-- Normalized bump kernels make the two-step smoother smooth in each frequency slice. -/
theorem twistedSmooth_freq_slice_contDiff_normedBump {d : ℕ}
    {F : PhaseSpace d → ComplexCoord d} (hcont : Continuous F)
    (hperiod : IsTwistedPeriodic F) (φ ψ : ContDiffBump (0 : RealCoord d))
    (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞))
      (fun ω : RealCoord d => twistedSmooth F (φ.normed volume) (ψ.normed volume) (x, ω)) := by
  exact freqSmooth_freq_slice_contDiff_normedBump
    (timeSmooth_continuous hcont hperiod φ.integrable_normed) ψ x

end

end Project
end SchwartzGaborFrames
