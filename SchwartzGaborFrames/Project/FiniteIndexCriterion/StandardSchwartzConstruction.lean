/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.CoefficientSelection

/-!
# Project/FiniteIndexCriterion/StandardSchwartzConstruction

Initial M2c bridge from Schwartz functions to `C_Z` windows in standard coordinates.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- A bundled smooth standard Zak section.  The inverse-Zak theorem should target this structure. -/
structure SmoothStandardZakSection (d : ℕ) where
  F : PhaseSpace d → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) F
  quasiperiodic : IsZakQuasiperiodic F

/-- The remaining analytic inverse-Zak input for M2c.

It states that every smooth standard Zak-quasiperiodic section is the raw Zak transform of a
Schwartz function.  All standard/rational/raw Schwartz Parseval theorems below depend on this
single proposition rather than on ad hoc regularity assumptions. -/
def StandardInverseZakTheorem (d : ℕ) : Prop :=
  ∀ G : SmoothStandardZakSection d,
    ∃ f : SchwartzMap (RealCoord d) ℂ,
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f = G.F

/-- A smooth standard Zak section is integrable on the standard fundamental rectangle. -/
theorem SmoothStandardZakSection.integrableOn_rectangle {d : ℕ}
    (G : SmoothStandardZakSection d) :
    MeasureTheory.IntegrableOn G.F
      (Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) ×ˢ
        Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
      MeasureTheory.volume :=
  integrableOn_Q_prod_Qdual_of_continuous (show 0 < (1 : ℕ) by norm_num) G.smooth.continuous

private theorem zakRaw_one_quasiperiodic {d : ℕ}
    (f : SchwartzMap (RealCoord d) ℂ) :
    IsZakQuasiperiodic
      (zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f) := by
  intro n m p
  let hq : 0 < (1 : ℕ) := by norm_num
  change zakRaw hq f (p.1 + intVec n, p.2 + intVec m) =
    twistPhase n p.2 * zakRaw hq f p
  rw [← lambdaOfInt_one n, ← muOfInt_one m]
  rw [zakRaw_shift_freq hq f m (p.1 + lambdaOfInt hq n) p.2]
  rw [zakRaw_shift_time hq f n p.1 p.2]
  simp [twistPhase]

/-- The forward map from Schwartz functions to smooth standard Zak sections. -/
def schwartzZakSection {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    SmoothStandardZakSection d where
  F := zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
  smooth := zakRaw_contDiff (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
  quasiperiodic := zakRaw_one_quasiperiodic f

theorem schwartzZakSection_F {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    (schwartzZakSection f).F =
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f :=
  rfl

theorem schwartzZakSection_smooth {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (schwartzZakSection f).F :=
  (schwartzZakSection f).smooth

theorem schwartzZakSection_quasiperiodic {d : ℕ}
    (f : SchwartzMap (RealCoord d) ℂ) :
    IsZakQuasiperiodic (schwartzZakSection f).F :=
  (schwartzZakSection f).quasiperiodic

theorem StandardInverseZakTheorem.surjective_schwartzZakSection {d : ℕ}
    (hinv : StandardInverseZakTheorem d) :
    Function.Surjective (schwartzZakSection : SchwartzMap (RealCoord d) ℂ →
      SmoothStandardZakSection d) := by
  intro G
  rcases hinv G with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  cases G
  simp [schwartzZakSection, hf]

theorem StandardInverseZakTheorem.of_surjective_schwartzZakSection {d : ℕ}
    (hsurj : Function.Surjective (schwartzZakSection : SchwartzMap (RealCoord d) ℂ →
      SmoothStandardZakSection d)) :
    StandardInverseZakTheorem d := by
  intro G
  rcases hsurj G with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  exact congrArg SmoothStandardZakSection.F hf

/-- Candidate inverse for the standard Zak transform, obtained by integrating along the dual
frequency fundamental rectangle. -/
def inverseStandardZakCandidate {d : ℕ}
    (G : SmoothStandardZakSection d) : RealCoord d → ℂ :=
  fun x =>
    ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num), G.F (x, ω)

/-- The `n`th integer-time coefficient of the inverse-Zak fiber integral. -/
def inverseStandardZakTimeCoefficient {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) : ℂ :=
  ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
    twistPhase n ω * G.F (x, ω)

/-- The inverse-Zak fiber integrand is integrable over the dual fundamental rectangle. -/
theorem inverseStandardZakCandidate_integrableOn {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    MeasureTheory.IntegrableOn (fun ω : RealCoord d => G.F (x, ω))
      (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
      MeasureTheory.volume := by
  have hcont : Continuous fun ω : RealCoord d => G.F (x, ω) :=
    G.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact integrableOn_Qdual_of_continuous (show 0 < (1 : ℕ) by norm_num) hcont

/-- Dominated-convergence continuity criterion for the inverse-Zak candidate on a set. -/
theorem inverseStandardZakCandidate_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖G.F (x, ω)‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (inverseStandardZakCandidate G) s := by
  unfold inverseStandardZakCandidate
  apply MeasureTheory.continuousOn_of_dominated (bound := bound)
  · intro x _hx
    have hcont : Continuous fun ω : RealCoord d => G.F (x, ω) :=
      G.smooth.continuous.comp (continuous_const.prodMk continuous_id)
    exact hcont.aestronglyMeasurable
  · exact h_bound
  · exact h_bound_integrable
  · filter_upwards with ω
    have hcont : Continuous fun x : RealCoord d => G.F (x, ω) :=
      G.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    exact hcont.continuousOn

/-- The inverse-Zak candidate is continuous on compact time-coordinate sets. -/
theorem inverseStandardZakCandidate_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (inverseStandardZakCandidate G) s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases exists_bound_on_compact_prod_Qdual_of_continuous (d := d) (q := 1) hq hs
      G.smooth.continuous with ⟨C, hC⟩
  refine inverseStandardZakCandidate_continuousOn_of_dominated G (bound := fun _ => C) ?_ ?_
  · intro x hx
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with
      ω hω
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The inverse-Zak candidate is continuous. -/
theorem inverseStandardZakCandidate_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous (inverseStandardZakCandidate G) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : IsCompact (Metric.closedBall x (1 : ℝ)) := isCompact_closedBall x 1
  have hcont := inverseStandardZakCandidate_continuousOn_of_isCompact G hs
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- The time-coordinate part of the Frechet derivative of a smooth standard Zak section. -/
def smoothStandardZakSectionTimeFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) : RealCoord d →L[ℝ] ℂ :=
  (fderiv ℝ G.F (x, ω)).comp (ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))

/-- The candidate Frechet derivative of the inverse-Zak candidate. -/
def inverseStandardZakCandidateFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) : RealCoord d → (RealCoord d →L[ℝ] ℂ) :=
  fun x =>
    ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
      smoothStandardZakSectionTimeFDeriv G x ω

/-- The time-coordinate derivative integrand is continuous on phase space. -/
theorem smoothStandardZakSectionTimeFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous fun p : PhaseSpace d => smoothStandardZakSectionTimeFDeriv G p.1 p.2 := by
  have hfd : Continuous (fderiv ℝ G.F) := G.smooth.continuous_fderiv (by simp)
  have hcomp : Continuous fun p : PhaseSpace d =>
      (ContinuousLinearMap.compL ℝ (RealCoord d) (PhaseSpace d) ℂ)
        (fderiv ℝ G.F p) :=
    (ContinuousLinearMap.compL ℝ (RealCoord d) (PhaseSpace d) ℂ).continuous.comp hfd
  have happly : Continuous fun p : PhaseSpace d =>
      ((ContinuousLinearMap.compL ℝ (RealCoord d) (PhaseSpace d) ℂ)
        (fderiv ℝ G.F p)) (ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d)) :=
    hcomp.clm_apply continuous_const
  simpa [smoothStandardZakSectionTimeFDeriv, ContinuousLinearMap.compL_apply] using happly

/-- The time-coordinate derivative integrand is smooth on phase space. -/
theorem smoothStandardZakSectionTimeFDeriv_contDiff {d : ℕ}
    (G : SmoothStandardZakSection d) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : PhaseSpace d =>
      smoothStandardZakSectionTimeFDeriv G p.1 p.2 := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ G.F) :=
    G.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hinl : ContDiff ℝ (⊤ : ℕ∞) fun _ : PhaseSpace d =>
      ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d) := contDiff_const
  simpa [smoothStandardZakSectionTimeFDeriv] using hfd.clm_comp hinl

/-- The second time-coordinate derivative integrand of a smooth standard Zak section. -/
def smoothStandardZakSectionTimeSecondFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) :
    RealCoord d →L[ℝ] (RealCoord d →L[ℝ] ℂ) :=
  (fderiv ℝ (fun p : PhaseSpace d => smoothStandardZakSectionTimeFDeriv G p.1 p.2)
      (x, ω)).comp (ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))

/-- The second time-coordinate derivative integrand is continuous on phase space. -/
theorem smoothStandardZakSectionTimeSecondFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous fun p : PhaseSpace d => smoothStandardZakSectionTimeSecondFDeriv G p.1 p.2 := by
  have hfd : Continuous
      (fderiv ℝ (fun p : PhaseSpace d => smoothStandardZakSectionTimeFDeriv G p.1 p.2)) :=
    (smoothStandardZakSectionTimeFDeriv_contDiff G).continuous_fderiv (by simp)
  have hinl : Continuous fun _ : PhaseSpace d =>
      ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d) := continuous_const
  simpa [smoothStandardZakSectionTimeSecondFDeriv] using hfd.clm_comp hinl

/-- The second time-coordinate derivative integrand is continuous in the frequency variable. -/
theorem smoothStandardZakSectionTimeSecondFDeriv_continuous_frequency {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    Continuous fun ω : RealCoord d => smoothStandardZakSectionTimeSecondFDeriv G x ω :=
  (smoothStandardZakSectionTimeSecondFDeriv_continuous G).comp
    (continuous_const.prodMk continuous_id)

/-- The named second derivative is the derivative of every first-derivative time slice. -/
theorem smoothStandardZakSectionTimeSecondFDeriv_hasFDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) :
    HasFDerivAt (fun y : RealCoord d => smoothStandardZakSectionTimeFDeriv G y ω)
      (smoothStandardZakSectionTimeSecondFDeriv G x ω) x := by
  have hH : HasFDerivAt
      (fun p : PhaseSpace d => smoothStandardZakSectionTimeFDeriv G p.1 p.2)
      (fderiv ℝ (fun p : PhaseSpace d => smoothStandardZakSectionTimeFDeriv G p.1 p.2)
        (x, ω))
      (x, ω) :=
    (((smoothStandardZakSectionTimeFDeriv_contDiff G).differentiable (by simp)
      (x, ω)).hasFDerivAt)
  have hpair : HasFDerivAt (fun y : RealCoord d => (y, ω))
      (ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d)) x := by
    have hid : HasFDerivAt (fun y : RealCoord d => y)
        (ContinuousLinearMap.id ℝ (RealCoord d)) x := hasFDerivAt_id x
    have hconst : HasFDerivAt (fun _ : RealCoord d => ω)
        (0 : RealCoord d →L[ℝ] RealCoord d) x := hasFDerivAt_const ω x
    simpa [ContinuousLinearMap.inl, ContinuousLinearMap.prod] using hid.prodMk hconst
  simpa [smoothStandardZakSectionTimeSecondFDeriv, Function.comp_def] using hH.comp x hpair

/-- The candidate Frechet derivative of the first derivative integral. -/
def inverseStandardZakCandidateSecondFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) :
    RealCoord d → (RealCoord d →L[ℝ] (RealCoord d →L[ℝ] ℂ)) :=
  fun x =>
    ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
      smoothStandardZakSectionTimeSecondFDeriv G x ω

/-- The `n`th time-coordinate iterated derivative integrand of a smooth standard Zak section. -/
def smoothStandardZakSectionTimeIteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x ω : RealCoord d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ :=
  (iteratedFDeriv ℝ n G.F (x, ω)).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))

/-- The candidate `n`th time derivative of the inverse-Zak candidate. -/
def inverseStandardZakCandidateIteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    RealCoord d → ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ :=
  fun x =>
    ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
      smoothStandardZakSectionTimeIteratedFDeriv G n x ω

/-- The time-coordinate iterated derivative integrand is continuous on phase space. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    Continuous fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G n p.1 p.2 := by
  have hle : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ (⊤ : ℕ∞))
  have hiter : Continuous fun p : PhaseSpace d => iteratedFDeriv ℝ n G.F p :=
    G.smooth.continuous_iteratedFDeriv hle
  let L := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (ι := Fin n) (E := fun _ => RealCoord d)
    (E₁ := fun _ => PhaseSpace d) (F := ℂ)
    (fun _ => ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))
  have hL :
      Continuous fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => PhaseSpace d) ℂ =>
        L A := L.continuous
  simpa [smoothStandardZakSectionTimeIteratedFDeriv, L] using hL.comp hiter

/-- The time-coordinate iterated derivative integrand has any prescribed finite smoothness on
phase space. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_contDiff_nat {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ) :
    ContDiff ℝ freqOrder fun p : PhaseSpace d =>
      smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2 := by
  have hmn : ((freqOrder : WithTop ℕ∞) + (timeOrder : WithTop ℕ∞)) ≤
      ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr
      (le_top : ((freqOrder : ℕ∞) + (timeOrder : ℕ∞)) ≤ (⊤ : ℕ∞))
  have hiter : ContDiff ℝ freqOrder fun p : PhaseSpace d =>
      iteratedFDeriv ℝ timeOrder G.F p :=
    G.smooth.iteratedFDeriv_right hmn
  let L := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (ι := Fin timeOrder) (E := fun _ => RealCoord d)
    (E₁ := fun _ => PhaseSpace d) (F := ℂ)
    (fun _ => ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))
  have hL :
      ContDiff ℝ freqOrder
        (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => PhaseSpace d) ℂ =>
          L A) :=
    L.contDiff
  simpa [smoothStandardZakSectionTimeIteratedFDeriv, L] using hL.comp hiter

/-- The time-coordinate iterated derivative integrand is `C¹` on phase space. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_contDiff_one {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    ContDiff ℝ 1 fun p : PhaseSpace d =>
      smoothStandardZakSectionTimeIteratedFDeriv G n p.1 p.2 := by
  have hmn : ((1 : WithTop ℕ∞) + (n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ∞) + (n : ℕ∞)) ≤ (⊤ : ℕ∞))
  have hiter : ContDiff ℝ 1 fun p : PhaseSpace d => iteratedFDeriv ℝ n G.F p :=
    G.smooth.iteratedFDeriv_right hmn
  let L := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (ι := Fin n) (E := fun _ => RealCoord d)
    (E₁ := fun _ => PhaseSpace d) (F := ℂ)
    (fun _ => ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))
  have hL :
      ContDiff ℝ 1
        (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => PhaseSpace d) ℂ =>
          L A) :=
    L.contDiff
  simpa [smoothStandardZakSectionTimeIteratedFDeriv, L] using hL.comp hiter

/-- Evaluation of a continuous multilinear map at a fixed vector, as a continuous linear map. -/
def continuousMultilinearMapEvalConstCLM {𝕜 : Type*} {ι : Type*}
    {E : ι → Type*} {F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (m : ∀ i, E i) :
    ContinuousMultilinearMap 𝕜 E F →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun A : ContinuousMultilinearMap 𝕜 E F => A m
      map_add' := by
        intro A B
        simp
      map_smul' := by
        intro c A
        simp }
    (∏ i, ‖m i‖)
    (fun A => by
      simpa [mul_comm] using ContinuousMultilinearMap.le_opNorm A m)

/-- The unit frequency-coordinate direction in phase space. -/
def standardFrequencyDirection {d : ℕ} (i : Fin d) : PhaseSpace d :=
  (0, Pi.single i (1 : ℝ))

/-- Repeated directional derivatives in one frequency coordinate of the time-coordinate iterated
derivative integrand.  The value remains a time-derivative multilinear map. -/
def frequencyDirectionalTimeIteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ) (i : Fin d)
    (x ω : RealCoord d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => RealCoord d) ℂ :=
  (iteratedFDeriv ℝ freqOrder
    (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2)
    (x, ω)) (fun _ : Fin freqOrder => standardFrequencyDirection i)

/-- The zero-th frequency-directional derivative is the original time-coordinate iterated
derivative integrand. -/
theorem frequencyDirectionalTimeIteratedFDeriv_zero {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder : ℕ) (i : Fin d)
    (x ω : RealCoord d) :
    frequencyDirectionalTimeIteratedFDeriv G timeOrder 0 i x ω =
      smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω := by
  simp [frequencyDirectionalTimeIteratedFDeriv]

/-- Repeated frequency-directional derivatives of the time-coordinate iterated derivative integrand
are continuous on phase space. -/
theorem frequencyDirectionalTimeIteratedFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ) (i : Fin d) :
    Continuous fun p : PhaseSpace d =>
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i p.1 p.2 := by
  let H : PhaseSpace d → ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => RealCoord d) ℂ :=
    fun p => smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2
  have hH : ContDiff ℝ freqOrder H :=
    smoothStandardZakSectionTimeIteratedFDeriv_contDiff_nat G timeOrder freqOrder
  have hle : (freqOrder : WithTop ℕ∞) ≤ (freqOrder : WithTop ℕ∞) := le_rfl
  have hiter : Continuous fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p :=
    hH.continuous_iteratedFDeriv hle
  exact (continuous_eval_const
    (fun _ : Fin freqOrder => standardFrequencyDirection i)).comp hiter

set_option maxHeartbeats 800000 in
-- Expanding `fderiv_iteratedFDeriv` through fixed-vector multilinear evaluation is costly.
/-- Differentiating the `freqOrder`-th directional frequency derivative in the same frequency
coordinate gives the `freqOrder + 1` directional frequency derivative. -/
theorem frequencyDirectionalTimeIteratedFDeriv_updateCoord_hasDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (i : Fin d) (x ω : RealCoord d) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
        (Function.update ω i s))
      (frequencyDirectionalTimeIteratedFDeriv G timeOrder (freqOrder + 1) i x
        (Function.update ω i t)) t := by
  let E := ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => RealCoord d) ℂ
  let H : PhaseSpace d → E :=
    fun p => smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2
  let v : PhaseSpace d := standardFrequencyDirection i
  let dirs : Fin freqOrder → PhaseSpace d := fun _ => v
  let eval :
      ContinuousMultilinearMap ℝ (fun _ : Fin freqOrder => PhaseSpace d) E →L[ℝ] E :=
    continuousMultilinearMapEvalConstCLM dirs
  let p0 : PhaseSpace d := (x, Function.update ω i t)
  have hH : ContDiff ℝ (freqOrder + 1) H :=
    smoothStandardZakSectionTimeIteratedFDeriv_contDiff_nat G timeOrder (freqOrder + 1)
  have hm : (freqOrder : WithTop ℕ∞) < ((freqOrder + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self freqOrder
  have hdiff : Differentiable ℝ
      (fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p) :=
    ContDiff.differentiable_iteratedFDeriv hm hH
  have hiterHas : HasFDerivAt
      (fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p)
      (fderiv ℝ (fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p) p0) p0 :=
    (hdiff p0).hasFDerivAt
  have hcomp_comp : HasFDerivAt
      (eval ∘ fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p)
      (eval.comp (fderiv ℝ (fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p) p0))
      p0 :=
    (eval.hasFDerivAt (x := iteratedFDeriv ℝ freqOrder H p0)).comp p0 hiterHas
  have hcomp : HasFDerivAt
      (fun p : PhaseSpace d => eval (iteratedFDeriv ℝ freqOrder H p))
      (eval.comp (fderiv ℝ (fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p) p0))
      p0 := by
    simpa [Function.comp_def] using hcomp_comp
  have hconst : HasDerivAt (fun _ : ℝ => x) (0 : RealCoord d) t :=
    hasDerivAt_const t x
  have hfreq :
      HasDerivAt (fun s : ℝ => Function.update ω i s) (Pi.single i (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hasDerivAt_id t
    · simp [hji, hasDerivAt_const t (ω j)]
  have hphase : HasDerivAt (fun s : ℝ => (x, Function.update ω i s)) v t := by
    simpa [v, standardFrequencyDirection] using hconst.prodMk hfreq
  have hslice := hcomp.comp_hasDerivAt t hphase
  have hderiv :
      (eval.comp (fderiv ℝ (fun p : PhaseSpace d => iteratedFDeriv ℝ freqOrder H p) p0)) v =
        frequencyDirectionalTimeIteratedFDeriv G timeOrder (freqOrder + 1) i x
          (Function.update ω i t) := by
    unfold frequencyDirectionalTimeIteratedFDeriv
    dsimp [eval, dirs, p0, H, v]
    rw [fderiv_iteratedFDeriv]
    simp only [continuousMultilinearMapEvalConstCLM, LinearMap.mkContinuous_apply]
    change (iteratedFDeriv ℝ (freqOrder + 1)
          (fun p : PhaseSpace d =>
            smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2)
          (x, Function.update ω i t))
        (Fin.cons (standardFrequencyDirection i) fun _ => standardFrequencyDirection i) =
      (iteratedFDeriv ℝ (freqOrder + 1)
          (fun p : PhaseSpace d =>
            smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2)
          (x, Function.update ω i t))
        (fun _ => standardFrequencyDirection i)
    congr 1
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [← hderiv]
  simpa [frequencyDirectionalTimeIteratedFDeriv, eval, dirs, H, v,
    continuousMultilinearMapEvalConstCLM, Function.comp_def] using hslice

/-- The named time-coordinate iterated derivative is the actual iterated derivative of each
fixed-frequency time slice. -/
theorem iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x ω : RealCoord d) :
    iteratedFDeriv ℝ n (fun y : RealCoord d => G.F (y, ω)) x =
      smoothStandardZakSectionTimeIteratedFDeriv G n x ω := by
  let L := ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d)
  let a : PhaseSpace d := (0, ω)
  have hfun : (fun y : RealCoord d => G.F (y, ω)) = fun y => G.F (L y + a) := by
    funext y
    simp [L, a, ContinuousLinearMap.inl, ContinuousLinearMap.prod]
  rw [hfun]
  change iteratedFDeriv ℝ n ((fun p : PhaseSpace d => G.F (p + a)) ∘ L) x =
    smoothStandardZakSectionTimeIteratedFDeriv G n x ω
  have hfshift : ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d => G.F (p + a)) :=
    G.smooth.comp
      ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d => p)).add
        contDiff_const)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (𝕜 := ℝ) (g := L)
    (hf := hfshift) (x := x) (i := n)
    (hi := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ (⊤ : ℕ∞)))]
  rw [iteratedFDeriv_comp_add_right]
  simp [smoothStandardZakSectionTimeIteratedFDeriv, L, a, ContinuousLinearMap.inl,
    ContinuousLinearMap.prod]

/-- A fixed-frequency time slice of a smooth standard Zak section is smooth. -/
theorem smoothStandardZakSection_timeSlice_contDiff {d : ℕ}
    (G : SmoothStandardZakSection d) (ω : RealCoord d) :
    ContDiff ℝ (⊤ : ℕ∞) fun y : RealCoord d => G.F (y, ω) := by
  exact G.smooth.comp
    ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun y : RealCoord d => y)).prodMk
      contDiff_const)

/-- Time-coordinate iterated derivatives inherit the time-quasiperiodicity of a Zak section. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_time_quasiperiodic {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ) (n : Fin d → ℤ)
    (x ω : RealCoord d) :
    smoothStandardZakSectionTimeIteratedFDeriv G order (x + intVec n) ω =
      twistPhase n ω • smoothStandardZakSectionTimeIteratedFDeriv G order x ω := by
  have hfun :
      (fun y : RealCoord d => G.F (y + intVec n, ω)) =
        fun y : RealCoord d => twistPhase n ω * G.F (y, ω) := by
    funext y
    have hshift : phaseShift n (0 : Fin d → ℤ) (y, ω) = (y + intVec n, ω) := by
      ext j
      · simp [phaseShift]
      · simp [phaseShift, intVec_zero]
    calc
      G.F (y + intVec n, ω) =
          G.F (phaseShift n (0 : Fin d → ℤ) (y, ω)) := by rw [hshift]
      _ = twistPhase n ω * G.F (y, ω) := G.quasiperiodic n 0 (y, ω)
  have hshift_deriv :
      iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y, ω)) (x + intVec n) =
        iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y + intVec n, ω)) x := by
    exact (iteratedFDeriv_comp_add_right (𝕜 := ℝ)
      (f := fun y : RealCoord d => G.F (y, ω)) order (intVec n) x).symm
  have hmul :
      iteratedFDeriv ℝ order (fun y : RealCoord d => twistPhase n ω * G.F (y, ω)) x =
        twistPhase n ω • iteratedFDeriv ℝ order
          (fun y : RealCoord d => G.F (y, ω)) x := by
    let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (twistPhase n ω)
    have hslice : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : RealCoord d => G.F (y, ω)) x :=
      (smoothStandardZakSection_timeSlice_contDiff G ω).contDiffAt
    have hL := L.iteratedFDeriv_comp_left (f := fun y : RealCoord d => G.F (y, ω))
      hslice (i := order)
      (WithTop.coe_le_coe.mpr (le_top : (order : ℕ∞) ≤ (⊤ : ℕ∞)))
    calc
      iteratedFDeriv ℝ order (fun y : RealCoord d => twistPhase n ω * G.F (y, ω)) x =
          iteratedFDeriv ℝ order (L ∘ fun y : RealCoord d => G.F (y, ω)) x := by
            simp [L, Function.comp_def]
      _ = L.compContinuousMultilinearMap
            (iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y, ω)) x) := hL
      _ = twistPhase n ω •
            iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y, ω)) x := by
            ext v
            change L ((iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y, ω)) x) v) =
              twistPhase n ω *
                (iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y, ω)) x) v
            simp [L]
  calc
    smoothStandardZakSectionTimeIteratedFDeriv G order (x + intVec n) ω =
        iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y, ω)) (x + intVec n) :=
          (iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G order
            (x + intVec n) ω).symm
    _ = iteratedFDeriv ℝ order (fun y : RealCoord d => G.F (y + intVec n, ω)) x :=
          hshift_deriv
    _ = iteratedFDeriv ℝ order
          (fun y : RealCoord d => twistPhase n ω * G.F (y, ω)) x := by rw [hfun]
    _ = twistPhase n ω • smoothStandardZakSectionTimeIteratedFDeriv G order x ω := by
          rw [hmul, iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv]

/-- The time-coordinate iterated derivative integrand is invariant under a unit shift in one
frequency coordinate. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_frequency_periodic {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x (ω + Pi.single i (1 : ℝ)) =
      smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω := by
  have hfun :
      (fun y : RealCoord d => G.F (y, ω + Pi.single i (1 : ℝ))) =
        fun y : RealCoord d => G.F (y, ω) := by
    funext y
    let m : Fin d → ℤ := Pi.single i (1 : ℤ)
    have hshift : phaseShift (0 : Fin d → ℤ) m (y, ω) =
        (y, ω + Pi.single i (1 : ℝ)) := by
      ext j
      · simp [phaseShift, intVec]
      · by_cases hji : j = i
        · subst j
          simp [phaseShift, m, intVec]
        · simp [phaseShift, m, intVec, hji]
    have htwist : twistPhase (0 : Fin d → ℤ) ω = 1 := by
      unfold twistPhase Common.dotProduct Common.intVec
      simp
    calc
      G.F (y, ω + Pi.single i (1 : ℝ)) =
          G.F (phaseShift (0 : Fin d → ℤ) m (y, ω)) := by
            rw [hshift]
      _ = twistPhase (0 : Fin d → ℤ) ω * G.F (y, ω) :=
          G.quasiperiodic 0 m (y, ω)
      _ = G.F (y, ω) := by simp [htwist]
  calc
    smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x
        (ω + Pi.single i (1 : ℝ)) =
        iteratedFDeriv ℝ timeOrder
          (fun y : RealCoord d => G.F (y, ω + Pi.single i (1 : ℝ))) x :=
          (iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x
            (ω + Pi.single i (1 : ℝ))).symm
    _ = iteratedFDeriv ℝ timeOrder (fun y : RealCoord d => G.F (y, ω)) x := by
          rw [hfun]
    _ = smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω :=
          iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω

/-- Time-coordinate iterated derivatives are invariant under arbitrary integer frequency shifts. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_frequency_int_periodic {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder : ℕ)
    (x ω : RealCoord d) (m : Fin d → ℤ) :
    smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x (ω + intVec m) =
      smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω := by
  have hfun :
      (fun y : RealCoord d => G.F (y, ω + intVec m)) =
        fun y : RealCoord d => G.F (y, ω) := by
    funext y
    have hshift : phaseShift (0 : Fin d → ℤ) m (y, ω) = (y, ω + intVec m) := by
      ext j
      · simp [phaseShift, intVec_zero]
      · simp [phaseShift]
    have htwist : twistPhase (0 : Fin d → ℤ) ω = 1 := by
      unfold twistPhase Common.dotProduct Common.intVec
      simp
    calc
      G.F (y, ω + intVec m) =
          G.F (phaseShift (0 : Fin d → ℤ) m (y, ω)) := by rw [hshift]
      _ = twistPhase (0 : Fin d → ℤ) ω * G.F (y, ω) :=
          G.quasiperiodic 0 m (y, ω)
      _ = G.F (y, ω) := by simp [htwist]
  calc
    smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x (ω + intVec m) =
        iteratedFDeriv ℝ timeOrder (fun y : RealCoord d => G.F (y, ω + intVec m)) x :=
          (iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x
            (ω + intVec m)).symm
    _ = iteratedFDeriv ℝ timeOrder (fun y : RealCoord d => G.F (y, ω)) x := by
          rw [hfun]
    _ = smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω :=
          iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G timeOrder x ω

/-- Repeated same-coordinate frequency-directional derivatives are invariant under the unit
frequency-coordinate shift. -/
theorem frequencyDirectionalTimeIteratedFDeriv_frequency_periodic {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ) (i : Fin d)
    (x ω : RealCoord d) :
    frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i
        (x + (standardFrequencyDirection i).1) (ω + (standardFrequencyDirection i).2) =
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω := by
  let E := ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => RealCoord d) ℂ
  let H : PhaseSpace d → E :=
    fun p => smoothStandardZakSectionTimeIteratedFDeriv G timeOrder p.1 p.2
  let v : PhaseSpace d := standardFrequencyDirection i
  let p : PhaseSpace d := (x, ω)
  have hfun : (fun p : PhaseSpace d => H (p + v)) = H := by
    funext p
    simpa [H, v, standardFrequencyDirection] using
      smoothStandardZakSectionTimeIteratedFDeriv_frequency_periodic G timeOrder p.1 p.2 i
  have hiter :
      iteratedFDeriv ℝ freqOrder (fun p : PhaseSpace d => H (p + v)) p =
        iteratedFDeriv ℝ freqOrder H p := by
    rw [hfun]
  rw [iteratedFDeriv_comp_add_right] at hiter
  have hpoint : p + v = (x + (standardFrequencyDirection i).1,
      ω + (standardFrequencyDirection i).2) := by
    rfl
  unfold frequencyDirectionalTimeIteratedFDeriv
  dsimp [H, v, p] at hiter ⊢
  rw [← hpoint]
  exact congrArg
    (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin freqOrder => PhaseSpace d) E =>
      A (fun _ : Fin freqOrder => standardFrequencyDirection i)) hiter

/-- A one-coordinate slice of a repeated frequency-directional derivative has periodic endpoints. -/
theorem frequencyDirectionalTimeIteratedFDeriv_updateCoord_endpoint {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
        (Function.update ω i 1) =
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
        (Function.update ω i 0) := by
  have hperiod :=
    frequencyDirectionalTimeIteratedFDeriv_frequency_periodic G timeOrder freqOrder i x
      (Function.update ω i 0)
  have hupdate : Function.update ω i 0 + Pi.single i (1 : ℝ) = Function.update ω i 1 := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [Function.update]
    · simp [Function.update, Pi.single, hji]
  simpa [standardFrequencyDirection, hupdate] using hperiod

/-- A one-coordinate slice of a repeated frequency-directional derivative is continuous. -/
theorem frequencyDirectionalTimeIteratedFDeriv_updateCoord_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    Continuous fun t : ℝ =>
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
        (Function.update ω i t) := by
  have hupdate : Continuous fun t : ℝ => Function.update ω i t := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst j
      simpa using continuous_id
    · simpa [hji] using continuous_const
  have hphase : Continuous fun t : ℝ => (x, Function.update ω i t) :=
    continuous_const.prodMk hupdate
  exact (frequencyDirectionalTimeIteratedFDeriv_continuous G timeOrder freqOrder i).comp hphase

/-- A one-coordinate slice of a repeated frequency-directional derivative is interval-integrable
on `[0, 1]`. -/
theorem frequencyDirectionalTimeIteratedFDeriv_updateCoord_intervalIntegrable {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    IntervalIntegrable
      (fun t : ℝ =>
        frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
          (Function.update ω i t))
      MeasureTheory.volume 0 1 :=
  (frequencyDirectionalTimeIteratedFDeriv_updateCoord_continuous G timeOrder freqOrder x ω i)
    |>.intervalIntegrable 0 1

/-- The time-coordinate iterated derivative integrand is continuous in the frequency variable. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x : RealCoord d) :
    Continuous fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G n x ω :=
  (smoothStandardZakSectionTimeIteratedFDeriv_continuous G n).comp
    (continuous_const.prodMk continuous_id)

/-- The time-coordinate iterated derivative integrand is integrable over the dual rectangle. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_integrableOn {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x : RealCoord d) :
    MeasureTheory.IntegrableOn
      (fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G n x ω)
      (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
      MeasureTheory.volume := by
  exact integrableOn_Qdual_of_continuous_normed (show 0 < (1 : ℕ) by norm_num)
    (smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency G n x)

/-- The time-coordinate iterated derivative integrand is bounded on compact time sets times
`Qdual`. -/
theorem exists_bound_on_compact_prod_Qdual_of_timeIteratedFDeriv {d q : ℕ}
    (hq : 0 < q) (G : SmoothStandardZakSection d) (n : ℕ)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ∃ C : ℝ,
      ∀ x ∈ s, ∀ ω ∈ Qdual (d := d) hq,
        ‖smoothStandardZakSectionTimeIteratedFDeriv G n x ω‖ ≤ C := by
  have hf :
      @Continuous (PhaseSpace d)
        (ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ) _
        (@UniformSpace.toTopologicalSpace
          (ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ)
          (@PseudoMetricSpace.toUniformSpace
            (ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ)
            NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace))
        (fun p => smoothStandardZakSectionTimeIteratedFDeriv G n p.1 p.2) := by
    exact smoothStandardZakSectionTimeIteratedFDeriv_continuous G n
  exact exists_bound_on_compact_prod_Qdual_of_continuous_normed hq hs hf

/-- Repeated same-coordinate frequency-directional derivatives of the time-coordinate iterated
derivative integrand are bounded on compact time sets times `Qdual`. -/
theorem exists_bound_on_compact_prod_Qdual_of_frequencyDirectionalTimeIteratedFDeriv
    {d q : ℕ} (hq : 0 < q) (G : SmoothStandardZakSection d)
    (timeOrder freqOrder : ℕ) (i : Fin d)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ∃ C : ℝ,
      ∀ x ∈ s, ∀ ω ∈ Qdual (d := d) hq,
        ‖frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω‖ ≤ C := by
  exact exists_bound_on_compact_prod_Qdual_of_continuous_normed hq hs
    (frequencyDirectionalTimeIteratedFDeriv_continuous G timeOrder freqOrder i)

/-- Dominated-convergence continuity criterion for the candidate iterated derivative integral. -/
theorem inverseStandardZakCandidateIteratedFDeriv_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ)
    {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖smoothStandardZakSectionTimeIteratedFDeriv G n x ω‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (inverseStandardZakCandidateIteratedFDeriv G n) s := by
  unfold inverseStandardZakCandidateIteratedFDeriv
  let E := ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ
  haveI : SecondCountableTopologyEither (RealCoord d) E :=
    secondCountableTopologyEither_of_left (RealCoord d) E
  apply MeasureTheory.continuousOn_of_dominated (bound := bound)
  · intro x _hx
    exact
      (smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency G n x).aestronglyMeasurable
  · exact h_bound
  · exact h_bound_integrable
  · filter_upwards with ω
    exact ((smoothStandardZakSectionTimeIteratedFDeriv_continuous G n).comp
      (continuous_id.prodMk continuous_const)).continuousOn

/-- The candidate iterated derivative integral is continuous on compact time-coordinate sets. -/
theorem inverseStandardZakCandidateIteratedFDeriv_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (inverseStandardZakCandidateIteratedFDeriv G n) s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases exists_bound_on_compact_prod_Qdual_of_timeIteratedFDeriv hq G n hs with ⟨C, hC⟩
  refine inverseStandardZakCandidateIteratedFDeriv_continuousOn_of_dominated G n
    (bound := fun _ => C) ?_ ?_
  · intro x hx
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with
      ω hω
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The candidate iterated derivative integral is continuous. -/
theorem inverseStandardZakCandidateIteratedFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    Continuous (inverseStandardZakCandidateIteratedFDeriv G n) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : IsCompact (Metric.closedBall x (1 : ℝ)) := isCompact_closedBall x 1
  have hcont := inverseStandardZakCandidateIteratedFDeriv_continuousOn_of_isCompact G n hs
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- The derivative of the `n`th time-coordinate iterated derivative integrand is the curried
`(n + 1)`st integrand. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_hasFDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x ω : RealCoord d) :
    HasFDerivAt (fun y : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G n y ω)
      ((smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω).curryLeft) x := by
  have hlt : (n : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)
  have hiter_has : HasFDerivAt (fun p : PhaseSpace d => iteratedFDeriv ℝ n G.F p)
      (fderiv ℝ (fun p : PhaseSpace d => iteratedFDeriv ℝ n G.F p) (x, ω))
      (x, ω) :=
    ((G.smooth.differentiable_iteratedFDeriv hlt (x, ω)).hasFDerivAt)
  let L := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (ι := Fin n) (E := fun _ => RealCoord d)
    (E₁ := fun _ => PhaseSpace d) (F := ℂ)
    (fun _ => ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d))
  have hL_has :
      HasFDerivAt
        (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => PhaseSpace d) ℂ => L A)
        L (iteratedFDeriv ℝ n G.F (x, ω)) :=
    L.hasFDerivAt
  have hphase : HasFDerivAt
      (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G n p.1 p.2)
      (L.comp (fderiv ℝ (fun p : PhaseSpace d => iteratedFDeriv ℝ n G.F p) (x, ω)))
      (x, ω) := by
    simpa [smoothStandardZakSectionTimeIteratedFDeriv, L, Function.comp_def] using
      hL_has.comp (x, ω) hiter_has
  have hpair : HasFDerivAt (fun y : RealCoord d => (y, ω))
      (ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d)) x := by
    have hid : HasFDerivAt (fun y : RealCoord d => y)
        (ContinuousLinearMap.id ℝ (RealCoord d)) x := hasFDerivAt_id x
    have hconst : HasFDerivAt (fun _ : RealCoord d => ω)
        (0 : RealCoord d →L[ℝ] RealCoord d) x := hasFDerivAt_const ω x
    simpa [ContinuousLinearMap.inl, ContinuousLinearMap.prod] using hid.prodMk hconst
  have hcomp := hphase.comp x hpair
  rw [fderiv_iteratedFDeriv] at hcomp
  simpa [smoothStandardZakSectionTimeIteratedFDeriv, L, Function.comp_def] using hcomp

/-- The curried next iterated time derivative is continuous on phase space. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_curryLeft_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    Continuous fun p : PhaseSpace d =>
      (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) p.1 p.2).curryLeft := by
  let e := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) => RealCoord d) ℂ
  have he :
      Continuous fun A : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ =>
        e A := e.continuous
  change Continuous fun p : PhaseSpace d =>
    e (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) p.1 p.2)
  exact he.comp (smoothStandardZakSectionTimeIteratedFDeriv_continuous G (n + 1))

/-- Currying the next iterated time derivative preserves its operator norm. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_curryLeft_norm {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x ω : RealCoord d) :
    ‖(smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω).curryLeft‖ =
      ‖smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω‖ :=
  ContinuousMultilinearMap.curryLeft_norm
    (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω)

/-- The candidate Frechet derivative of the `n`th candidate iterated derivative integral. -/
def inverseStandardZakCandidateIteratedFDerivFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    RealCoord d → (RealCoord d →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ) :=
  fun x =>
    ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
      (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω).curryLeft

/-- The raw derivative-candidate integral is the curried next named iterated derivative integral. -/
theorem inverseStandardZakCandidateIteratedFDerivFDeriv_eq_curryLeft {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x : RealCoord d) :
    inverseStandardZakCandidateIteratedFDerivFDeriv G n x =
      (inverseStandardZakCandidateIteratedFDeriv G (n + 1) x).curryLeft := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let μ := MeasureTheory.volume.restrict (Qdual (d := d) hq)
  let B :=
    RealCoord d →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ
  letI : SeminormedAddCommGroup B := NormedAddCommGroup.toSeminormedAddCommGroup
  letI : Module ℝ B := NormedSpace.toModule
  let l :
      ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ →ₗ[ℝ] B :=
    { toFun := fun f => f.curryLeft
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L :
      ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ →ₗᵢ[ℝ] B :=
    LinearIsometry.mk l fun f => ContinuousMultilinearMap.curryLeft_norm f
  unfold inverseStandardZakCandidateIteratedFDerivFDeriv inverseStandardZakCandidateIteratedFDeriv
  change (∫ ω, L (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω) ∂ μ) =
    L (∫ ω, smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω ∂ μ)
  exact LinearIsometry.integral_comp_comm L
    (fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω)

set_option synthInstance.maxHeartbeats 100000 in
-- Differentiation under the vector-valued integral needs several second-countability instances.
/-- Dominated differentiation criterion for the all-order candidate derivative integral. -/
theorem inverseStandardZakCandidateIteratedFDeriv_hasFDerivAt_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) {x0 : RealCoord d}
    {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (hs : s ∈ nhds x0)
    (h_bound : ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ∀ x ∈ s,
          ‖(smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω).curryLeft‖ ≤
            bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    HasFDerivAt (inverseStandardZakCandidateIteratedFDeriv G n)
      (inverseStandardZakCandidateIteratedFDerivFDeriv G n x0) x0 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let μ := MeasureTheory.volume.restrict (Qdual (d := d) hq)
  unfold inverseStandardZakCandidateIteratedFDeriv inverseStandardZakCandidateIteratedFDerivFDeriv
  change HasFDerivAt
      (fun x : RealCoord d => ∫ ω, smoothStandardZakSectionTimeIteratedFDeriv G n x ω ∂ μ)
      (∫ ω, (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x0 ω).curryLeft ∂ μ) x0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := fun x ω => smoothStandardZakSectionTimeIteratedFDeriv G n x ω)
    (F' := fun x ω => (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω).curryLeft)
    (bound := bound) hs ?_ ?_ ?_ h_bound h_bound_integrable ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    let E := ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ
    haveI : SecondCountableTopologyEither (RealCoord d) E :=
      secondCountableTopologyEither_of_left (RealCoord d) E
    exact
      (smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency G n x).aestronglyMeasurable
  · exact smoothStandardZakSectionTimeIteratedFDeriv_integrableOn G n x0
  · let E := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ
    haveI : SecondCountableTopologyEither (RealCoord d) E :=
      secondCountableTopologyEither_of_left (RealCoord d) E
    let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => RealCoord d) ℂ
    have he :
        Continuous fun A : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ =>
          e A := e.continuous
    have hmeas :
        MeasureTheory.AEStronglyMeasurable
          (fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x0 ω)
          μ :=
      (smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency G (n + 1) x0)
        |>.aestronglyMeasurable
    change MeasureTheory.AEStronglyMeasurable
      (fun ω : RealCoord d => e (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x0 ω))
      μ
    exact he.comp_aestronglyMeasurable hmeas
  · refine Filter.Eventually.of_forall fun ω x _hx => ?_
    exact smoothStandardZakSectionTimeIteratedFDeriv_hasFDerivAt G n x ω

/-- The `n`th candidate iterated derivative integral has the named Frechet derivative at every
point. -/
theorem inverseStandardZakCandidateIteratedFDeriv_hasFDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x0 : RealCoord d) :
    HasFDerivAt (inverseStandardZakCandidateIteratedFDeriv G n)
      (inverseStandardZakCandidateIteratedFDerivFDeriv G n x0) x0 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let s : Set (RealCoord d) := Metric.closedBall x0 (1 : ℝ)
  have hsCompact : IsCompact s := isCompact_closedBall x0 1
  rcases exists_bound_on_compact_prod_Qdual_of_timeIteratedFDeriv hq G (n + 1) hsCompact
    with ⟨C, hC⟩
  refine inverseStandardZakCandidateIteratedFDeriv_hasFDerivAt_of_dominated G n
    (s := s) (bound := fun _ => C) ?_ ?_ ?_
  · exact Metric.closedBall_mem_nhds x0 zero_lt_one
  · filter_upwards
      [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with ω hω
    intro x hx
    rw [smoothStandardZakSectionTimeIteratedFDeriv_curryLeft_norm]
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The `n`th candidate iterated derivative integral is differentiable. -/
theorem inverseStandardZakCandidateIteratedFDeriv_differentiable {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    Differentiable ℝ (inverseStandardZakCandidateIteratedFDeriv G n) :=
  fun x => (inverseStandardZakCandidateIteratedFDeriv_hasFDerivAt G n x).differentiableAt

/-- The actual Frechet derivative of the `n`th candidate iterated derivative integral is the
named derivative-candidate integral. -/
theorem fderiv_inverseStandardZakCandidateIteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x : RealCoord d) :
    fderiv ℝ (inverseStandardZakCandidateIteratedFDeriv G n) x =
      inverseStandardZakCandidateIteratedFDerivFDeriv G n x :=
  (inverseStandardZakCandidateIteratedFDeriv_hasFDerivAt G n x).fderiv

/-- Dominated-convergence continuity criterion for the derivative-candidate integral of the
`n`th candidate iterated derivative. -/
theorem inverseStandardZakCandidateIteratedFDerivFDeriv_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ)
    {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖(smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω).curryLeft‖ ≤
          bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (inverseStandardZakCandidateIteratedFDerivFDeriv G n) s := by
  unfold inverseStandardZakCandidateIteratedFDerivFDeriv
  apply MeasureTheory.continuousOn_of_dominated (bound := bound)
  · intro x _hx
    let E := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ
    haveI : SecondCountableTopologyEither (RealCoord d) E :=
      secondCountableTopologyEither_of_left (RealCoord d) E
    let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => RealCoord d) ℂ
    have he :
        Continuous fun A : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ =>
          e A := e.continuous
    have hmeas :
        MeasureTheory.AEStronglyMeasurable
          (fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω)
          (MeasureTheory.volume.restrict
            (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))) :=
      (smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency G (n + 1) x)
        |>.aestronglyMeasurable
    change MeasureTheory.AEStronglyMeasurable
      (fun ω : RealCoord d => e (smoothStandardZakSectionTimeIteratedFDeriv G (n + 1) x ω))
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))
    exact he.comp_aestronglyMeasurable hmeas
  · exact h_bound
  · exact h_bound_integrable
  · filter_upwards with ω
    exact ((smoothStandardZakSectionTimeIteratedFDeriv_curryLeft_continuous G n).comp
      (continuous_id.prodMk continuous_const)).continuousOn

/-- The derivative-candidate integral of the `n`th candidate iterated derivative is continuous on
compact time-coordinate sets. -/
theorem inverseStandardZakCandidateIteratedFDerivFDeriv_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (inverseStandardZakCandidateIteratedFDerivFDeriv G n) s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases exists_bound_on_compact_prod_Qdual_of_timeIteratedFDeriv hq G (n + 1) hs with ⟨C, hC⟩
  refine inverseStandardZakCandidateIteratedFDerivFDeriv_continuousOn_of_dominated G n
    (bound := fun _ => C) ?_ ?_
  · intro x hx
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with
      ω hω
    rw [smoothStandardZakSectionTimeIteratedFDeriv_curryLeft_norm]
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The derivative-candidate integral of the `n`th candidate iterated derivative is continuous. -/
theorem inverseStandardZakCandidateIteratedFDerivFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    Continuous (inverseStandardZakCandidateIteratedFDerivFDeriv G n) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : IsCompact (Metric.closedBall x (1 : ℝ)) := isCompact_closedBall x 1
  have hcont := inverseStandardZakCandidateIteratedFDerivFDeriv_continuousOn_of_isCompact G n hs
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- Every candidate iterated derivative integral is `C¹`. -/
theorem inverseStandardZakCandidateIteratedFDeriv_contDiff_one {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    ContDiff ℝ 1 (inverseStandardZakCandidateIteratedFDeriv G n) := by
  have hFDeriv :
      fderiv ℝ (inverseStandardZakCandidateIteratedFDeriv G n) =
        inverseStandardZakCandidateIteratedFDerivFDeriv G n := by
    funext x
    exact fderiv_inverseStandardZakCandidateIteratedFDeriv G n x
  rw [contDiff_one_iff_fderiv]
  refine ⟨inverseStandardZakCandidateIteratedFDeriv_differentiable G n, ?_⟩
  rw [hFDeriv]
  exact inverseStandardZakCandidateIteratedFDerivFDeriv_continuous G n

/-- Every named iterated derivative integral is `C^k` for each finite `k`. -/
theorem inverseStandardZakCandidateIteratedFDeriv_contDiff_nat {d : ℕ}
    (G : SmoothStandardZakSection d) (n k : ℕ) :
    ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞)
      (inverseStandardZakCandidateIteratedFDeriv G n) := by
  induction k generalizing n with
  | zero =>
      change ContDiff ℝ (0 : WithTop ℕ∞) (inverseStandardZakCandidateIteratedFDeriv G n)
      rw [contDiff_zero]
      exact inverseStandardZakCandidateIteratedFDeriv_continuous G n
  | succ k ih =>
      change ContDiff ℝ (((k : ℕ∞) : WithTop ℕ∞) + 1)
        (inverseStandardZakCandidateIteratedFDeriv G n)
      rw [contDiff_succ_iff_fderiv]
      refine ⟨inverseStandardZakCandidateIteratedFDeriv_differentiable G n, ?_, ?_⟩
      · intro h
        simp at h
      · have hFDeriv :
            fderiv ℝ (inverseStandardZakCandidateIteratedFDeriv G n) =
              fun x : RealCoord d =>
                (inverseStandardZakCandidateIteratedFDeriv G (n + 1) x).curryLeft := by
          funext x
          rw [fderiv_inverseStandardZakCandidateIteratedFDeriv]
          exact inverseStandardZakCandidateIteratedFDerivFDeriv_eq_curryLeft G n x
        rw [hFDeriv]
        let B :=
          RealCoord d →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => RealCoord d) ℂ
        letI : SeminormedAddCommGroup B := NormedAddCommGroup.toSeminormedAddCommGroup
        letI : Module ℝ B := NormedSpace.toModule
        let l :
            ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ →ₗ[ℝ] B :=
          { toFun := fun f => f.curryLeft
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let L :
            ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => RealCoord d) ℂ →ₗᵢ[ℝ] B :=
          LinearIsometry.mk l fun f => ContinuousMultilinearMap.curryLeft_norm f
        change ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞)
          (L ∘ inverseStandardZakCandidateIteratedFDeriv G (n + 1))
        exact L.contDiff.comp (ih (n + 1))

/-- Every named iterated derivative integral is smooth. -/
theorem inverseStandardZakCandidateIteratedFDeriv_contDiff {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (inverseStandardZakCandidateIteratedFDeriv G n) := by
  rw [contDiff_iff_forall_nat_le]
  intro m _hm
  exact inverseStandardZakCandidateIteratedFDeriv_contDiff_nat G n m

/-- The zero-arity named iterated derivative integral recovers the inverse-Zak candidate. -/
theorem inverseStandardZakCandidateIteratedFDeriv_zero_curry0 {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    (inverseStandardZakCandidateIteratedFDeriv G 0 x).curry0 =
      inverseStandardZakCandidate G x := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let μ := MeasureTheory.volume.restrict (Qdual (d := d) hq)
  let e := continuousMultilinearCurryFin0 ℝ (RealCoord d) ℂ
  unfold inverseStandardZakCandidateIteratedFDeriv inverseStandardZakCandidate
  change e (∫ ω, smoothStandardZakSectionTimeIteratedFDeriv G 0 x ω ∂ μ) =
    ∫ ω, G.F (x, ω) ∂ μ
  calc
    e (∫ ω, smoothStandardZakSectionTimeIteratedFDeriv G 0 x ω ∂ μ)
        = ∫ ω, e (smoothStandardZakSectionTimeIteratedFDeriv G 0 x ω) ∂ μ := by
          exact (LinearIsometry.integral_comp_comm e.toLinearIsometry
            (fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G 0 x ω)).symm
    _ = ∫ ω, G.F (x, ω) ∂ μ := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with ω
          simp [e, smoothStandardZakSectionTimeIteratedFDeriv]

/-- The named iterated derivative integral agrees with Lean's actual iterated Frechet derivative
of the inverse-Zak candidate. -/
theorem iteratedFDeriv_inverseStandardZakCandidate_eq {d : ℕ}
    (G : SmoothStandardZakSection d) (n : ℕ) (x : RealCoord d) :
    iteratedFDeriv ℝ n (inverseStandardZakCandidate G) x =
      inverseStandardZakCandidateIteratedFDeriv G n x := by
  induction n generalizing x with
  | zero =>
      let e := continuousMultilinearCurryFin0 ℝ (RealCoord d) ℂ
      apply e.injective
      simpa [e] using (inverseStandardZakCandidateIteratedFDeriv_zero_curry0 G x).symm
  | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      change (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (n + 1) => RealCoord d) ℂ).symm
          (fderiv ℝ (iteratedFDeriv ℝ n (inverseStandardZakCandidate G)) x) =
        inverseStandardZakCandidateIteratedFDeriv G (n + 1) x
      have hfun : iteratedFDeriv ℝ n (inverseStandardZakCandidate G) =
          inverseStandardZakCandidateIteratedFDeriv G n := by
        funext y
        exact ih y
      rw [hfun, fderiv_inverseStandardZakCandidateIteratedFDeriv]
      rw [inverseStandardZakCandidateIteratedFDerivFDeriv_eq_curryLeft]
      let e := continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => RealCoord d) ℂ
      exact e.symm_apply_apply (inverseStandardZakCandidateIteratedFDeriv G (n + 1) x)

/-- The inverse-Zak candidate is smooth in the time variable. -/
theorem inverseStandardZakCandidate_contDiff {d : ℕ}
    (G : SmoothStandardZakSection d) :
    ContDiff ℝ (⊤ : ℕ∞) (inverseStandardZakCandidate G) := by
  let e := continuousMultilinearCurryFin0 ℝ (RealCoord d) ℂ
  have hcomp : ContDiff ℝ (⊤ : ℕ∞)
      (e ∘ inverseStandardZakCandidateIteratedFDeriv G 0) :=
    e.contDiff.comp (inverseStandardZakCandidateIteratedFDeriv_contDiff G 0)
  have hEq : e ∘ inverseStandardZakCandidateIteratedFDeriv G 0 =
      inverseStandardZakCandidate G := by
    funext x
    exact inverseStandardZakCandidateIteratedFDeriv_zero_curry0 G x
  rw [hEq] at hcomp
  exact hcomp

/-- Package the inverse-Zak candidate as a Schwartz function once rapid decay of all named
iterated derivative integrals is available. -/
def inverseZakSchwartzOfDecay {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : ∀ k n : ℕ,
      ∃ C : ℝ,
        ∀ x : RealCoord d,
          ‖x‖ ^ k * ‖inverseStandardZakCandidateIteratedFDeriv G n x‖ ≤ C) :
    SchwartzMap (RealCoord d) ℂ where
  toFun := inverseStandardZakCandidate G
  smooth' := inverseStandardZakCandidate_contDiff G
  decay' := by
    intro k n
    rcases hdecay k n with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro x
    rw [iteratedFDeriv_inverseStandardZakCandidate_eq]
    exact hC x

theorem inverseZakSchwartzOfDecay_apply {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : ∀ k n : ℕ,
      ∃ C : ℝ,
        ∀ x : RealCoord d,
          ‖x‖ ^ k * ‖inverseStandardZakCandidateIteratedFDeriv G n x‖ ≤ C)
    (x : RealCoord d) :
    inverseZakSchwartzOfDecay G hdecay x = inverseStandardZakCandidate G x :=
  rfl

/-- The standard inverse-Zak theorem follows once every smooth quasiperiodic section has rapid
decay for the inverse candidate and the resulting Schwartz candidate reconstructs the section. -/
theorem StandardInverseZakTheorem.of_candidate_decay_and_reconstruction {d : ℕ}
    (hdecay : ∀ G : SmoothStandardZakSection d, ∀ k n : ℕ,
      ∃ C : ℝ,
        ∀ x : RealCoord d,
          ‖x‖ ^ k * ‖inverseStandardZakCandidateIteratedFDeriv G n x‖ ≤ C)
    (hreconstruct : ∀ G : SmoothStandardZakSection d,
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
          (inverseZakSchwartzOfDecay G (hdecay G)) =
        G.F) :
    StandardInverseZakTheorem d := by
  intro G
  exact ⟨inverseZakSchwartzOfDecay G (hdecay G), hreconstruct G⟩

/-- The time-coordinate derivative integrand is continuous in the frequency variable. -/
theorem smoothStandardZakSectionTimeFDeriv_continuous_frequency {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    Continuous fun ω : RealCoord d => smoothStandardZakSectionTimeFDeriv G x ω :=
  (smoothStandardZakSectionTimeFDeriv_continuous G).comp
    (continuous_const.prodMk continuous_id)

/-- The named time-coordinate derivative is the derivative of every time slice. -/
theorem smoothStandardZakSectionTimeFDeriv_hasFDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) :
    HasFDerivAt (fun y : RealCoord d => G.F (y, ω))
      (smoothStandardZakSectionTimeFDeriv G x ω) x := by
  have hG : HasFDerivAt G.F (fderiv ℝ G.F (x, ω)) (x, ω) :=
    ((G.smooth.differentiable (by simp) (x, ω)).hasFDerivAt)
  have hpair : HasFDerivAt (fun y : RealCoord d => (y, ω))
      (ContinuousLinearMap.inl ℝ (RealCoord d) (RealCoord d)) x := by
    have hid : HasFDerivAt (fun y : RealCoord d => y)
        (ContinuousLinearMap.id ℝ (RealCoord d)) x := hasFDerivAt_id x
    have hconst : HasFDerivAt (fun _ : RealCoord d => ω)
        (0 : RealCoord d →L[ℝ] RealCoord d) x := hasFDerivAt_const ω x
    simpa [ContinuousLinearMap.inl, ContinuousLinearMap.prod] using hid.prodMk hconst
  simpa [smoothStandardZakSectionTimeFDeriv, Function.comp_def] using hG.comp x hpair

/-- The time-coordinate derivative integrand is bounded on compact time sets times `Qdual`. -/
theorem exists_bound_on_compact_prod_Qdual_of_timeFDeriv {d q : ℕ} (hq : 0 < q)
    (G : SmoothStandardZakSection d)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ∃ C : ℝ,
      ∀ x ∈ s, ∀ ω ∈ Qdual (d := d) hq,
        ‖smoothStandardZakSectionTimeFDeriv G x ω‖ ≤ C := by
  let f : PhaseSpace d → ℂ :=
    fun p => ((‖smoothStandardZakSectionTimeFDeriv G p.1 p.2‖ : ℝ) : ℂ)
  have hf : Continuous f := by
    exact Complex.ofRealCLM.continuous.comp
      ((smoothStandardZakSectionTimeFDeriv_continuous G).norm)
  rcases exists_bound_on_compact_prod_Qdual_of_continuous hq hs hf with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx ω hω
  have hnonneg : 0 ≤ ‖smoothStandardZakSectionTimeFDeriv G x ω‖ := norm_nonneg _
  simpa [f, RCLike.norm_ofReal, abs_of_nonneg hnonneg] using
    hC x hx ω hω

/-- Dominated differentiation criterion for the inverse-Zak candidate. -/
theorem inverseStandardZakCandidate_hasFDerivAt_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) {x0 : RealCoord d} {s : Set (RealCoord d)}
    {bound : RealCoord d → ℝ}
    (hs : s ∈ nhds x0)
    (h_bound : ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ∀ x ∈ s, ‖smoothStandardZakSectionTimeFDeriv G x ω‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    HasFDerivAt (inverseStandardZakCandidate G) (inverseStandardZakCandidateFDeriv G x0)
      x0 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let μ := MeasureTheory.volume.restrict (Qdual (d := d) hq)
  unfold inverseStandardZakCandidate inverseStandardZakCandidateFDeriv
  change HasFDerivAt (fun x : RealCoord d => ∫ ω, G.F (x, ω) ∂ μ)
      (∫ ω, smoothStandardZakSectionTimeFDeriv G x0 ω ∂ μ) x0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := fun x ω => G.F (x, ω))
    (F' := fun x ω => smoothStandardZakSectionTimeFDeriv G x ω)
    (bound := bound) hs ?_ ?_ ?_ h_bound h_bound_integrable ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (G.smooth.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact inverseStandardZakCandidate_integrableOn G x0
  · exact (smoothStandardZakSectionTimeFDeriv_continuous_frequency G x0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω x _hx => ?_
    exact smoothStandardZakSectionTimeFDeriv_hasFDerivAt G x ω

/-- The inverse-Zak candidate has a Frechet derivative at every point. -/
theorem inverseStandardZakCandidate_hasFDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (x0 : RealCoord d) :
    HasFDerivAt (inverseStandardZakCandidate G) (inverseStandardZakCandidateFDeriv G x0)
      x0 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let s : Set (RealCoord d) := Metric.closedBall x0 (1 : ℝ)
  have hsCompact : IsCompact s := isCompact_closedBall x0 1
  rcases exists_bound_on_compact_prod_Qdual_of_timeFDeriv hq G hsCompact with ⟨C, hC⟩
  refine inverseStandardZakCandidate_hasFDerivAt_of_dominated G
    (s := s) (bound := fun _ => C) ?_ ?_ ?_
  · exact Metric.closedBall_mem_nhds x0 zero_lt_one
  · filter_upwards
      [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with ω hω
    intro x hx
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The inverse-Zak candidate is differentiable. -/
theorem inverseStandardZakCandidate_differentiable {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Differentiable ℝ (inverseStandardZakCandidate G) :=
  fun x => (inverseStandardZakCandidate_hasFDerivAt G x).differentiableAt

/-- Dominated-convergence continuity criterion for the candidate derivative. -/
theorem inverseStandardZakCandidateFDeriv_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖smoothStandardZakSectionTimeFDeriv G x ω‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (inverseStandardZakCandidateFDeriv G) s := by
  unfold inverseStandardZakCandidateFDeriv
  apply MeasureTheory.continuousOn_of_dominated (bound := bound)
  · intro x _hx
    exact (smoothStandardZakSectionTimeFDeriv_continuous_frequency G x).aestronglyMeasurable
  · exact h_bound
  · exact h_bound_integrable
  · filter_upwards with ω
    exact ((smoothStandardZakSectionTimeFDeriv_continuous G).comp
      (continuous_id.prodMk continuous_const)).continuousOn

/-- The candidate derivative is continuous on compact time-coordinate sets. -/
theorem inverseStandardZakCandidateFDeriv_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (inverseStandardZakCandidateFDeriv G) s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases exists_bound_on_compact_prod_Qdual_of_timeFDeriv hq G hs with ⟨C, hC⟩
  refine inverseStandardZakCandidateFDeriv_continuousOn_of_dominated G
    (bound := fun _ => C) ?_ ?_
  · intro x hx
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with
      ω hω
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The candidate derivative is continuous. -/
theorem inverseStandardZakCandidateFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous (inverseStandardZakCandidateFDeriv G) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : IsCompact (Metric.closedBall x (1 : ℝ)) := isCompact_closedBall x 1
  have hcont := inverseStandardZakCandidateFDeriv_continuousOn_of_isCompact G hs
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- The actual Frechet derivative of the inverse-Zak candidate is the named integral. -/
theorem fderiv_inverseStandardZakCandidate {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    fderiv ℝ (inverseStandardZakCandidate G) x = inverseStandardZakCandidateFDeriv G x :=
  (inverseStandardZakCandidate_hasFDerivAt G x).fderiv

/-- The Frechet derivative of the inverse-Zak candidate is continuous. -/
theorem inverseStandardZakCandidate_fderiv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous (fderiv ℝ (inverseStandardZakCandidate G)) := by
  rw [show fderiv ℝ (inverseStandardZakCandidate G) = inverseStandardZakCandidateFDeriv G by
    funext x
    exact fderiv_inverseStandardZakCandidate G x]
  exact inverseStandardZakCandidateFDeriv_continuous G

/-- The inverse-Zak candidate is `C¹`. -/
theorem inverseStandardZakCandidate_contDiff_one {d : ℕ}
    (G : SmoothStandardZakSection d) :
    ContDiff ℝ 1 (inverseStandardZakCandidate G) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨inverseStandardZakCandidate_differentiable G,
    inverseStandardZakCandidate_fderiv_continuous G⟩

/-- Dominated differentiation criterion for the first derivative integral. -/
theorem inverseStandardZakCandidateFDeriv_hasFDerivAt_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) {x0 : RealCoord d} {s : Set (RealCoord d)}
    {bound : RealCoord d → ℝ}
    (hs : s ∈ nhds x0)
    (h_bound : ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ∀ x ∈ s, ‖smoothStandardZakSectionTimeSecondFDeriv G x ω‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    HasFDerivAt (inverseStandardZakCandidateFDeriv G)
      (inverseStandardZakCandidateSecondFDeriv G x0) x0 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let μ := MeasureTheory.volume.restrict (Qdual (d := d) hq)
  unfold inverseStandardZakCandidateFDeriv inverseStandardZakCandidateSecondFDeriv
  change HasFDerivAt
      (fun x : RealCoord d => ∫ ω, smoothStandardZakSectionTimeFDeriv G x ω ∂ μ)
      (∫ ω, smoothStandardZakSectionTimeSecondFDeriv G x0 ω ∂ μ) x0
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := fun x ω => smoothStandardZakSectionTimeFDeriv G x ω)
    (F' := fun x ω => smoothStandardZakSectionTimeSecondFDeriv G x ω)
    (bound := bound) hs ?_ ?_ ?_ h_bound h_bound_integrable ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (smoothStandardZakSectionTimeFDeriv_continuous_frequency G x).aestronglyMeasurable
  · exact integrableOn_Qdual_of_continuous_normed hq
      (smoothStandardZakSectionTimeFDeriv_continuous_frequency G x0)
  · exact (smoothStandardZakSectionTimeSecondFDeriv_continuous_frequency G x0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω x _hx => ?_
    exact smoothStandardZakSectionTimeSecondFDeriv_hasFDerivAt G x ω

/-- Dominated-convergence continuity criterion for the second derivative integral. -/
theorem inverseStandardZakCandidateSecondFDeriv_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖smoothStandardZakSectionTimeSecondFDeriv G x ω‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (inverseStandardZakCandidateSecondFDeriv G) s := by
  unfold inverseStandardZakCandidateSecondFDeriv
  apply MeasureTheory.continuousOn_of_dominated (bound := bound)
  · intro x _hx
    exact (smoothStandardZakSectionTimeSecondFDeriv_continuous_frequency G x).aestronglyMeasurable
  · exact h_bound
  · exact h_bound_integrable
  · filter_upwards with ω
    exact ((smoothStandardZakSectionTimeSecondFDeriv_continuous G).comp
      (continuous_id.prodMk continuous_const)).continuousOn

/-- The second time-coordinate derivative integrand is bounded on compact time sets times
`Qdual`. -/
theorem exists_bound_on_compact_prod_Qdual_of_timeSecondFDeriv {d q : ℕ} (hq : 0 < q)
    (G : SmoothStandardZakSection d)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ∃ C : ℝ,
      ∀ x ∈ s, ∀ ω ∈ Qdual (d := d) hq,
        ‖smoothStandardZakSectionTimeSecondFDeriv G x ω‖ ≤ C := by
  have hf :
      @Continuous (PhaseSpace d) (RealCoord d →L[ℝ] (RealCoord d →L[ℝ] ℂ)) _
        (@UniformSpace.toTopologicalSpace (RealCoord d →L[ℝ] (RealCoord d →L[ℝ] ℂ))
          (@PseudoMetricSpace.toUniformSpace (RealCoord d →L[ℝ] (RealCoord d →L[ℝ] ℂ))
            NormedAddCommGroup.toSeminormedAddCommGroup.toPseudoMetricSpace))
        (fun p => smoothStandardZakSectionTimeSecondFDeriv G p.1 p.2) := by
    exact smoothStandardZakSectionTimeSecondFDeriv_continuous G
  exact exists_bound_on_compact_prod_Qdual_of_continuous_normed hq hs hf

/-- A global dominated second-derivative bound gives a `C²` inverse-Zak candidate. -/
theorem inverseStandardZakCandidate_contDiff_two_of_global_second_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) {bound : RealCoord d → ℝ}
    (h_bound : ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ∀ x : RealCoord d, ‖smoothStandardZakSectionTimeSecondFDeriv G x ω‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContDiff ℝ 2 (inverseStandardZakCandidate G) := by
  have hHas : ∀ x : RealCoord d,
      HasFDerivAt (inverseStandardZakCandidateFDeriv G)
        (inverseStandardZakCandidateSecondFDeriv G x) x := by
    intro x
    refine inverseStandardZakCandidateFDeriv_hasFDerivAt_of_dominated G
      (x0 := x) (s := Set.univ) (bound := bound) Filter.univ_mem ?_ h_bound_integrable
    exact h_bound.mono fun ω hω y _hy => hω y
  have hSecondCont : Continuous (inverseStandardZakCandidateSecondFDeriv G) := by
    rw [← continuousOn_univ]
    refine inverseStandardZakCandidateSecondFDeriv_continuousOn_of_dominated G
      (s := Set.univ) (bound := bound) ?_ h_bound_integrable
    intro x _hx
    exact h_bound.mono fun ω hω => hω x
  have hDiffDeriv : Differentiable ℝ (inverseStandardZakCandidateFDeriv G) :=
    fun x => (hHas x).differentiableAt
  have hFDerivDeriv :
      fderiv ℝ (inverseStandardZakCandidateFDeriv G) =
        inverseStandardZakCandidateSecondFDeriv G := by
    funext x
    exact (hHas x).fderiv
  have hDerivCont : Continuous (fderiv ℝ (inverseStandardZakCandidateFDeriv G)) := by
    rw [hFDerivDeriv]
    exact hSecondCont
  have hDerivC1 : ContDiff ℝ 1 (inverseStandardZakCandidateFDeriv G) := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨hDiffDeriv, hDerivCont⟩
  change ContDiff ℝ ((1 : ℕ∞) + 1) (inverseStandardZakCandidate G)
  rw [contDiff_succ_iff_fderiv]
  refine ⟨inverseStandardZakCandidate_differentiable G, ?_, ?_⟩
  · intro htop
    simp at htop
  · have hFDerivCandidate :
        fderiv ℝ (inverseStandardZakCandidate G) = inverseStandardZakCandidateFDeriv G := by
      funext x
      exact fderiv_inverseStandardZakCandidate G x
    rw [hFDerivCandidate]
    exact hDerivC1

/-- The candidate derivative has the named second derivative at every point. -/
theorem inverseStandardZakCandidateFDeriv_hasFDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (x0 : RealCoord d) :
    HasFDerivAt (inverseStandardZakCandidateFDeriv G)
      (inverseStandardZakCandidateSecondFDeriv G x0) x0 := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let s : Set (RealCoord d) := Metric.closedBall x0 (1 : ℝ)
  have hsCompact : IsCompact s := isCompact_closedBall x0 1
  rcases exists_bound_on_compact_prod_Qdual_of_timeSecondFDeriv hq G hsCompact with ⟨C, hC⟩
  refine inverseStandardZakCandidateFDeriv_hasFDerivAt_of_dominated G
    (s := s) (bound := fun _ => C) ?_ ?_ ?_
  · exact Metric.closedBall_mem_nhds x0 zero_lt_one
  · filter_upwards
      [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with ω hω
    intro x hx
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The candidate derivative is differentiable. -/
theorem inverseStandardZakCandidateFDeriv_differentiable {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Differentiable ℝ (inverseStandardZakCandidateFDeriv G) :=
  fun x => (inverseStandardZakCandidateFDeriv_hasFDerivAt G x).differentiableAt

/-- The second derivative integral is continuous on compact time-coordinate sets. -/
theorem inverseStandardZakCandidateSecondFDeriv_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (inverseStandardZakCandidateSecondFDeriv G) s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases exists_bound_on_compact_prod_Qdual_of_timeSecondFDeriv hq G hs with ⟨C, hC⟩
  refine inverseStandardZakCandidateSecondFDeriv_continuousOn_of_dominated G
    (bound := fun _ => C) ?_ ?_
  · intro x hx
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with
      ω hω
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- The second derivative integral is continuous. -/
theorem inverseStandardZakCandidateSecondFDeriv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous (inverseStandardZakCandidateSecondFDeriv G) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : IsCompact (Metric.closedBall x (1 : ℝ)) := isCompact_closedBall x 1
  have hcont := inverseStandardZakCandidateSecondFDeriv_continuousOn_of_isCompact G hs
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- The actual Frechet derivative of the candidate derivative is the named second derivative. -/
theorem fderiv_inverseStandardZakCandidateFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    fderiv ℝ (inverseStandardZakCandidateFDeriv G) x =
      inverseStandardZakCandidateSecondFDeriv G x :=
  (inverseStandardZakCandidateFDeriv_hasFDerivAt G x).fderiv

/-- The Frechet derivative of the candidate derivative is continuous. -/
theorem inverseStandardZakCandidateFDeriv_fderiv_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) :
    Continuous (fderiv ℝ (inverseStandardZakCandidateFDeriv G)) := by
  have hFDeriv :
      fderiv ℝ (inverseStandardZakCandidateFDeriv G) =
        inverseStandardZakCandidateSecondFDeriv G := by
    funext x
    exact fderiv_inverseStandardZakCandidateFDeriv G x
  rw [hFDeriv]
  exact inverseStandardZakCandidateSecondFDeriv_continuous G

/-- The candidate derivative is `C¹`. -/
theorem inverseStandardZakCandidateFDeriv_contDiff_one {d : ℕ}
    (G : SmoothStandardZakSection d) :
    ContDiff ℝ 1 (inverseStandardZakCandidateFDeriv G) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨inverseStandardZakCandidateFDeriv_differentiable G,
    inverseStandardZakCandidateFDeriv_fderiv_continuous G⟩

/-- The inverse-Zak candidate is `C²`. -/
theorem inverseStandardZakCandidate_contDiff_two {d : ℕ}
    (G : SmoothStandardZakSection d) :
    ContDiff ℝ 2 (inverseStandardZakCandidate G) := by
  change ContDiff ℝ ((1 : ℕ∞) + 1) (inverseStandardZakCandidate G)
  rw [contDiff_succ_iff_fderiv]
  refine ⟨inverseStandardZakCandidate_differentiable G, ?_, ?_⟩
  · intro htop
    simp at htop
  · have hFDerivCandidate :
        fderiv ℝ (inverseStandardZakCandidate G) = inverseStandardZakCandidateFDeriv G := by
      funext x
      exact fderiv_inverseStandardZakCandidate G x
    rw [hFDerivCandidate]
    exact inverseStandardZakCandidateFDeriv_contDiff_one G

/-- The twisted inverse-Zak fiber coefficient integrand is integrable over the dual rectangle. -/
theorem inverseStandardZakTimeCoefficient_integrableOn {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) :
    MeasureTheory.IntegrableOn (fun ω : RealCoord d => twistPhase n ω * G.F (x, ω))
      (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
      MeasureTheory.volume := by
  have hF : Continuous fun ω : RealCoord d => G.F (x, ω) :=
    G.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous fun ω : RealCoord d => twistPhase n ω * G.F (x, ω) :=
    (twistPhase_continuous n).mul hF
  exact integrableOn_Qdual_of_continuous (show 0 < (1 : ℕ) by norm_num) hcont

/-- Dominated-convergence continuity criterion for twisted inverse-Zak fiber coefficients. -/
theorem inverseStandardZakTimeCoefficient_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ)
    {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖twistPhase n ω * G.F (x, ω)‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (fun x => inverseStandardZakTimeCoefficient G n x) s := by
  unfold inverseStandardZakTimeCoefficient
  apply MeasureTheory.continuousOn_of_dominated (bound := bound)
  · intro x _hx
    have hF : Continuous fun ω : RealCoord d => G.F (x, ω) :=
      G.smooth.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((twistPhase_continuous n).mul hF).aestronglyMeasurable
  · exact h_bound
  · exact h_bound_integrable
  · filter_upwards with ω
    have hF : Continuous fun x : RealCoord d => G.F (x, ω) :=
      G.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    exact (continuous_const.mul hF).continuousOn

/-- Twisted inverse-Zak fiber coefficients are continuous on compact time-coordinate sets. -/
theorem inverseStandardZakTimeCoefficient_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (fun x => inverseStandardZakTimeCoefficient G n x) s := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have hphase : Continuous fun p : PhaseSpace d => twistPhase n p.2 * G.F p :=
    ((twistPhase_continuous n).comp continuous_snd).mul G.smooth.continuous
  rcases exists_bound_on_compact_prod_Qdual_of_continuous (d := d) (q := 1) hq hs
      hphase with ⟨C, hC⟩
  refine inverseStandardZakTimeCoefficient_continuousOn_of_dominated G n (bound := fun _ => C)
    ?_ ?_
  · intro x hx
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Qdual (d := d) hq)] with
      ω hω
    exact hC x hx ω hω
  · have hfinite : MeasureTheory.volume (Qdual (d := d) hq) < ⊤ :=
      measure_Qdual_lt_top hq
    haveI :
        MeasureTheory.IsFiniteMeasure
          (MeasureTheory.volume.restrict (Qdual (d := d) hq)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply_univ]
        exact hfinite⟩
    exact MeasureTheory.integrable_const C

/-- Twisted inverse-Zak fiber coefficients are continuous. -/
theorem inverseStandardZakTimeCoefficient_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    Continuous fun x => inverseStandardZakTimeCoefficient G n x := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : IsCompact (Metric.closedBall x (1 : ℝ)) := isCompact_closedBall x 1
  have hcont := inverseStandardZakTimeCoefficient_continuousOn_of_isCompact G n hs
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- Reconstruction-facing inverse-Zak Fourier coefficient.

The sign is chosen so that a genuine Schwartz Zak section gives the sample `f (x - n)`. -/
def inverseZakFourierCoefficient {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) : ℂ :=
  inverseStandardZakTimeCoefficient G (-n) x

/-- The inverse-Zak Fourier coefficient integrand is integrable over the dual rectangle. -/
theorem inverseZakFourierCoefficient_integrableOn {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) :
    MeasureTheory.IntegrableOn (fun ω : RealCoord d => twistPhase (-n) ω * G.F (x, ω))
      (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
      MeasureTheory.volume :=
  inverseStandardZakTimeCoefficient_integrableOn G (-n) x

/-- Dominated-convergence continuity criterion for reconstruction-facing coefficients. -/
theorem inverseZakFourierCoefficient_continuousOn_of_dominated {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ)
    {s : Set (RealCoord d)} {bound : RealCoord d → ℝ}
    (h_bound : ∀ x ∈ s,
      ∀ᵐ ω ∂MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)),
        ‖twistPhase (-n) ω * G.F (x, ω)‖ ≤ bound ω)
    (h_bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    ContinuousOn (fun x => inverseZakFourierCoefficient G n x) s := by
  simpa [inverseZakFourierCoefficient] using
    inverseStandardZakTimeCoefficient_continuousOn_of_dominated G (-n) h_bound
      h_bound_integrable

/-- Reconstruction-facing coefficients are continuous on compact time-coordinate sets. -/
theorem inverseZakFourierCoefficient_continuousOn_of_isCompact {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ)
    {s : Set (RealCoord d)} (hs : IsCompact s) :
    ContinuousOn (fun x => inverseZakFourierCoefficient G n x) s := by
  simpa [inverseZakFourierCoefficient] using
    inverseStandardZakTimeCoefficient_continuousOn_of_isCompact G (-n) hs

/-- Reconstruction-facing coefficients are continuous. -/
theorem inverseZakFourierCoefficient_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    Continuous fun x => inverseZakFourierCoefficient G n x := by
  simpa [inverseZakFourierCoefficient] using
    inverseStandardZakTimeCoefficient_continuous G (-n)

/-- Integer translates of the inverse-Zak candidate are controlled by twisted fiber integrals. -/
theorem inverseStandardZakCandidate_shift_time {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) :
    inverseStandardZakCandidate G (x + intVec n) =
      inverseStandardZakTimeCoefficient G n x := by
  unfold inverseStandardZakCandidate inverseStandardZakTimeCoefficient
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with ω
  simpa [phaseShift, intVec_zero] using G.quasiperiodic n 0 (x, ω)

/-- Twisted fiber coefficients are integer translates of the inverse-Zak candidate. -/
theorem inverseStandardZakTimeCoefficient_eq_shifted_candidate {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) :
    inverseStandardZakTimeCoefficient G n x =
      inverseStandardZakCandidate G (x + intVec n) :=
  (inverseStandardZakCandidate_shift_time G n x).symm

/-- The candidate iterated derivative integral after an integer time shift is a twisted integral
of the unshifted time-derivative integrand. -/
theorem inverseStandardZakCandidateIteratedFDeriv_shift_time {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ) (n : Fin d → ℤ)
    (x : RealCoord d) :
    inverseStandardZakCandidateIteratedFDeriv G order (x + intVec n) =
      ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        twistPhase n ω • smoothStandardZakSectionTimeIteratedFDeriv G order x ω := by
  unfold inverseStandardZakCandidateIteratedFDeriv
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with ω
  exact smoothStandardZakSectionTimeIteratedFDeriv_time_quasiperiodic G order n x ω

/-- The named twisted integral for the `order`th time derivative of a twisted fiber
coefficient. -/
def inverseStandardZakTimeCoefficientIteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (order : ℕ) :
    RealCoord d → ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ :=
  fun x =>
    ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
      twistPhase n ω • smoothStandardZakSectionTimeIteratedFDeriv G order x ω

/-- Actual iterated time derivatives of a twisted fiber coefficient are the named twisted
integrals of the time-derivative integrands. -/
theorem iteratedFDeriv_inverseStandardZakTimeCoefficient_eq_twisted_integral {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (order : ℕ) (x : RealCoord d) :
    iteratedFDeriv ℝ order
        (fun y : RealCoord d => inverseStandardZakTimeCoefficient G n y) x =
      inverseStandardZakTimeCoefficientIteratedFDeriv G n order x := by
  have hfun : (fun y : RealCoord d => inverseStandardZakTimeCoefficient G n y) =
      fun y : RealCoord d => inverseStandardZakCandidate G (y + intVec n) := by
    funext y
    exact inverseStandardZakTimeCoefficient_eq_shifted_candidate G n y
  rw [hfun]
  rw [iteratedFDeriv_comp_add_right]
  rw [iteratedFDeriv_inverseStandardZakCandidate_eq]
  exact inverseStandardZakCandidateIteratedFDeriv_shift_time G order n x

/-- Twisted fiber coefficients are differentiable. -/
theorem inverseStandardZakTimeCoefficient_differentiable {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    Differentiable ℝ fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x + intVec n) := by
    funext x
    exact inverseStandardZakTimeCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_differentiable G).comp
    ((differentiable_id : Differentiable ℝ (fun x : RealCoord d => x)).add
      (differentiable_const (c := intVec n)))

/-- Twisted fiber coefficients are `C¹`. -/
theorem inverseStandardZakTimeCoefficient_contDiff_one {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    ContDiff ℝ 1 fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x + intVec n) := by
    funext x
    exact inverseStandardZakTimeCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_contDiff_one G).comp
    ((contDiff_id : ContDiff ℝ 1 (fun x : RealCoord d => x)).add contDiff_const)

/-- Twisted fiber coefficients are `C²`. -/
theorem inverseStandardZakTimeCoefficient_contDiff_two {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    ContDiff ℝ 2 fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x + intVec n) := by
    funext x
    exact inverseStandardZakTimeCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_contDiff_two G).comp
    ((contDiff_id : ContDiff ℝ 2 (fun x : RealCoord d => x)).add contDiff_const)

/-- Twisted fiber coefficients are smooth. -/
theorem inverseStandardZakTimeCoefficient_contDiff {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseStandardZakTimeCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x + intVec n) := by
    funext x
    exact inverseStandardZakTimeCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_contDiff G).comp
    ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : RealCoord d => x)).add contDiff_const)

/-- The zero twisted coefficient is the inverse-Zak candidate itself. -/
theorem inverseStandardZakTimeCoefficient_zero {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    inverseStandardZakTimeCoefficient G 0 x = inverseStandardZakCandidate G x := by
  unfold inverseStandardZakTimeCoefficient inverseStandardZakCandidate
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with ω
  have hdot : Common.dotProduct (Common.intVec (0 : Fin d → ℤ)) ω = 0 := by
    unfold Common.dotProduct Common.intVec
    simp
  have htwist : twistPhase (0 : Fin d → ℤ) ω = 1 := by
    unfold twistPhase
    rw [hdot]
    simp
  rw [htwist]
  simp

/-- The inverse-Zak candidate is a left inverse on the image of the forward Schwartz Zak map. -/
theorem inverseStandardZakCandidate_schwartzZakSection {d : ℕ} (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    inverseStandardZakCandidate (schwartzZakSection f) = (f : RealCoord d → ℂ) := by
  funext x
  have h :=
    integral_zakRaw_section_eq_inv_sqrt_mul
      (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f x
  simpa [inverseStandardZakCandidate, schwartzZakSection] using h

/-- On an actual Schwartz Zak section, the twisted fiber coefficient has the expected sign. -/
theorem inverseStandardZakTimeCoefficient_schwartzZakSection {d : ℕ} (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) (x : RealCoord d) :
    inverseStandardZakTimeCoefficient (schwartzZakSection f) n x = f (x + intVec n) := by
  have h :=
    congrFun (inverseStandardZakCandidate_schwartzZakSection (d := d) hd f) (x + intVec n)
  rw [inverseStandardZakCandidate_shift_time] at h
  exact h

/-- Equivalently, the negative twisted coefficient recovers the `x - n` sample. -/
theorem inverseStandardZakTimeCoefficient_neg_schwartzZakSection {d : ℕ} (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) (x : RealCoord d) :
    inverseStandardZakTimeCoefficient (schwartzZakSection f) (-n) x = f (x - intVec n) := by
  have h := inverseStandardZakTimeCoefficient_schwartzZakSection (d := d) hd f (-n) x
  have hneg : intVec (-n) = -intVec n := by
    funext i
    simp [intVec]
  simpa [hneg, sub_eq_add_neg] using h

/-- On an actual Schwartz Zak section, the reconstruction-facing coefficient is `f (x - n)`. -/
theorem inverseZakFourierCoefficient_schwartzZakSection {d : ℕ} (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) (x : RealCoord d) :
    inverseZakFourierCoefficient (schwartzZakSection f) n x = f (x - intVec n) :=
  inverseStandardZakTimeCoefficient_neg_schwartzZakSection hd f n x

/-- The zero reconstruction coefficient is the inverse-Zak candidate. -/
theorem inverseZakFourierCoefficient_zero {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    inverseZakFourierCoefficient G 0 x = inverseStandardZakCandidate G x := by
  simpa [inverseZakFourierCoefficient] using inverseStandardZakTimeCoefficient_zero G x

/-- Reconstruction-facing coefficients are negative integer translates of the inverse-Zak
candidate. -/
theorem inverseZakFourierCoefficient_eq_shifted_candidate {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (x : RealCoord d) :
    inverseZakFourierCoefficient G n x =
      inverseStandardZakCandidate G (x - intVec n) := by
  have h := inverseStandardZakTimeCoefficient_eq_shifted_candidate G (-n) x
  have hneg : intVec (-n) = -intVec n := by
    funext i
    simp [intVec]
  simpa [inverseZakFourierCoefficient, hneg, sub_eq_add_neg] using h

/-- The actual iterated derivative of a reconstruction-facing coefficient is the named
inverse-candidate iterated derivative at the shifted point. -/
theorem iteratedFDeriv_inverseZakFourierCoefficient_eq {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (k : ℕ) (x : RealCoord d) :
    iteratedFDeriv ℝ k (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x =
      inverseStandardZakCandidateIteratedFDeriv G k (x - intVec n) := by
  have hfun : (fun y : RealCoord d => inverseZakFourierCoefficient G n y) =
      fun y : RealCoord d => inverseStandardZakCandidate G (y - intVec n) := by
    funext y
    exact inverseZakFourierCoefficient_eq_shifted_candidate G n y
  rw [hfun, iteratedFDeriv_comp_sub]
  exact iteratedFDeriv_inverseStandardZakCandidate_eq G k (x - intVec n)

/-- Reconstruction-facing coefficient derivatives as the direct twisted frequency integral. -/
theorem iteratedFDeriv_inverseZakFourierCoefficient_eq_twisted_integral {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (k : ℕ) (x : RealCoord d) :
    iteratedFDeriv ℝ k (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x =
      ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        twistPhase (-n) ω • smoothStandardZakSectionTimeIteratedFDeriv G k x ω := by
  simpa [inverseZakFourierCoefficient, inverseStandardZakTimeCoefficientIteratedFDeriv] using
    iteratedFDeriv_inverseStandardZakTimeCoefficient_eq_twisted_integral G (-n) k x

/-- Reconstruction-facing coefficients are differentiable. -/
theorem inverseZakFourierCoefficient_differentiable {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    Differentiable ℝ fun x : RealCoord d => inverseZakFourierCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseZakFourierCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x - intVec n) := by
    funext x
    exact inverseZakFourierCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_differentiable G).comp
    ((differentiable_id : Differentiable ℝ (fun x : RealCoord d => x)).sub
      (differentiable_const (c := intVec n)))

/-- Reconstruction-facing coefficients are `C¹`. -/
theorem inverseZakFourierCoefficient_contDiff_one {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    ContDiff ℝ 1 fun x : RealCoord d => inverseZakFourierCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseZakFourierCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x - intVec n) := by
    funext x
    exact inverseZakFourierCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_contDiff_one G).comp
    ((contDiff_id : ContDiff ℝ 1 (fun x : RealCoord d => x)).sub contDiff_const)

/-- Reconstruction-facing coefficients are `C²`. -/
theorem inverseZakFourierCoefficient_contDiff_two {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    ContDiff ℝ 2 fun x : RealCoord d => inverseZakFourierCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseZakFourierCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x - intVec n) := by
    funext x
    exact inverseZakFourierCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_contDiff_two G).comp
    ((contDiff_id : ContDiff ℝ 2 (fun x : RealCoord d => x)).sub contDiff_const)

/-- Reconstruction-facing coefficients are smooth. -/
theorem inverseZakFourierCoefficient_contDiff {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : RealCoord d => inverseZakFourierCoefficient G n x := by
  have hfun : (fun x : RealCoord d => inverseZakFourierCoefficient G n x) =
      fun x : RealCoord d => inverseStandardZakCandidate G (x - intVec n) := by
    funext x
    exact inverseZakFourierCoefficient_eq_shifted_candidate G n x
  rw [hfun]
  exact (inverseStandardZakCandidate_contDiff G).comp
    ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : RealCoord d => x)).sub contDiff_const)

/-- The closed standard time-coordinate unit cube containing `Q (q = 1)`. -/
def standardClosedTimeCube (d : ℕ) : Set (RealCoord d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1

/-- The closed standard time-coordinate unit cube is compact. -/
theorem isCompact_standardClosedTimeCube {d : ℕ} :
    IsCompact (standardClosedTimeCube d) := by
  simpa [standardClosedTimeCube] using
    (isCompact_univ_pi fun _ : Fin d => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))

/-- The standard half-open time fundamental cell is contained in the closed unit cube. -/
theorem Q_one_subset_standardClosedTimeCube {d : ℕ} :
    Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) ⊆
      standardClosedTimeCube d := by
  intro x hx i _hi
  change x i ∈ Set.Icc (0 : ℝ) 1
  by_cases hlast : (i : ℕ) + 1 = d
  · have hi : x i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Q, hlast] using hx i
    exact Set.Ico_subset_Icc_self hi
  · have hi : x i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Q, hlast] using hx i
    exact Set.Ico_subset_Icc_self hi

/-- The split vector with distinguished coordinate `0` and tail in the dual half-open unit cube
lies in the closed standard cube. -/
theorem piFinSuccAbove_symm_zero_mem_standardClosedTimeCube_of_mem_Qdual {n : ℕ}
    (i : Fin (n + 1)) {η : RealCoord n}
    (hη : η ∈ Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, η) ∈
      standardClosedTimeCube (n + 1) := by
  intro j _hj
  by_cases hji : j = i
  · subst j
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  · rcases Fin.exists_succAbove_eq hji with ⟨k, hk⟩
    subst j
    have hkη : η k ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Qdual] using hη k
    simpa [standardClosedTimeCube, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using
      Set.Ico_subset_Icc_self hkη

/-- For `q = 1`, the dual frequency cell is the half-open unit cube. -/
theorem Qdual_one_eq_unitCubeIco {d : ℕ} :
    Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) =
      Set.univ.pi fun _ : Fin d => Set.Ico (0 : ℝ) 1 := by
  ext ω
  simp [Qdual]

/-- Restricted volume on the standard half-open dual unit cube is the finite product of
restricted one-dimensional interval measures. -/
theorem volume_restrict_Qdual_one_eq_pi_restrict_Ico {d : ℕ} :
    (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)).restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)) =
      MeasureTheory.Measure.pi fun _ : Fin d =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
  rw [Qdual_one_eq_unitCubeIco]
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Measure.restrict_pi_pi
    (μ := fun _ : Fin d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fun _ : Fin d => Set.Ico (0 : ℝ) 1)

/-- Splitting the restricted dual unit cube along one coordinate preserves the product measure. -/
theorem measurePreserving_piFinSuccAbove_Qdual_one {n : ℕ} (i : Fin (n + 1)) :
    MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
      ((MeasureTheory.volume : MeasureTheory.Measure (RealCoord (n + 1))).restrict
        (Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num)))
      (((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        (MeasureTheory.Measure.pi fun _ : Fin n =>
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) := by
  rw [volume_restrict_Qdual_one_eq_pi_restrict_Ico]
  simpa using
    MeasureTheory.measurePreserving_piFinSuccAbove
      (μ := fun _ : Fin (n + 1) =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
      i

/-- Integrating over the restricted dual unit cube can be rewritten as integration over a chosen
coordinate and the remaining coordinates. -/
theorem integral_Qdual_one_eq_integral_piFinSuccAbove {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RealCoord (n + 1) → E) (i : Fin (n + 1)) :
    (∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num), f ω) =
      ∫ z : ℝ × RealCoord n,
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z) ∂
          (((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
            (MeasureTheory.Measure.pi fun _ : Fin n =>
              (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) := by
  exact ((measurePreserving_piFinSuccAbove_Qdual_one i).symm.integral_comp' f).symm

/-- Integrability over `Qdual` transports to the split coordinate/remaining-coordinate product. -/
theorem integrable_piFinSuccAbove_symm_of_integrable_Qdual_one {n : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    (f : RealCoord (n + 1) → E) (i : Fin (n + 1))
    (hf : MeasureTheory.Integrable f
      ((MeasureTheory.volume : MeasureTheory.Measure (RealCoord (n + 1))).restrict
        (Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    MeasureTheory.Integrable
      (fun z : ℝ × RealCoord n =>
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z))
      (((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        (MeasureTheory.Measure.pi fun _ : Fin n =>
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) := by
  exact ((measurePreserving_piFinSuccAbove_Qdual_one i).symm.integrable_comp_emb
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurableEmbedding)
    |>.mpr hf)

/-- Fubini form of `integral_Qdual_one_eq_integral_piFinSuccAbove`: after splitting one
coordinate, the integral is an iterated integral over that coordinate and the remaining
coordinates. -/
theorem integral_Qdual_one_eq_iterated_integral_piFinSuccAbove {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RealCoord (n + 1) → E) (i : Fin (n + 1))
    (hf : MeasureTheory.Integrable
      (fun z : ℝ × RealCoord n =>
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z))
      (((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        (MeasureTheory.Measure.pi fun _ : Fin n =>
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)))) :
    (∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num), f ω) =
      ∫ t : ℝ,
        ∫ η : RealCoord n,
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η)) ∂
            (MeasureTheory.Measure.pi fun _ : Fin n =>
              (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) ∂
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  rw [integral_Qdual_one_eq_integral_piFinSuccAbove (f := f) (i := i)]
  exact MeasureTheory.integral_prod
    (fun z : ℝ × RealCoord n =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z))
    hf

/-- Fubini form over `Qdual`, using only integrability over the original dual unit cube. -/
theorem integral_Qdual_one_eq_iterated_integral_piFinSuccAbove_of_integrable {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RealCoord (n + 1) → E) (i : Fin (n + 1))
    (hf : MeasureTheory.Integrable f
      ((MeasureTheory.volume : MeasureTheory.Measure (RealCoord (n + 1))).restrict
        (Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    (∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num), f ω) =
      ∫ t : ℝ,
        ∫ η : RealCoord n,
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η)) ∂
            (MeasureTheory.Measure.pi fun _ : Fin n =>
              (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) ∂
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  exact integral_Qdual_one_eq_iterated_integral_piFinSuccAbove f i
    (integrable_piFinSuccAbove_symm_of_integrable_Qdual_one f i hf)

/-- Set-integral version of the split-coordinate Fubini formula for the standard dual unit
cube. -/
theorem integral_Qdual_one_eq_iterated_setIntegral_piFinSuccAbove_of_integrable {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RealCoord (n + 1) → E) (i : Fin (n + 1))
    (hf : MeasureTheory.Integrable f
      ((MeasureTheory.volume : MeasureTheory.Measure (RealCoord (n + 1))).restrict
        (Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    (∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num), f ω) =
      ∫ t in Set.Ico (0 : ℝ) 1,
        ∫ η in Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num),
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η)) := by
  rw [integral_Qdual_one_eq_iterated_integral_piFinSuccAbove_of_integrable f i hf]
  rw [← volume_restrict_Qdual_one_eq_pi_restrict_Ico]

/-- Set-integral Fubini formula over the standard dual unit cube, with the remaining
coordinates outside and the selected coordinate inside. -/
theorem integral_Qdual_one_eq_iterated_setIntegral_piFinSuccAbove_symm_of_integrable {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RealCoord (n + 1) → E) (i : Fin (n + 1))
    (hf : MeasureTheory.Integrable f
      ((MeasureTheory.volume : MeasureTheory.Measure (RealCoord (n + 1))).restrict
        (Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num)))) :
    (∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num), f ω) =
      ∫ η in Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        ∫ t in Set.Ico (0 : ℝ) 1,
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η)) := by
  rw [integral_Qdual_one_eq_integral_piFinSuccAbove (f := f) (i := i)]
  have hsplit := integrable_piFinSuccAbove_symm_of_integrable_Qdual_one f i hf
  rw [MeasureTheory.integral_prod_symm _ hsplit]
  rw [← volume_restrict_Qdual_one_eq_pi_restrict_Ico]

/-- In split coordinates, changing the distinguished coordinate is exactly `Function.update`. -/
theorem update_piFinSuccAbove_symm_zero_eq {n : ℕ}
    (i : Fin (n + 1)) (t : ℝ) (η : RealCoord n) :
    Function.update
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, η))
        i t =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  apply e.injective
  ext j
  · simp [e]
  · simp [e, Fin.insertNthEquiv, Fin.removeNth_insertNth]

/-- A split-coordinate slice of a repeated frequency derivative is the same as the corresponding
`Function.update` slice. -/
theorem frequencyDirectionalTimeIteratedFDeriv_piFinSuccAbove_symm_eq_update {n : ℕ}
    (G : SmoothStandardZakSection (n + 1)) (timeOrder freqOrder : ℕ)
    (x : RealCoord (n + 1)) (i : Fin (n + 1)) (t : ℝ) (η : RealCoord n) :
    frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η)) =
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
        (Function.update
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, η))
          i t) := by
  rw [update_piFinSuccAbove_symm_zero_eq]

/-- On the unit interval, `fourierCoeffOn` can be read as a set integral over the half-open
fundamental interval used by the standard dual cell. -/
theorem fourierCoeffOn_unit_eq_setIntegral_Ico {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℝ → E) (n : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n =
      ∫ t in Set.Ico (0 : ℝ) 1,
        fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ)) • f t := by
  rw [fourierCoeffOn_eq_integral f n (show (0 : ℝ) < 1 by norm_num)]
  norm_num
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  simpa [fourier_coe_apply] using (MeasureTheory.integral_Ico_eq_integral_Ioc
    (μ := MeasureTheory.volume)
    (f := fun t : ℝ => fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ)) • f t)
    (x := (0 : ℝ)) (y := 1)).symm

/-- In split coordinates, the full twist phase factors into the selected one-dimensional
Fourier character and the tail twist phase. -/
theorem twistPhase_piFinSuccAbove_symm_eq {n : ℕ}
    (m : Fin (n + 1) → ℤ) (i : Fin (n + 1)) (t : ℝ) (η : RealCoord n) :
    twistPhase (-m)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, η)) =
      fourier (-(m i)) ((t : ℝ) : AddCircle (1 : ℝ)) *
        twistPhase (fun j : Fin n => (-m) (i.succAbove j)) η := by
  unfold twistPhase Common.dotProduct Common.intVec
  rw [Fin.sum_univ_succAbove (x := i)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Pi.neg_apply,
    fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  norm_num
  ring

/-- A twisted repeated frequency-directional derivative is integrable on the standard dual
frequency cell. -/
theorem frequencyDirectionalTimeIteratedFDeriv_twist_integrableOn_Qdual {d : ℕ}
    (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (x : RealCoord d) (i : Fin d) (m : Fin d → ℤ) :
    MeasureTheory.Integrable
      (fun ω : RealCoord d =>
        twistPhase (-m) ω • frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω)
      ((MeasureTheory.volume : MeasureTheory.Measure (RealCoord d)).restrict
        (Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))) := by
  have hfreq : Continuous fun ω : RealCoord d =>
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω :=
    (frequencyDirectionalTimeIteratedFDeriv_continuous G timeOrder freqOrder i).comp
      (continuous_const.prodMk continuous_id)
  exact integrableOn_Qdual_of_continuous_normed (show 0 < (1 : ℕ) by norm_num)
    ((twistPhase_continuous (-m)).smul hfreq)

/-- A full twisted frequency integral can be viewed as an integral of one-dimensional Fourier
coefficients in any selected nonempty coordinate. -/
theorem twisted_frequencyDirectionalTimeIteratedFDeriv_integral_eq_tail_fourierCoeffOn {n : ℕ}
    (G : SmoothStandardZakSection (n + 1)) (timeOrder freqOrder : ℕ)
    (x : RealCoord (n + 1)) (i : Fin (n + 1)) (m : Fin (n + 1) → ℤ) :
    (∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        twistPhase (-m) ω •
          frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω) =
      ∫ η in Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        twistPhase (fun j : Fin n => (-m) (i.succAbove j)) η •
          fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
            (fun t : ℝ =>
              frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
                (Function.update
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
                    (0, η))
                  i t))
            (m i) := by
  rw [integral_Qdual_one_eq_iterated_setIntegral_piFinSuccAbove_symm_of_integrable
    (f := fun ω : RealCoord (n + 1) =>
      twistPhase (-m) ω • frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω)
    (i := i)
    (hf := frequencyDirectionalTimeIteratedFDeriv_twist_integrableOn_Qdual
      G timeOrder freqOrder x i m)]
  refine MeasureTheory.setIntegral_congr_fun
    (measurableSet_Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num)) ?_
  intro η _hη
  dsimp
  rw [fourierCoeffOn_unit_eq_setIntegral_Ico]
  rw [← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico ?_
  intro t _ht
  dsimp
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
  have hphase := twistPhase_piFinSuccAbove_symm_eq m i t η
  have hphase' :
      twistPhase (-m) (i.insertNth t η) =
        fourier (-(m i)) ((t : ℝ) : AddCircle (1 : ℝ)) *
          twistPhase (fun j : Fin n => (-m) (i.succAbove j)) η := by
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using hphase
  have hfreq' :
      frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x (i.insertNth t η) =
        frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
          (Function.update (i.insertNth 0 η) i t) := by
    simp
  rw [← hfreq', hphase']
  simp [smul_smul, mul_comm, mul_left_comm]

/-- Canonical representative of a time point in the standard half-open unit cell. -/
def standardCellRepresentative {d : ℕ} (x : RealCoord d) : RealCoord d :=
  fun i => Int.fract (x i)

/-- Integer shift putting a time point into the standard half-open unit cell in the form
`standardCellRepresentative x - intVec (standardCellShift x) = x`. -/
def standardCellShift {d : ℕ} (x : RealCoord d) : Fin d → ℤ :=
  fun i => -⌊x i⌋

/-- The canonical representative lies in the standard half-open time cell. -/
theorem standardCellRepresentative_mem_Q {d : ℕ} (x : RealCoord d) :
    standardCellRepresentative x ∈
      Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) := by
  intro i
  by_cases hi : (i : ℕ) + 1 = d
  · simp [standardCellRepresentative, hi, Set.mem_Ico, Int.fract_nonneg, Int.fract_lt_one]
  · simp [standardCellRepresentative, hi, Set.mem_Ico, Int.fract_nonneg, Int.fract_lt_one]

/-- The canonical cell representative and integer shift recover the original point. -/
theorem standardCellRepresentative_sub_intVec_standardCellShift {d : ℕ}
    (x : RealCoord d) :
    standardCellRepresentative x - intVec (standardCellShift x) = x := by
  funext i
  simp [standardCellRepresentative, standardCellShift, intVec, Int.fract_add_floor]

/-- A continuous normed-valued function is bounded on the closed standard time cube. -/
theorem exists_bound_on_standardClosedTimeCube_of_continuous {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RealCoord d → E) (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ standardClosedTimeCube d, ‖f x‖ ≤ C :=
  isCompact_standardClosedTimeCube.exists_bound_of_continuousOn hf.continuousOn

/-- On the closed standard time cube, each iterated time derivative of each
reconstruction-facing coefficient is bounded. -/
theorem exists_bound_on_standardClosedTimeCube_of_inverseZakFourierCoefficient_iteratedFDeriv
    {d : ℕ} (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (k : ℕ) :
    ∃ C : ℝ,
      ∀ x ∈ standardClosedTimeCube d,
        ‖iteratedFDeriv ℝ k (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x‖ ≤
          C := by
  refine exists_bound_on_standardClosedTimeCube_of_continuous
    (fun x : RealCoord d =>
      iteratedFDeriv ℝ k (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x) ?_
  have hle : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ (⊤ : ℕ∞))
  exact (inverseZakFourierCoefficient_contDiff G n).continuous_iteratedFDeriv hle

/-- On the half-open standard time cell, each iterated time derivative of each
reconstruction-facing coefficient is bounded. -/
theorem exists_bound_on_Q_of_inverseZakFourierCoefficient_iteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (k : ℕ) :
    ∃ C : ℝ,
      ∀ x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        ‖iteratedFDeriv ℝ k (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x‖ ≤
          C := by
  rcases exists_bound_on_standardClosedTimeCube_of_inverseZakFourierCoefficient_iteratedFDeriv
      G n k with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx
  exact hC x (Q_one_subset_standardClosedTimeCube hx)

/-- On the closed standard time cube, shifted named inverse-candidate iterated derivatives are
bounded. -/
theorem exists_bound_on_standardClosedTimeCube_of_shifted_candidate_iteratedFDeriv
    {d : ℕ} (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (k : ℕ) :
    ∃ C : ℝ,
      ∀ x ∈ standardClosedTimeCube d,
        ‖inverseStandardZakCandidateIteratedFDeriv G k (x - intVec n)‖ ≤ C := by
  rcases exists_bound_on_standardClosedTimeCube_of_inverseZakFourierCoefficient_iteratedFDeriv
      G n k with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx
  rw [← iteratedFDeriv_inverseZakFourierCoefficient_eq]
  exact hC x hx

/-- On the half-open standard time cell, shifted named inverse-candidate iterated derivatives are
bounded. -/
theorem exists_bound_on_Q_of_shifted_candidate_iteratedFDeriv {d : ℕ}
    (G : SmoothStandardZakSection d) (n : Fin d → ℤ) (k : ℕ) :
    ∃ C : ℝ,
      ∀ x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        ‖inverseStandardZakCandidateIteratedFDeriv G k (x - intVec n)‖ ≤ C := by
  rcases exists_bound_on_Q_of_inverseZakFourierCoefficient_iteratedFDeriv G n k with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx
  rw [← iteratedFDeriv_inverseZakFourierCoefficient_eq]
  exact hC x hx

/-- The standard half-open time cell is norm-bounded. -/
theorem exists_bound_on_Q_norm {d : ℕ} :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num), ‖x‖ ≤ R := by
  rcases exists_bound_on_standardClosedTimeCube_of_continuous (d := d)
      (fun x : RealCoord d => x) continuous_id with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro x hx
  exact (hC x (Q_one_subset_standardClosedTimeCube hx)).trans (le_max_left C 0)

/-- Norm growth of the canonical decomposition into a cell representative and an integer shift. -/
theorem norm_standardCell_decomposition_le {d : ℕ} (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num), ‖x‖ ≤ R)
    (y : RealCoord d) :
    ‖y‖ ≤ (R + 1) * (1 + ‖intVec (standardCellShift y)‖) := by
  let x := standardCellRepresentative y
  let n := standardCellShift y
  have hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) :=
    standardCellRepresentative_mem_Q y
  have hy : x - intVec n = y := standardCellRepresentative_sub_intVec_standardCellShift y
  have hy_norm : ‖y‖ ≤ ‖x‖ + ‖intVec n‖ := by
    rw [← hy]
    exact norm_sub_le x (intVec n)
  have hxR : ‖x‖ ≤ R := hR x hx
  have hsum : ‖x‖ + ‖intVec n‖ ≤ R + ‖intVec n‖ :=
    add_le_add hxR (le_refl _)
  have hprod : R + ‖intVec n‖ ≤ (R + 1) * (1 + ‖intVec n‖) := by
    have hn0 : 0 ≤ ‖intVec n‖ := norm_nonneg _
    nlinarith [mul_nonneg hR0 hn0]
  exact hy_norm.trans (hsum.trans hprod)

/-- Weighted cell-decay hypothesis for the inverse-candidate derivatives. -/
def InverseCandidateCellDecay {d : ℕ} (G : SmoothStandardZakSection d) : Prop :=
  ∀ k order : ℕ,
    ∃ C : ℝ,
      ∀ (n : Fin d → ℤ) (x : RealCoord d),
        x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) →
          (1 + ‖intVec n‖) ^ k *
            ‖inverseStandardZakCandidateIteratedFDeriv G order (x - intVec n)‖ ≤ C

/-- Weighted decay of the inverse-candidate derivatives on the fundamental cell implies the global
Schwartz decay estimates required by `inverseZakSchwartzOfDecay`. -/
theorem inverseStandardZakCandidate_decay_of_cell_decay {d : ℕ}
    (G : SmoothStandardZakSection d) (hcell : InverseCandidateCellDecay G) :
    ∀ k order : ℕ,
      ∃ C : ℝ,
        ∀ y : RealCoord d,
          ‖y‖ ^ k * ‖inverseStandardZakCandidateIteratedFDeriv G order y‖ ≤ C := by
  intro k order
  rcases exists_bound_on_Q_norm (d := d) with ⟨R, hR0, hR⟩
  rcases hcell k order with ⟨C, hC⟩
  refine ⟨(R + 1) ^ k * C, ?_⟩
  intro y
  let x := standardCellRepresentative y
  let n := standardCellShift y
  have hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) :=
    standardCellRepresentative_mem_Q y
  have hy : x - intVec n = y := standardCellRepresentative_sub_intVec_standardCellShift y
  have hnorm : ‖y‖ ≤ (R + 1) * (1 + ‖intVec n‖) :=
    norm_standardCell_decomposition_le R hR0 hR y
  have hpow : ‖y‖ ^ k ≤ ((R + 1) * (1 + ‖intVec n‖)) ^ k :=
    pow_le_pow_left₀ (norm_nonneg y) hnorm k
  have hmul : ‖y‖ ^ k * ‖inverseStandardZakCandidateIteratedFDeriv G order y‖ ≤
      ((R + 1) * (1 + ‖intVec n‖)) ^ k *
        ‖inverseStandardZakCandidateIteratedFDeriv G order y‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  have hcell' : (1 + ‖intVec n‖) ^ k *
      ‖inverseStandardZakCandidateIteratedFDeriv G order y‖ ≤ C := by
    simpa [hy] using hC n x hx
  have hscale_nonneg : 0 ≤ (R + 1) ^ k := by positivity
  have hmul2 : ((R + 1) * (1 + ‖intVec n‖)) ^ k *
        ‖inverseStandardZakCandidateIteratedFDeriv G order y‖ ≤
      (R + 1) ^ k * C := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcell' hscale_nonneg
  exact hmul.trans hmul2

/-- Package the inverse-Zak candidate as a Schwartz function from weighted cell decay. -/
def inverseZakSchwartzOfCellDecay {d : ℕ}
    (G : SmoothStandardZakSection d) (hcell : InverseCandidateCellDecay G) :
    SchwartzMap (RealCoord d) ℂ :=
  inverseZakSchwartzOfDecay G (inverseStandardZakCandidate_decay_of_cell_decay G hcell)

theorem inverseZakSchwartzOfCellDecay_apply {d : ℕ}
    (G : SmoothStandardZakSection d) (hcell : InverseCandidateCellDecay G)
    (x : RealCoord d) :
    inverseZakSchwartzOfCellDecay G hcell x = inverseStandardZakCandidate G x :=
  rfl

/-- Cell decay plus exact reconstruction imply the standard inverse-Zak theorem. -/
theorem StandardInverseZakTheorem.of_cell_decay_and_reconstruction {d : ℕ}
    (hcell : ∀ G : SmoothStandardZakSection d, InverseCandidateCellDecay G)
    (hreconstruct : ∀ G : SmoothStandardZakSection d,
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
          (inverseZakSchwartzOfCellDecay G (hcell G)) =
        G.F) :
    StandardInverseZakTheorem d := by
  intro G
  exact ⟨inverseZakSchwartzOfCellDecay G (hcell G), hreconstruct G⟩

private theorem intVec_norm_ge_one_of_ne_zero {d : ℕ}
    (n : Fin d → ℤ) (hn : n ≠ 0) :
    1 ≤ ‖intVec n‖ := by
  rcases not_forall.mp (by
      intro hzero
      apply hn
      funext i
      exact hzero i) with ⟨i, hi⟩
  have hcoord : 1 ≤ ‖intVec n i‖ := by
    have hni : n i ≠ 0 := hi
    rw [intVec, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hni
  exact hcoord.trans (norm_le_pi_norm (intVec n) i)

private theorem exists_coord_norm_eq_pi_norm {d : ℕ} (hd : 0 < d)
    (x : RealCoord d) :
    ∃ i : Fin d, ‖x‖ = ‖x i‖ := by
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin d))
      (fun i : Fin d => ‖x i‖) huniv with ⟨i, _hi, hmax⟩
  refine ⟨i, le_antisymm ?_ (norm_le_pi_norm x i)⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [pi_norm_le_iff_of_nonempty]
  intro j
  exact hmax j (Finset.mem_univ j)

private theorem exists_coord_intVec_norm_eq {d : ℕ} (hd : 0 < d)
    (n : Fin d → ℤ) :
    ∃ i : Fin d, ‖intVec n‖ = ‖intVec n i‖ :=
  exists_coord_norm_eq_pi_norm hd (intVec n)

private theorem norm_frequency_ibp_factor_le_inv_abs_int {m : ℤ} (hm : m ≠ 0) :
    ‖1 / (-2 * Real.pi * Complex.I * (m : ℂ))‖ ≤ (‖(m : ℝ)‖)⁻¹ := by
  have hm_real : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hm_norm_pos : 0 < ‖(m : ℝ)‖ := norm_pos_iff.mpr hm_real
  have hden_norm :
      ‖-2 * Real.pi * Complex.I * (m : ℂ)‖ = (2 * Real.pi) * ‖(m : ℝ)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num [abs_of_pos Real.pi_pos]
  rw [norm_div, norm_one, hden_norm]
  have htwo_pi : 1 ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hden_ge : ‖(m : ℝ)‖ ≤ (2 * Real.pi) * ‖(m : ℝ)‖ := by
    nlinarith [hm_norm_pos, htwo_pi]
  change 1 / ((2 * Real.pi) * ‖(m : ℝ)‖) ≤ (‖(m : ℝ)‖)⁻¹
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hm_norm_pos hden_ge

private theorem one_add_norm_intVec_mul_ibp_factor_pow_le {d : ℕ}
    (n : Fin d → ℤ) (i : Fin d)
    (hmax : ‖intVec n‖ = ‖intVec n i‖)
    (hni : n i ≠ 0) (k : ℕ) :
    (1 + ‖intVec n‖) ^ k *
        ‖1 / (-2 * Real.pi * Complex.I * (n i : ℂ))‖ ^ k ≤
      2 ^ k := by
  let r : ℝ := ‖intVec n‖
  have hn_nonzero : n ≠ 0 := by
    intro hn
    exact hni (congrFun hn i)
  have hr_one : 1 ≤ r := by
    exact intVec_norm_ge_one_of_ne_zero n hn_nonzero
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_one
  have hcoord_norm : ‖(n i : ℝ)‖ = r := by
    rw [show r = ‖intVec n‖ by rfl, hmax]
    simp [intVec]
  have hfactor :
      ‖1 / (-2 * Real.pi * Complex.I * (n i : ℂ))‖ ^ k ≤ (r⁻¹) ^ k := by
    have h :=
      norm_frequency_ibp_factor_le_inv_abs_int (m := n i) hni
    rw [hcoord_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h k
  have hweight : (1 + r) ^ k ≤ (2 * r) ^ k := by
    have hle : 1 + r ≤ 2 * r := by nlinarith [hr_one]
    exact pow_le_pow_left₀ (by positivity) hle k
  have hcombined :
      (1 + r) ^ k * ‖1 / (-2 * Real.pi * Complex.I * (n i : ℂ))‖ ^ k ≤
        (2 * r) ^ k * (r⁻¹) ^ k :=
    mul_le_mul hweight hfactor (pow_nonneg (by positivity) k) (pow_nonneg (by positivity) k)
  have hcancel : (2 * r) ^ k * (r⁻¹) ^ k = 2 ^ k := by
    rw [mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hr_pos), one_pow, mul_one]
  rw [hcancel] at hcombined
  simpa [r] using hcombined

private theorem summable_intVecWeightAux {d : ℕ} :
    Summable (fun n : Fin d → ℤ => if n = 0 then (1 : ℝ) else
      ‖intVec n‖ ^ (-(d + 1 : ℕ) : ℤ)) := by
  let g : (Fin d → ℤ) → ℝ := fun n => ‖intVec n‖ ^ (-(d + 1 : ℕ) : ℤ)
  have hg : Summable g := by
    simpa [g] using
      (summable_norm_zpow_lambdaOfInt (d := d) (q := 1)
        (show 0 < (1 : ℕ) by norm_num))
  have hdelta : Summable (Pi.single (0 : Fin d → ℤ) (1 : ℝ)) :=
    (hasSum_single (0 : Fin d → ℤ) (by
      intro n hn
      simp [Pi.single, hn])).summable
  have hrest : Summable (fun n : Fin d → ℤ => if n = 0 then 0 else g n) := by
    have hEq : (fun n : Fin d → ℤ => if n = 0 then 0 else g n) = g - Pi.single 0 (g 0) := by
      funext n
      by_cases hn : n = 0
      · simp [hn, g]
      · simp [Pi.single, hn, g]
    rw [hEq]
    exact hg.sub ((hasSum_single (0 : Fin d → ℤ) (by
      intro n hn
      simp [Pi.single, hn])).summable)
  have hEq : (fun n : Fin d → ℤ => if n = 0 then (1 : ℝ) else g n) =
      Pi.single 0 1 + fun n : Fin d → ℤ => if n = 0 then 0 else g n := by
    funext n
    by_cases hn : n = 0
    · simp [Pi.single, hn, g]
    · simp [Pi.single, hn, g]
  rw [hEq]
  exact hdelta.add hrest

private theorem one_add_norm_intVecWeight_le_aux {d : ℕ} (n : Fin d → ℤ) :
    (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ) ≤
      if n = 0 then (1 : ℝ) else ‖intVec n‖ ^ (-(d + 1 : ℕ) : ℤ) := by
  by_cases hn : n = 0
  · simp [hn, intVec_zero]
  · rw [if_neg hn, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hnorm1 : 1 ≤ ‖intVec n‖ := intVec_norm_ge_one_of_ne_zero n hn
    have hbase : ‖intVec n‖ ≤ 1 + ‖intVec n‖ := by
      nlinarith [norm_nonneg (intVec n)]
    have hpow : ‖intVec n‖ ^ (d + 1) ≤ (1 + ‖intVec n‖) ^ (d + 1) := by
      exact pow_le_pow_left₀ (norm_nonneg (intVec n)) hbase _
    have hpos : 0 < ‖intVec n‖ ^ (d + 1) := by
      exact pow_pos (lt_of_lt_of_le zero_lt_one hnorm1) _
    simpa [one_div] using one_div_le_one_div_of_le hpos hpow

theorem summable_one_add_norm_intVec_zpow {d : ℕ} :
    Summable (fun n : Fin d → ℤ => (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ)) := by
  let w : (Fin d → ℤ) → ℝ := fun n =>
    if n = 0 then (1 : ℝ) else ‖intVec n‖ ^ (-(d + 1 : ℕ) : ℤ)
  have hw : Summable w := summable_intVecWeightAux
  refine Summable.of_norm_bounded hw ?_
  intro n
  have hnonneg : 0 ≤ (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact one_add_norm_intVecWeight_le_aux n

/-- Rapid-decay hypothesis for the reconstruction-facing Fourier coefficients on the standard
time cell. -/
def InverseZakFourierCoefficientRapidDecay {d : ℕ}
    (G : SmoothStandardZakSection d) : Prop :=
  ∀ k order : ℕ,
    ∃ C : ℝ,
      ∀ (n : Fin d → ℤ) (x : RealCoord d),
        x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) →
          (1 + ‖intVec n‖) ^ k *
              ‖iteratedFDeriv ℝ order
                (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x‖ ≤
            C

theorem inverseZakFourierCoefficientRapidDecay_zero_dim
    (G : SmoothStandardZakSection 0) :
    InverseZakFourierCoefficientRapidDecay G := by
  intro k order
  rcases exists_bound_on_Q_of_inverseZakFourierCoefficient_iteratedFDeriv G
      (0 : Fin 0 → ℤ) order with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n x hx
  have hn : n = 0 := by
    funext i
    exact Fin.elim0 i
  have hweight : (1 + ‖intVec n‖) ^ k = 1 := by
    have hint : intVec n = 0 := by
      funext i
      exact Fin.elim0 i
    rw [hint]
    have hnorm : ‖(0 : RealCoord 0)‖ = 0 := by
      rw [Pi.norm_def]
      simp
    rw [hnorm]
    simp
  rw [hweight, one_mul]
  simpa [hn] using hC x hx

theorem summable_iteratedFDeriv_inverseZakFourierCoefficient_of_rapid_decay {d : ℕ}
    (G : SmoothStandardZakSection d) (hdecay : InverseZakFourierCoefficientRapidDecay G)
    (order : ℕ) {x : RealCoord d}
    (hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)) :
    Summable (fun n : Fin d → ℤ =>
      iteratedFDeriv ℝ order (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x) := by
  rcases hdecay (d + 1) order with ⟨C, hC⟩
  let w : (Fin d → ℤ) → ℝ := fun n =>
    (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ)
  have hw : Summable w := summable_one_add_norm_intVec_zpow
  refine Summable.of_norm_bounded (hw.mul_left (max C 0)) ?_
  intro n
  have hraw := hC n x hx
  have hbasepos : 0 < (1 + ‖intVec n‖) ^ (d + 1) := by positivity
  have hbound :
      ‖iteratedFDeriv ℝ order
          (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x‖ ≤
        C * (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
    rw [zpow_neg, zpow_natCast]
    exact (le_div_iff₀ hbasepos).2 (by simpa [mul_comm] using hraw)
  have hbound' :
      ‖iteratedFDeriv ℝ order
          (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x‖ ≤
        max C 0 * (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
    exact hbound.trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  simpa [w] using hbound'

theorem summable_inverseZakFourierCoefficient_of_rapid_decay {d : ℕ}
    (G : SmoothStandardZakSection d) (hdecay : InverseZakFourierCoefficientRapidDecay G)
    {x : RealCoord d}
    (hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)) :
    Summable (fun n : Fin d → ℤ => inverseZakFourierCoefficient G n x) := by
  rcases hdecay (d + 1) 0 with ⟨C, hC⟩
  let w : (Fin d → ℤ) → ℝ := fun n =>
    (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ)
  have hw : Summable w := summable_one_add_norm_intVec_zpow
  refine Summable.of_norm_bounded (hw.mul_left (max C 0)) ?_
  intro n
  have hraw := hC n x hx
  have hbasepos : 0 < (1 + ‖intVec n‖) ^ (d + 1) := by positivity
  have hbound :
      ‖inverseZakFourierCoefficient G n x‖ ≤
        C * (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
    rw [zpow_neg, zpow_natCast]
    exact (le_div_iff₀ hbasepos).2 (by simpa [norm_iteratedFDeriv_zero, mul_comm] using hraw)
  have hbound' :
      ‖inverseZakFourierCoefficient G n x‖ ≤
        max C 0 * (1 + ‖intVec n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
    exact hbound.trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  simpa [w] using hbound'

theorem summable_twist_inverseZakFourierCoefficient_of_rapid_decay {d : ℕ}
    (G : SmoothStandardZakSection d) (hdecay : InverseZakFourierCoefficientRapidDecay G)
    {x : RealCoord d}
    (hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
    (ω : RealCoord d) :
    Summable (fun n : Fin d → ℤ =>
      twistPhase n ω * inverseZakFourierCoefficient G n x) := by
  have hcoeff := (summable_inverseZakFourierCoefficient_of_rapid_decay G hdecay hx).norm
  refine Summable.of_norm_bounded hcoeff ?_
  intro n
  rw [norm_mul, norm_twistPhase, one_mul]

theorem hasSum_fourierCoeffOn_series_of_summable {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ}
    (hend : f a = f b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fourierCoeffOn hab f))
    {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    HasSum
      (fun n : ℤ => fourierCoeffOn hab f n * fourier n (x : AddCircle (b - a)))
      (f x) := by
  haveI : Fact (0 < b - a) := ⟨by linarith⟩
  have hb_eq : a + (b - a) = b := by ring
  let F : C(AddCircle (b - a), ℂ) :=
    ⟨AddCircle.liftIoc (b - a) a f,
      AddCircle.liftIoc_continuous
        (by simpa [hb_eq] using hend)
        (by simpa [hb_eq] using hcont)⟩
  have hcoeff_eq : fourierCoeff F = fourierCoeffOn hab f := by
    funext n
    change fourierCoeff (AddCircle.liftIoc (b - a) a f) n = fourierCoeffOn hab f n
    simpa [hb_eq] using fourierCoeff_liftIoc_eq (T := b - a) (a := a) f n
  have hcoeff : Summable (fourierCoeff F) := by
    rw [hcoeff_eq]
    exact hsum
  have hpoint := has_pointwise_sum_fourier_series_of_summable hcoeff (x : AddCircle (b - a))
  have hFx : F (x : AddCircle (b - a)) = f x := by
    change AddCircle.liftIoc (b - a) a f (x : AddCircle (b - a)) = f x
    exact AddCircle.liftIoc_coe_apply (by simpa [hb_eq] using hx)
  have hpoint' :
      HasSum
        (fun n : ℤ => fourierCoeffOn hab f n * fourier n (x : AddCircle (b - a)))
        (F (x : AddCircle (b - a))) := by
    refine hpoint.congr_fun ?_
    intro n
    simp [hcoeff_eq, smul_eq_mul]
  simpa [hFx] using hpoint'

/-- Integration by parts on the unit interval for periodic scalar Fourier coefficients. -/
theorem fourierCoeffOn_unit_eq_derivative_coeff_of_periodic {f f' : ℝ → ℂ} {n : ℤ}
    (hn : n ≠ 0)
    (hend : f 1 = f 0)
    (hf : ∀ x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 1) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n =
      -(1 / (-2 * Real.pi * Complex.I * (n : ℂ))) *
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f' n := by
  have h := fourierCoeffOn_of_hasDerivAt
    (hab := show (0 : ℝ) < 1 by norm_num) (f := f) (f' := f') (n := n) hn hf hf'
  rw [h]
  have hfb : f 1 - f 0 = 0 := by rw [hend, sub_self]
  simp [hfb]

/-- Norm form of unit-interval integration by parts for periodic scalar Fourier coefficients. -/
theorem norm_fourierCoeffOn_unit_eq_derivative_coeff_of_periodic {f f' : ℝ → ℂ}
    {n : ℤ}
    (hn : n ≠ 0)
    (hend : f 1 = f 0)
    (hf : ∀ x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 1) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f' n‖ := by
  rw [fourierCoeffOn_unit_eq_derivative_coeff_of_periodic hn hend hf hf']
  simp

/-- Vector-valued integration by parts on the unit interval for periodic Fourier coefficients. -/
theorem fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {f f' : ℝ → E} {n : ℤ}
    (hn : n ≠ 0)
    (hend : f 1 = f 0)
    (hf : ∀ x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 1) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n =
      (-(1 / (-2 * Real.pi * Complex.I * (n : ℂ)))) •
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f' n := by
  let c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  let u : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (1 : ℝ))
  let u' : ℝ → ℂ := fun x => c * u x
  have hu : ∀ x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt u (u' x) x := by
    intro x _hx
    have h := hasDerivAt_fourier_neg (T := (1 : ℝ)) n x
    simpa [u, u', c] using h
  have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 := by
    have hcont : Continuous u' := by
      unfold u'
      exact continuous_const.mul ((fourier (-n)).continuous.comp
        (AddCircle.continuous_mk' (p := (1 : ℝ))))
    exact hcont.intervalIntegrable 0 1
  have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (a := (0 : ℝ)) (b := 1) (𝕜 := ℂ) (E := E) (u := u) (u' := u')
    (v := f) (v' := f') hu hf hu' hf'
  have hfourier_one : fourier (-n) (((1 : ℝ) : AddCircle (1 : ℝ))) = 1 := by
    simp only [fourier_coe_apply]
    have h0 := Complex.exp_int_mul_two_pi_mul_I (-n)
    rw [← h0]
    congr 1
    norm_num
    ring
  have hfourier_zero : fourier (-n) (((0 : ℝ) : AddCircle (1 : ℝ))) = 1 := by
    simp
  have hu10 : u 1 = u 0 := by
    change fourier (-n) (((1 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (-n) (((0 : ℝ) : AddCircle (1 : ℝ)))
    rw [hfourier_one, hfourier_zero]
  have hboundary : u 1 • f 1 - u 0 • f 0 = (0 : E) := by
    rw [hend, hu10, sub_self]
  have hparts' :
      ∫ x in (0 : ℝ)..1, u x • f' x = - ∫ x in (0 : ℝ)..1, u' x • f x := by
    rw [hparts, hboundary, zero_sub]
  have hu'_int :
      ∫ x in (0 : ℝ)..1, u' x • f x =
        c • ∫ x in (0 : ℝ)..1, u x • f x := by
    calc
      ∫ x in (0 : ℝ)..1, u' x • f x =
          ∫ x in (0 : ℝ)..1, c • (u x • f x) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with x
            simp [u', smul_smul]
      _ = c • ∫ x in (0 : ℝ)..1, u x • f x := by
            exact intervalIntegral.integral_smul c (fun x => u x • f x)
  rw [hu'_int] at hparts'
  have hc_ne : c ≠ 0 := by
    unfold c
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num [Real.pi_ne_zero]
      · exact Complex.I_ne_zero
    · exact_mod_cast hn
  have hrel :
      ∫ x in (0 : ℝ)..1, u x • f x =
        (-(1 / c)) • ∫ x in (0 : ℝ)..1, u x • f' x := by
    rw [hparts']
    simp [smul_smul, hc_ne]
  rw [fourierCoeffOn_eq_integral f n (show (0 : ℝ) < 1 by norm_num)]
  rw [fourierCoeffOn_eq_integral f' n (show (0 : ℝ) < 1 by norm_num)]
  dsimp [u, c]
  norm_num
  simpa [u, c] using hrel

/-- Norm form of vector-valued unit-interval integration by parts. -/
theorem norm_fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {f f' : ℝ → E} {n : ℤ}
    (hn : n ≠ 0)
    (hend : f 1 = f 0)
    (hf : ∀ x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 1) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f' n‖ := by
  rw [fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn hend hf hf']
  simp [norm_smul]

/-- A unit-interval Fourier coefficient is bounded by the integral of the integrand norm. -/
theorem norm_fourierCoeffOn_unit_le_integral_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℝ → E) (n : ℤ) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n‖ ≤
      ∫ t in (0 : ℝ)..1, ‖f t‖ := by
  rw [fourierCoeffOn_eq_integral f n (show (0 : ℝ) < 1 by norm_num)]
  norm_num
  have hmain :
      ‖∫ t in (0 : ℝ)..1, fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ)) • f t‖ ≤
        ∫ t in (0 : ℝ)..1,
          ‖fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ)) • f t‖ :=
    intervalIntegral.norm_integral_le_integral_norm (show (0 : ℝ) ≤ 1 by norm_num)
  have hnorm :
      (∫ t in (0 : ℝ)..1,
          ‖fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ)) • f t‖) =
        ∫ t in (0 : ℝ)..1, ‖f t‖ := by
    refine intervalIntegral.integral_congr ?_
    intro t _ht
    change ‖fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ)) • f t‖ = ‖f t‖
    rw [norm_smul]
    have hfourier : ‖fourier (-n) ((t : ℝ) : AddCircle (1 : ℝ))‖ = 1 := by
      simp only [fourier_coe_apply]
      rw [Complex.norm_exp]
      simp
    rw [hfourier, one_mul]
  rw [hnorm] at hmain
  simpa [fourier_coe_apply] using hmain

/-- A unit-interval Fourier coefficient is bounded by a uniform bound on the integrand norm. -/
theorem norm_fourierCoeffOn_unit_le_of_norm_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℝ → E) (n : ℤ) {C : ℝ}
    (hfint : IntervalIntegrable (fun t : ℝ => ‖f t‖) MeasureTheory.volume 0 1)
    (hbound : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → ‖f t‖ ≤ C) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n‖ ≤ C := by
  have hconst : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hmono :
      (∫ t in (0 : ℝ)..1, ‖f t‖) ≤ ∫ _t in (0 : ℝ)..1, C :=
    intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      hfint hconst hbound
  have hmono' : (∫ t in (0 : ℝ)..1, ‖f t‖) ≤ C := by
    simpa using hmono
  exact (norm_fourierCoeffOn_unit_le_integral_norm f n).trans hmono'

/-- Vector-valued integration by parts for a one-coordinate slice of a frequency function. -/
theorem fourierCoeffOn_updateCoord_eq_smul_derivative_coeff_of_periodic {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {F F' : RealCoord d → E} (ω : RealCoord d) (i : Fin d)
    {n : ℤ}
    (hn : n ≠ 0)
    (hend : F (Function.update ω i 1) = F (Function.update ω i 0))
    (hf : ∀ t, t ∈ Set.uIcc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ => F (Function.update ω i s))
        (F' (Function.update ω i t)) t)
    (hf' : IntervalIntegrable
      (fun t : ℝ => F' (Function.update ω i t)) MeasureTheory.volume 0 1) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => F (Function.update ω i t)) n =
      (-(1 / (-2 * Real.pi * Complex.I * (n : ℂ)))) •
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ => F' (Function.update ω i t)) n := by
  exact fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn hend hf hf'

/-- Norm form of vector-valued integration by parts for a coordinate frequency slice. -/
theorem norm_fourierCoeffOn_updateCoord_eq_smul_derivative_coeff_of_periodic {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {F F' : RealCoord d → E} (ω : RealCoord d) (i : Fin d)
    {n : ℤ}
    (hn : n ≠ 0)
    (hend : F (Function.update ω i 1) = F (Function.update ω i 0))
    (hf : ∀ t, t ∈ Set.uIcc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ => F (Function.update ω i s))
        (F' (Function.update ω i t)) t)
    (hf' : IntervalIntegrable
      (fun t : ℝ => F' (Function.update ω i t)) MeasureTheory.volume 0 1) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => F (Function.update ω i t)) n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ => F' (Function.update ω i t)) n‖ := by
  exact norm_fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn hend hf hf'

/-- One integration-by-parts step for repeated same-coordinate frequency-directional derivatives. -/
theorem fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_eq_smul_succ
    {d : ℕ} (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
            (Function.update ω i t)) n =
      (-(1 / (-2 * Real.pi * Complex.I * (n : ℂ)))) •
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            frequencyDirectionalTimeIteratedFDeriv G timeOrder (freqOrder + 1) i x
              (Function.update ω i t)) n := by
  haveI : IsScalarTower ℝ ℂ
      (ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => RealCoord d) ℂ) :=
    ⟨fun r c f => by
      ext v
      change (r • c) * f v = r • (c * f v)
      rw [Complex.real_smul, Complex.real_smul]
      ring⟩
  refine fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn ?_ ?_ ?_
  · exact frequencyDirectionalTimeIteratedFDeriv_updateCoord_endpoint G timeOrder freqOrder x ω i
  · intro t _ht
    exact frequencyDirectionalTimeIteratedFDeriv_updateCoord_hasDerivAt G timeOrder freqOrder
      i x ω t
  · exact frequencyDirectionalTimeIteratedFDeriv_updateCoord_intervalIntegrable G timeOrder
      (freqOrder + 1) x ω i

/-- Norm form of one integration-by-parts step for repeated same-coordinate frequency-directional
derivatives. -/
theorem norm_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_eq_succ
    {d : ℕ} (G : SmoothStandardZakSection d) (timeOrder freqOrder : ℕ)
    (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x
            (Function.update ω i t)) n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            frequencyDirectionalTimeIteratedFDeriv G timeOrder (freqOrder + 1) i x
              (Function.update ω i t)) n‖ := by
  haveI : IsScalarTower ℝ ℂ
      (ContinuousMultilinearMap ℝ (fun _ : Fin timeOrder => RealCoord d) ℂ) :=
    ⟨fun r c f => by
      ext v
      change (r • c) * f v = r • (c * f v)
      rw [Complex.real_smul, Complex.real_smul]
      ring⟩
  refine norm_fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn ?_ ?_ ?_
  · exact frequencyDirectionalTimeIteratedFDeriv_updateCoord_endpoint G timeOrder freqOrder x ω i
  · intro t _ht
    exact frequencyDirectionalTimeIteratedFDeriv_updateCoord_hasDerivAt G timeOrder freqOrder
      i x ω t
  · exact frequencyDirectionalTimeIteratedFDeriv_updateCoord_intervalIntegrable G timeOrder
      (freqOrder + 1) x ω i

/-- Iterated norm form of same-coordinate frequency integration by parts. -/
theorem norm_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_eq_iterate
    {d : ℕ} (G : SmoothStandardZakSection d) (timeOrder startOrder steps : ℕ)
    (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          frequencyDirectionalTimeIteratedFDeriv G timeOrder startOrder i x
            (Function.update ω i t)) n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ ^ steps *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            frequencyDirectionalTimeIteratedFDeriv G timeOrder (startOrder + steps) i x
              (Function.update ω i t)) n‖ := by
  induction steps generalizing startOrder with
  | zero =>
      simp
  | succ steps ih =>
      rw [norm_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_eq_succ
        G timeOrder startOrder x ω i hn]
      rw [ih (startOrder + 1)]
      rw [pow_succ]
      ring_nf

/-- Repeated same-coordinate frequency derivatives are bounded on the closed unit time and
frequency cubes. -/
theorem exists_bound_on_standardClosedCubes_of_frequencyDirectionalTimeIteratedFDeriv
    {d : ℕ} (G : SmoothStandardZakSection d)
    (timeOrder freqOrder : ℕ) (i : Fin d) :
    ∃ C : ℝ,
      ∀ x ∈ standardClosedTimeCube d, ∀ ω ∈ standardClosedTimeCube d,
        ‖frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i x ω‖ ≤ C := by
  let S : Set (PhaseSpace d) := standardClosedTimeCube d ×ˢ standardClosedTimeCube d
  have hS : IsCompact S :=
    isCompact_standardClosedTimeCube.prod isCompact_standardClosedTimeCube
  have hcont :
      Continuous fun p : PhaseSpace d =>
        frequencyDirectionalTimeIteratedFDeriv G timeOrder freqOrder i p.1 p.2 :=
    frequencyDirectionalTimeIteratedFDeriv_continuous G timeOrder freqOrder i
  rcases hS.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx ω hω
  exact hC (x, ω) ⟨hx, hω⟩

/-- A closed-cube bound on the final repeated frequency derivative gives the corresponding
one-dimensional Fourier-coefficient decay for every coordinate slice. -/
theorem norm_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_le_factor_bound
    {d : ℕ} (G : SmoothStandardZakSection d) (timeOrder startOrder steps : ℕ)
    (x ω : RealCoord d) (i : Fin d) {n : ℤ} {C : ℝ}
    (hn : n ≠ 0)
    (hbound : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖frequencyDirectionalTimeIteratedFDeriv G timeOrder (startOrder + steps) i x
          (Function.update ω i t)‖ ≤ C) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ =>
          frequencyDirectionalTimeIteratedFDeriv G timeOrder startOrder i x
            (Function.update ω i t)) n‖ ≤
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ ^ steps * C := by
  rw [norm_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_eq_iterate
    G timeOrder startOrder steps x ω i hn]
  have hcont_norm : Continuous fun t : ℝ =>
      ‖frequencyDirectionalTimeIteratedFDeriv G timeOrder (startOrder + steps) i x
        (Function.update ω i t)‖ :=
    (frequencyDirectionalTimeIteratedFDeriv_updateCoord_continuous G timeOrder
      (startOrder + steps) x ω i).norm
  have hfinal :=
    norm_fourierCoeffOn_unit_le_of_norm_bound
      (fun t : ℝ =>
        frequencyDirectionalTimeIteratedFDeriv G timeOrder (startOrder + steps) i x
          (Function.update ω i t)) n
      (hcont_norm.intervalIntegrable 0 1) hbound
  exact mul_le_mul_of_nonneg_left hfinal (pow_nonneg (norm_nonneg _) steps)

/-- Uniform closed-cube version of the one-dimensional same-coordinate IBP bound. -/
theorem exists_bound_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord
    {d : ℕ} (G : SmoothStandardZakSection d) (timeOrder startOrder steps : ℕ)
    (i : Fin d) :
    ∃ C : ℝ,
      ∀ x ∈ standardClosedTimeCube d, ∀ ω ∈ standardClosedTimeCube d, ∀ n : ℤ,
        n ≠ 0 →
          ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
              (fun t : ℝ =>
                frequencyDirectionalTimeIteratedFDeriv G timeOrder startOrder i x
                  (Function.update ω i t)) n‖ ≤
            ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ ^ steps * C := by
  rcases exists_bound_on_standardClosedCubes_of_frequencyDirectionalTimeIteratedFDeriv
      G timeOrder (startOrder + steps) i with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx ω hω n hn
  refine norm_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord_le_factor_bound
    G timeOrder startOrder steps x ω i hn ?_
  intro t ht
  have hω_update : Function.update ω i t ∈ standardClosedTimeCube d := by
    intro j _hj
    by_cases hji : j = i
    · subst j
      simpa [Function.update] using ht
    · simpa [Function.update, hji] using hω j trivial
  exact hC x hx (Function.update ω i t) hω_update

/-- Uniform bound for the full twisted frequency integral after integrating by parts in a
selected nonzero coordinate. -/
theorem exists_bound_twisted_frequencyDirectionalTimeIteratedFDeriv_integral
    {n : ℕ} (G : SmoothStandardZakSection (n + 1))
    (timeOrder startOrder steps : ℕ) (i : Fin (n + 1)) :
    ∃ C : ℝ,
      ∀ x ∈ standardClosedTimeCube (n + 1), ∀ m : Fin (n + 1) → ℤ,
        m i ≠ 0 →
          ‖∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num),
              twistPhase (-m) ω •
                frequencyDirectionalTimeIteratedFDeriv G timeOrder startOrder i x ω‖ ≤
            ‖1 / (-2 * Real.pi * Complex.I * (m i : ℂ))‖ ^ steps * C := by
  rcases exists_bound_fourierCoeffOn_frequencyDirectionalTimeIteratedFDeriv_updateCoord
      G timeOrder startOrder steps i with ⟨C0, hC0⟩
  let M : ℝ :=
    (MeasureTheory.volume : MeasureTheory.Measure (RealCoord n)).real
      (Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num))
  refine ⟨M * C0, ?_⟩
  intro x hx m hm
  rw [twisted_frequencyDirectionalTimeIteratedFDeriv_integral_eq_tail_fourierCoeffOn]
  let factor : ℝ := ‖1 / (-2 * Real.pi * Complex.I * (m i : ℂ))‖ ^ steps
  have hfinite :
      (MeasureTheory.volume : MeasureTheory.Measure (RealCoord n))
          (Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num)) < ⊤ :=
    measure_Qdual_lt_top (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num)
  have hnorm :
      ‖∫ η in Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num),
          twistPhase (fun j : Fin n => (-m) (i.succAbove j)) η •
            fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
              (fun t : ℝ =>
                frequencyDirectionalTimeIteratedFDeriv G timeOrder startOrder i x
                  (Function.update
                    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
                      (0, η))
                    i t))
              (m i)‖ ≤
        M * (factor * C0) := by
    refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := MeasureTheory.volume)
      (s := Qdual (d := n) (q := 1) (show 0 < (1 : ℕ) by norm_num))
      (C := factor * C0) hfinite ?_) |>.trans_eq ?_
    · intro η hη
      rw [norm_smul, norm_twistPhase, one_mul]
      exact hC0 x hx
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (0, η))
        (piFinSuccAbove_symm_zero_mem_standardClosedTimeCube_of_mem_Qdual i hη)
        (m i) hm
    · ring
  exact hnorm.trans_eq (by ring)

/-- Reconstruction-facing coefficients have rapid decay in every positive dimension. -/
theorem inverseZakFourierCoefficientRapidDecay_pos_dim {n : ℕ}
    (G : SmoothStandardZakSection (n + 1)) :
    InverseZakFourierCoefficientRapidDecay G := by
  classical
  intro k order
  rcases exists_bound_on_Q_of_inverseZakFourierCoefficient_iteratedFDeriv
      G (0 : Fin (n + 1) → ℤ) order with ⟨Czero, hCzero⟩
  choose Ccoord hCcoord using fun i : Fin (n + 1) =>
    exists_bound_twisted_frequencyDirectionalTimeIteratedFDeriv_integral
      G order 0 k i
  let Cibp : ℝ := ∑ i : Fin (n + 1), max (Ccoord i) 0
  let Cnonzero : ℝ := 2 ^ k * Cibp
  refine ⟨max Czero Cnonzero, ?_⟩
  intro m x hx
  by_cases hmzero : m = 0
  · subst m
    have hweight :
        (1 + ‖intVec (0 : Fin (n + 1) → ℤ)‖) ^ k = 1 := by
      simp [intVec_zero]
    rw [hweight, one_mul]
    exact (hCzero x hx).trans (le_max_left Czero Cnonzero)
  · rcases exists_coord_intVec_norm_eq (Nat.succ_pos n) m with ⟨i, hmax⟩
    have hmi : m i ≠ 0 := by
      intro hmi
      have hcoord0 : ‖intVec m i‖ = 0 := by
        simp [intVec, hmi]
      have hnorm0 : ‖intVec m‖ = 0 := by
        rw [hmax, hcoord0]
      have hint0 : intVec m = 0 := norm_eq_zero.mp hnorm0
      apply hmzero
      apply intVec_injective
      rw [hint0, intVec_zero]
    have hxClosed : x ∈ standardClosedTimeCube (n + 1) :=
      Q_one_subset_standardClosedTimeCube hx
    have hderiv_eq :
        iteratedFDeriv ℝ order
            (fun y : RealCoord (n + 1) => inverseZakFourierCoefficient G m y) x =
          ∫ ω in Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num),
            twistPhase (-m) ω •
              frequencyDirectionalTimeIteratedFDeriv G order 0 i x ω := by
      rw [iteratedFDeriv_inverseZakFourierCoefficient_eq_twisted_integral]
      refine MeasureTheory.setIntegral_congr_fun
        (measurableSet_Qdual (d := n + 1) (q := 1) (show 0 < (1 : ℕ) by norm_num)) ?_
      intro ω _hω
      dsimp
      rw [← frequencyDirectionalTimeIteratedFDeriv_zero G order i x ω]
    have hfactorBound :=
      hCcoord i x hxClosed m hmi
    rw [← hderiv_eq] at hfactorBound
    let factor : ℝ := ‖1 / (-2 * Real.pi * Complex.I * (m i : ℂ))‖ ^ k
    have hfactorBound' :
        ‖iteratedFDeriv ℝ order
            (fun y : RealCoord (n + 1) => inverseZakFourierCoefficient G m y) x‖ ≤
          factor * max (Ccoord i) 0 := by
      exact hfactorBound.trans
        (mul_le_mul_of_nonneg_left (le_max_left (Ccoord i) 0) (by positivity))
    have hweightFactor :
        (1 + ‖intVec m‖) ^ k * factor ≤ 2 ^ k := by
      simpa [factor] using one_add_norm_intVec_mul_ibp_factor_pow_le m i hmax hmi k
    have hCi_nonneg : 0 ≤ max (Ccoord i) 0 := le_max_right (Ccoord i) 0
    have hCi_le_sum : max (Ccoord i) 0 ≤ Cibp := by
      exact Finset.single_le_sum
        (fun j _hj => le_max_right (Ccoord j) 0) (Finset.mem_univ i)
    calc
      (1 + ‖intVec m‖) ^ k *
          ‖iteratedFDeriv ℝ order
            (fun y : RealCoord (n + 1) => inverseZakFourierCoefficient G m y) x‖
          ≤ (1 + ‖intVec m‖) ^ k * (factor * max (Ccoord i) 0) := by
            exact mul_le_mul_of_nonneg_left hfactorBound' (by positivity)
      _ = ((1 + ‖intVec m‖) ^ k * factor) * max (Ccoord i) 0 := by ring
      _ ≤ 2 ^ k * max (Ccoord i) 0 := by
            exact mul_le_mul_of_nonneg_right hweightFactor hCi_nonneg
      _ ≤ Cnonzero := by
            exact mul_le_mul_of_nonneg_left hCi_le_sum (by positivity)
      _ ≤ max Czero Cnonzero := le_max_right Czero Cnonzero

/-- Reconstruction-facing coefficients have rapid decay in every dimension. -/
theorem inverseZakFourierCoefficientRapidDecay_all_dim {d : ℕ}
    (G : SmoothStandardZakSection d) :
    InverseZakFourierCoefficientRapidDecay G := by
  cases d with
  | zero =>
      exact inverseZakFourierCoefficientRapidDecay_zero_dim G
  | succ n =>
      exact inverseZakFourierCoefficientRapidDecay_pos_dim G

/-- A one-coordinate frequency slice of a Zak-quasiperiodic section has periodic endpoints. -/
theorem frequencySlice_updateCoord_endpoint {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) (i : Fin d) :
    G.F (x, Function.update ω i 1) = G.F (x, Function.update ω i 0) := by
  let m : Fin d → ℤ := Pi.single i (1 : ℤ)
  let base : RealCoord d := Function.update ω i 0
  have hshift : phaseShift (0 : Fin d → ℤ) m (x, base) =
      (x, Function.update ω i 1) := by
    ext j
    · simp [phaseShift, intVec]
    · by_cases hji : j = i
      · subst j
        simp [phaseShift, base, m, intVec]
      · simp [phaseShift, base, m, intVec, hji]
  have htwist : twistPhase (0 : Fin d → ℤ) base = 1 := by
    unfold twistPhase Common.dotProduct Common.intVec
    simp
  calc
    G.F (x, Function.update ω i 1) =
        G.F (phaseShift (0 : Fin d → ℤ) m (x, base)) := by
          rw [hshift]
    _ = twistPhase (0 : Fin d → ℤ) base * G.F (x, base) :=
          G.quasiperiodic 0 m (x, base)
    _ = G.F (x, Function.update ω i 0) := by simp [htwist, base]

/-- Derivative of a one-coordinate frequency slice of a smooth standard Zak section. -/
theorem frequencySlice_updateCoord_hasDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G.F (x, Function.update ω i s))
      ((fderiv ℝ G.F (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ))) t := by
  have hG : HasFDerivAt G.F (fderiv ℝ G.F (x, Function.update ω i t))
      (x, Function.update ω i t) :=
    ((G.smooth.differentiable (by simp) (x, Function.update ω i t)).hasFDerivAt)
  have hconst : HasDerivAt (fun _ : ℝ => x) (0 : RealCoord d) t :=
    hasDerivAt_const t x
  have hfreq :
      HasDerivAt (fun s : ℝ => Function.update ω i s) (Pi.single i (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hasDerivAt_id t
    · simp [hji, hasDerivAt_const t (ω j)]
  have hphase : HasDerivAt (fun s : ℝ => (x, Function.update ω i s))
      (0, Pi.single i (1 : ℝ)) t := hconst.prodMk hfreq
  exact hG.comp_hasDerivAt t hphase

/-- The derivative of a one-coordinate frequency slice is continuous. -/
theorem frequencySlice_updateCoord_derivative_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) (i : Fin d) :
    Continuous fun t : ℝ =>
      (fderiv ℝ G.F (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ)) := by
  have hfd : Continuous (fderiv ℝ G.F) := G.smooth.continuous_fderiv (by simp)
  have hupdate : Continuous fun t : ℝ => Function.update ω i t := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst j
      simpa using continuous_id
    · simpa [hji] using continuous_const
  have hphase : Continuous fun t : ℝ => (x, Function.update ω i t) :=
    continuous_const.prodMk hupdate
  exact (hfd.comp hphase).clm_apply continuous_const

/-- The derivative of a one-coordinate frequency slice is interval-integrable on `[0,1]`. -/
theorem frequencySlice_updateCoord_derivative_intervalIntegrable {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) (i : Fin d) :
    IntervalIntegrable
      (fun t : ℝ =>
        (fderiv ℝ G.F (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ)))
      MeasureTheory.volume 0 1 :=
  (frequencySlice_updateCoord_derivative_continuous G x ω i).intervalIntegrable 0 1

/-- Integration by parts for a one-coordinate frequency slice of a smooth standard Zak section. -/
theorem fourierCoeffOn_frequencySlice_updateCoord_eq_derivative_coeff {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => G.F (x, Function.update ω i t)) n =
      -(1 / (-2 * Real.pi * Complex.I * (n : ℂ))) *
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            (fderiv ℝ G.F (x, Function.update ω i t))
              (0, Pi.single i (1 : ℝ))) n := by
  refine fourierCoeffOn_unit_eq_derivative_coeff_of_periodic hn ?_ ?_ ?_
  · exact frequencySlice_updateCoord_endpoint G x ω i
  · intro t _ht
    exact frequencySlice_updateCoord_hasDerivAt G x ω i t
  · exact frequencySlice_updateCoord_derivative_intervalIntegrable G x ω i

/-- Norm form of integration by parts for a one-coordinate frequency slice. -/
theorem norm_fourierCoeffOn_frequencySlice_updateCoord_eq_derivative_coeff {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => G.F (x, Function.update ω i t)) n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            (fderiv ℝ G.F (x, Function.update ω i t))
              (0, Pi.single i (1 : ℝ))) n‖ := by
  rw [fourierCoeffOn_frequencySlice_updateCoord_eq_derivative_coeff G x ω i hn]
  simp

/-- A one-coordinate frequency slice of the time-coordinate iterated derivative integrand has
periodic endpoints. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_endpoint {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    smoothStandardZakSectionTimeIteratedFDeriv G order x (Function.update ω i 1) =
      smoothStandardZakSectionTimeIteratedFDeriv G order x (Function.update ω i 0) := by
  rw [← iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G order x
    (Function.update ω i 1)]
  rw [← iteratedFDeriv_timeSlice_eq_smoothStandardZakSectionTimeIteratedFDeriv G order x
    (Function.update ω i 0)]
  have hfun :
      (fun y : RealCoord d => G.F (y, Function.update ω i 1)) =
        fun y : RealCoord d => G.F (y, Function.update ω i 0) := by
    funext y
    exact frequencySlice_updateCoord_endpoint G y ω i
  rw [hfun]

/-- Derivative of a one-coordinate frequency slice of the time-coordinate iterated derivative
integrand. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_hasDerivAt {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ)
    (x ω : RealCoord d) (i : Fin d) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => smoothStandardZakSectionTimeIteratedFDeriv G order x
        (Function.update ω i s))
      ((fderiv ℝ
          (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
          (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ))) t := by
  have hG : HasFDerivAt
      (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
      (fderiv ℝ
        (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
        (x, Function.update ω i t))
      (x, Function.update ω i t) :=
    (((smoothStandardZakSectionTimeIteratedFDeriv_contDiff_one G order).differentiable
      (by norm_num) (x, Function.update ω i t)).hasFDerivAt)
  have hconst : HasDerivAt (fun _ : ℝ => x) (0 : RealCoord d) t :=
    hasDerivAt_const t x
  have hfreq :
      HasDerivAt (fun s : ℝ => Function.update ω i s) (Pi.single i (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hasDerivAt_id t
    · simp [hji, hasDerivAt_const t (ω j)]
  have hphase : HasDerivAt (fun s : ℝ => (x, Function.update ω i s))
      (0, Pi.single i (1 : ℝ)) t := hconst.prodMk hfreq
  exact hG.comp_hasDerivAt t hphase

/-- The frequency derivative of a one-coordinate slice of the time-coordinate iterated derivative
integrand is continuous. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_derivative_continuous {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    Continuous fun t : ℝ =>
      (fderiv ℝ
        (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
        (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ)) := by
  have hfd : Continuous (fderiv ℝ
      (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)) :=
    (smoothStandardZakSectionTimeIteratedFDeriv_contDiff_one G order).continuous_fderiv
      (by norm_num)
  have hupdate : Continuous fun t : ℝ => Function.update ω i t := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst j
      simpa using continuous_id
    · simpa [hji] using continuous_const
  have hphase : Continuous fun t : ℝ => (x, Function.update ω i t) :=
    continuous_const.prodMk hupdate
  exact (hfd.comp hphase).clm_apply continuous_const

/-- The frequency derivative of a one-coordinate slice of the time-coordinate iterated derivative
integrand is interval-integrable on `[0, 1]`. -/
theorem smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_derivative_intervalIntegrable
    {d : ℕ} (G : SmoothStandardZakSection d) (order : ℕ)
    (x ω : RealCoord d) (i : Fin d) :
    IntervalIntegrable
      (fun t : ℝ =>
        (fderiv ℝ
          (fun p : PhaseSpace d => smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
          (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ)))
      MeasureTheory.volume 0 1 :=
  (smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_derivative_continuous G order x ω i)
    |>.intervalIntegrable 0 1

/-- Vector-valued integration by parts for a one-coordinate frequency slice of the time-coordinate
iterated derivative integrand. -/
theorem fourierCoeffOn_timeIterated_updateCoord_eq_smul_derivative_coeff {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ)
    (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => smoothStandardZakSectionTimeIteratedFDeriv G order x
          (Function.update ω i t)) n =
      (-(1 / (-2 * Real.pi * Complex.I * (n : ℂ)))) •
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            (fderiv ℝ
              (fun p : PhaseSpace d =>
                smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
              (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ))) n := by
  haveI : IsScalarTower ℝ ℂ
      (ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ) :=
    ⟨fun r c f => by
      ext v
      change (r • c) * f v = r • (c * f v)
      rw [Complex.real_smul, Complex.real_smul]
      ring⟩
  refine fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn ?_ ?_ ?_
  · exact smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_endpoint G order x ω i
  · intro t _ht
    exact smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_hasDerivAt G order x ω i t
  · exact smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_derivative_intervalIntegrable
      G order x ω i

/-- Norm form of vector-valued integration by parts for a one-coordinate frequency slice of the
time-coordinate iterated derivative integrand. -/
theorem norm_fourierCoeffOn_timeIterated_updateCoord_eq_derivative_coeff {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ)
    (x ω : RealCoord d) (i : Fin d) {n : ℤ}
    (hn : n ≠ 0) :
    ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun t : ℝ => smoothStandardZakSectionTimeIteratedFDeriv G order x
          (Function.update ω i t)) n‖ =
      ‖1 / (-2 * Real.pi * Complex.I * (n : ℂ))‖ *
        ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t : ℝ =>
            (fderiv ℝ
              (fun p : PhaseSpace d =>
                smoothStandardZakSectionTimeIteratedFDeriv G order p.1 p.2)
              (x, Function.update ω i t)) (0, Pi.single i (1 : ℝ))) n‖ := by
  haveI : IsScalarTower ℝ ℂ
      (ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ) :=
    ⟨fun r c f => by
      ext v
      change (r • c) * f v = r • (c * f v)
      rw [Complex.real_smul, Complex.real_smul]
      ring⟩
  refine norm_fourierCoeffOn_unit_eq_smul_derivative_coeff_of_periodic hn ?_ ?_ ?_
  · exact smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_endpoint G order x ω i
  · intro t _ht
    exact smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_hasDerivAt G order x ω i t
  · exact smoothStandardZakSectionTimeIteratedFDeriv_updateCoord_derivative_intervalIntegrable
      G order x ω i

theorem mFourier_realCoord_eq_twistPhase {d : ℕ}
    (n : Fin d → ℤ) (ω : RealCoord d) :
    UnitAddTorus.mFourier n (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) =
      twistPhase n ω := by
  unfold UnitAddTorus.mFourier twistPhase Common.dotProduct Common.intVec
  change (∏ i : Fin d, fourier (n i) (((ω i : ℝ) : UnitAddCircle))) =
    Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin d, ((n i : ℤ) : ℝ) * ω i : ℝ))
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  norm_num
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  ring

/-- Coordinatewise quotient map from frequency coordinates to the unit torus. -/
def frequencyToTorus {d : ℕ} : RealCoord d → UnitAddTorus (Fin d) :=
  fun ω i => ((ω i : ℝ) : UnitAddCircle)

/-- Bundled continuous version of `frequencyToTorus`. -/
def frequencyToTorusContinuous {d : ℕ} : C(RealCoord d, UnitAddTorus (Fin d)) :=
  ⟨frequencyToTorus (d := d), by
    rw [continuous_pi_iff]
    intro i
    exact (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_apply i)⟩

/-- The coordinatewise map `ℝ^d → (ℝ/ℤ)^d` is an open quotient map. -/
theorem frequencyToTorus_isOpenQuotientMap {d : ℕ} :
    IsOpenQuotientMap (frequencyToTorusContinuous (d := d)) := by
  change IsOpenQuotientMap (Pi.map (fun _ : Fin d => fun x : ℝ => (x : UnitAddCircle)))
  exact IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

/-- If two frequency vectors have the same image in `(ℝ/ℤ)^d`, then they differ by an integer
vector. -/
theorem exists_intVec_eq_of_frequencyToTorus_eq {d : ℕ}
    {ω η : RealCoord d}
    (h : frequencyToTorusContinuous (d := d) ω = frequencyToTorusContinuous η) :
    ∃ m : Fin d → ℤ, η = ω + intVec m := by
  have hcoord : ∀ i : Fin d, ∃ k : ℤ, k • (1 : ℝ) = η i - ω i := by
    intro i
    have hi : ((η i - ω i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr ((congrFun h i).symm)
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hi
  choose m hm using hcoord
  refine ⟨m, ?_⟩
  funext i
  have hmi : (m i : ℝ) = η i - ω i := by
    simpa [zsmul_eq_mul] using hm i
  simp [intVec]
  linarith

/-- A fixed time slice of a smooth Zak-quasiperiodic section is constant on the frequency-torus
fibers. -/
theorem frequencySlice_factorsThrough {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    Function.FactorsThrough (fun ω : RealCoord d => G.F (x, ω))
      (frequencyToTorusContinuous (d := d)) := by
  intro ω η hωη
  rcases exists_intVec_eq_of_frequencyToTorus_eq hωη with ⟨m, hm⟩
  have hphase : phaseShift (0 : Fin d → ℤ) m (x, ω) = (x, η) := by
    simp [phaseShift, hm, intVec_zero]
  have htwist : twistPhase (0 : Fin d → ℤ) ω = 1 := by
    unfold twistPhase Common.dotProduct Common.intVec
    simp
  calc
    G.F (x, ω) = G.F (phaseShift (0 : Fin d → ℤ) m (x, ω)) := by
      simpa [htwist] using (G.quasiperiodic (0 : Fin d → ℤ) m (x, ω)).symm
    _ = G.F (x, η) := by rw [hphase]

/-- The fixed-time frequency slice as a continuous function on `(ℝ/ℤ)^d`. -/
def frequencySliceContinuous {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) : C(RealCoord d, ℂ) :=
  ⟨fun ω : RealCoord d => G.F (x, ω),
    G.smooth.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem frequencySliceContinuous_factorsThrough {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) :
    Function.FactorsThrough (frequencySliceContinuous G x)
      (frequencyToTorusContinuous (d := d)) := by
  exact frequencySlice_factorsThrough G x

/-- Descended fixed-time frequency slice on the unit torus. -/
def frequencySliceTorus {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) : C(UnitAddTorus (Fin d), ℂ) :=
  (frequencyToTorus_isOpenQuotientMap (d := d)).isQuotientMap.lift
    (frequencySliceContinuous G x)
    (frequencySliceContinuous_factorsThrough G x)

theorem frequencySliceTorus_apply_frequencyToTorus {d : ℕ}
    (G : SmoothStandardZakSection d) (x ω : RealCoord d) :
    frequencySliceTorus G x (frequencyToTorusContinuous ω) = G.F (x, ω) := by
  have hcomp := Topology.IsQuotientMap.lift_comp
    ((frequencyToTorus_isOpenQuotientMap (d := d)).isQuotientMap)
    (frequencySliceContinuous G x)
    (frequencySliceContinuous_factorsThrough G x)
  exact congrFun (congrArg DFunLike.coe hcomp) ω

/-- Fixed-time, fixed-time-derivative frequency slice as a continuous function on `ℝ^d`. -/
def timeDerivativeFrequencySliceContinuous {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ) (x : RealCoord d) :
    C(RealCoord d, ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ) :=
  ⟨fun ω : RealCoord d => smoothStandardZakSectionTimeIteratedFDeriv G order x ω,
    smoothStandardZakSectionTimeIteratedFDeriv_continuous_frequency G order x⟩

theorem timeDerivativeFrequencySliceContinuous_factorsThrough {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ) (x : RealCoord d) :
    Function.FactorsThrough (timeDerivativeFrequencySliceContinuous G order x)
      (frequencyToTorusContinuous (d := d)) := by
  intro ω η hωη
  rcases exists_intVec_eq_of_frequencyToTorus_eq hωη with ⟨m, hm⟩
  simpa [timeDerivativeFrequencySliceContinuous, hm] using
    (smoothStandardZakSectionTimeIteratedFDeriv_frequency_int_periodic G order x ω m).symm

/-- Descended fixed-time, fixed-time-derivative frequency slice on the unit torus. -/
def timeDerivativeFrequencySliceTorus {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ) (x : RealCoord d) :
    C(UnitAddTorus (Fin d),
      ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ) :=
  (frequencyToTorus_isOpenQuotientMap (d := d)).isQuotientMap.lift
    (timeDerivativeFrequencySliceContinuous G order x)
    (timeDerivativeFrequencySliceContinuous_factorsThrough G order x)

theorem timeDerivativeFrequencySliceTorus_apply_frequencyToTorus {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ) (x ω : RealCoord d) :
    timeDerivativeFrequencySliceTorus G order x (frequencyToTorusContinuous ω) =
      smoothStandardZakSectionTimeIteratedFDeriv G order x ω := by
  have hcomp := Topology.IsQuotientMap.lift_comp
    ((frequencyToTorus_isOpenQuotientMap (d := d)).isQuotientMap)
    (timeDerivativeFrequencySliceContinuous G order x)
    (timeDerivativeFrequencySliceContinuous_factorsThrough G order x)
  exact congrFun (congrArg DFunLike.coe hcomp) ω

theorem mFourierCoeff_timeDerivativeFrequencySliceTorus_eq_twisted_integral {d : ℕ}
    (G : SmoothStandardZakSection d) (order : ℕ)
    (x : RealCoord d) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (timeDerivativeFrequencySliceTorus G order x :
          UnitAddTorus (Fin d) →
            ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ) n =
      ∫ ω in Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num),
        twistPhase (-n) ω • smoothStandardZakSectionTimeIteratedFDeriv G order x ω := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral
    (f := (timeDerivativeFrequencySliceTorus G order x :
      UnitAddTorus (Fin d) →
        ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ))
    (n := n) (a := fun _ : Fin d => (0 : ℝ))]
  have hset :
      ({ω : RealCoord d | ∀ i : Fin d, ω i ∈ Set.Ioc (0 : ℝ) (0 + 1)} :
          Set (RealCoord d)) =ᵐ[MeasureTheory.volume]
        Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) := by
    have hIocIco :
        (Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1)) =ᵐ[
            (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d))]
          (Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
      exact (MeasureTheory.Measure.pi_Ioc_ae_eq_pi_Icc
        (μ := fun _ : Fin d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (s := Set.univ) (f := fun _ : Fin d => (0 : ℝ)) (g := fun _ : Fin d => (1 : ℝ))).trans
        (MeasureTheory.Measure.pi_Ico_ae_eq_pi_Icc
          (μ := fun _ : Fin d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          (s := Set.univ) (f := fun _ : Fin d => (0 : ℝ))
          (g := fun _ : Fin d => (1 : ℝ))).symm
    simpa [Qdual, Set.pi, zero_add] using hIocIco
  rw [MeasureTheory.setIntegral_congr_set hset]
  refine MeasureTheory.setIntegral_congr_fun
    (measurableSet_Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)) ?_
  intro ω _hω
  have hslice :
      (timeDerivativeFrequencySliceTorus G order x)
          (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) =
        smoothStandardZakSectionTimeIteratedFDeriv G order x ω := by
    simpa [frequencyToTorusContinuous, frequencyToTorus] using
      timeDerivativeFrequencySliceTorus_apply_frequencyToTorus G order x ω
  change UnitAddTorus.mFourier (-n) (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) •
      (timeDerivativeFrequencySliceTorus G order x)
        (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) =
    twistPhase (-n) ω • smoothStandardZakSectionTimeIteratedFDeriv G order x ω
  rw [hslice, mFourier_realCoord_eq_twistPhase]

theorem mFourierCoeff_timeDerivativeFrequencySliceTorus_eq_iteratedFDeriv_inverseZak
    {d : ℕ} (G : SmoothStandardZakSection d) (order : ℕ)
    (x : RealCoord d) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (timeDerivativeFrequencySliceTorus G order x :
          UnitAddTorus (Fin d) →
            ContinuousMultilinearMap ℝ (fun _ : Fin order => RealCoord d) ℂ) n =
      iteratedFDeriv ℝ order
        (fun y : RealCoord d => inverseZakFourierCoefficient G n y) x := by
  rw [mFourierCoeff_timeDerivativeFrequencySliceTorus_eq_twisted_integral]
  exact (iteratedFDeriv_inverseZakFourierCoefficient_eq_twisted_integral G n order x).symm

theorem mFourierCoeff_frequencySliceTorus_eq_inverseZakFourierCoefficient {d : ℕ}
    (G : SmoothStandardZakSection d) (x : RealCoord d) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (frequencySliceTorus G x : UnitAddTorus (Fin d) → ℂ) n =
      inverseZakFourierCoefficient G n x := by
  unfold inverseZakFourierCoefficient inverseStandardZakTimeCoefficient
  rw [UnitAddTorus.mFourierCoeff_eq_integral
    (f := (frequencySliceTorus G x : UnitAddTorus (Fin d) → ℂ))
    (n := n) (a := fun _ : Fin d => (0 : ℝ))]
  have hset :
      ({ω : RealCoord d | ∀ i : Fin d, ω i ∈ Set.Ioc (0 : ℝ) (0 + 1)} :
          Set (RealCoord d)) =ᵐ[MeasureTheory.volume]
        Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) := by
    have hIocIco :
        (Set.pi Set.univ (fun _ : Fin d => Set.Ioc (0 : ℝ) 1)) =ᵐ[
            (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d))]
          (Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)) := by
      exact (MeasureTheory.Measure.pi_Ioc_ae_eq_pi_Icc
        (μ := fun _ : Fin d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (s := Set.univ) (f := fun _ : Fin d => (0 : ℝ)) (g := fun _ : Fin d => (1 : ℝ))).trans
        (MeasureTheory.Measure.pi_Ico_ae_eq_pi_Icc
          (μ := fun _ : Fin d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          (s := Set.univ) (f := fun _ : Fin d => (0 : ℝ))
          (g := fun _ : Fin d => (1 : ℝ))).symm
    simpa [Qdual, Set.pi, zero_add] using hIocIco
  rw [MeasureTheory.setIntegral_congr_set hset]
  refine MeasureTheory.setIntegral_congr_fun
    (measurableSet_Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)) ?_
  intro ω _hω
  have hslice :
      (frequencySliceTorus G x) (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) =
        G.F (x, ω) := by
    simpa [frequencyToTorusContinuous, frequencyToTorus] using
      frequencySliceTorus_apply_frequencyToTorus G x ω
  change UnitAddTorus.mFourier (-n) (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) •
      (frequencySliceTorus G x) (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) =
    twistPhase (-n) ω * G.F (x, ω)
  rw [hslice, mFourier_realCoord_eq_twistPhase]
  simp [smul_eq_mul]

/-- Mathlib's multitorus Fourier reconstruction gives the desired frequency-rectangle
reconstruction once a fixed time slice has been descended to `UnitAddTorus (Fin d)` with the
expected coefficients. -/
theorem inverseZakCoefficient_reconstruction_from_torus_slice {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G)
    {x ω : RealCoord d}
    (hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
    (S : C(UnitAddTorus (Fin d), ℂ))
    (hcoeff : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (S : UnitAddTorus (Fin d) → ℂ) n =
        inverseZakFourierCoefficient G n x)
    (hvalue : S (fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)) = G.F (x, ω)) :
    HasSum
      (fun n : Fin d → ℤ => twistPhase n ω * inverseZakFourierCoefficient G n x)
      (G.F (x, ω)) := by
  let z : UnitAddTorus (Fin d) := fun i : Fin d => ((ω i : ℝ) : UnitAddCircle)
  have hsumCoeff :
      Summable (UnitAddTorus.mFourierCoeff (S : UnitAddTorus (Fin d) → ℂ)) := by
    have hsum := summable_inverseZakFourierCoefficient_of_rapid_decay G hdecay hx
    refine hsum.congr ?_
    intro n
    exact (hcoeff n).symm
  have hpoint := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (d := Fin d) (f := S) hsumCoeff z
  have hpoint' :
      HasSum
        (fun n : Fin d → ℤ =>
          inverseZakFourierCoefficient G n x * UnitAddTorus.mFourier n z)
        (S z) := by
    refine hpoint.congr_fun ?_
    intro n
    simp [hcoeff n, smul_eq_mul]
  have hpoint'' :
      HasSum
        (fun n : Fin d → ℤ => twistPhase n ω * inverseZakFourierCoefficient G n x)
        (S z) := by
    refine hpoint'.congr_fun ?_
    intro n
    rw [mFourier_realCoord_eq_twistPhase]
    ring
  simpa [z, hvalue] using hpoint''

/-- Pointwise reconstruction of a smooth standard Zak section from its frequency-side Fourier
coefficients on the standard rectangle. -/
def InverseZakCoefficientReconstructionOnRectangle {d : ℕ}
    (G : SmoothStandardZakSection d) : Prop :=
  ∀ (x : RealCoord d),
    x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) →
      ∀ (ω : RealCoord d),
        ω ∈ Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) →
          HasSum
            (fun n : Fin d → ℤ => twistPhase n ω * inverseZakFourierCoefficient G n x)
            (G.F (x, ω))

/-- Rapid decay of the reconstruction coefficients is enough for pointwise reconstruction on the
standard rectangle. -/
theorem inverseZakCoefficientReconstructionOnRectangle_of_rapid_decay {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G) :
    InverseZakCoefficientReconstructionOnRectangle G := by
  intro x hx ω _hω
  refine inverseZakCoefficient_reconstruction_from_torus_slice G hdecay hx
    (frequencySliceTorus G x) ?_ ?_
  · intro n
    exact mFourierCoeff_frequencySliceTorus_eq_inverseZakFourierCoefficient G x n
  · simpa [frequencyToTorusContinuous, frequencyToTorus] using
      frequencySliceTorus_apply_frequencyToTorus G x ω

/-- Coefficient-side rapid decay implies the cell-decay hypothesis for the inverse candidate. -/
theorem inverseCandidateCellDecay_of_inverseZakFourierCoefficient_rapid_decay {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G) :
    InverseCandidateCellDecay G := by
  intro k order
  rcases hdecay k order with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n x hx
  simpa [iteratedFDeriv_inverseZakFourierCoefficient_eq] using hC n x hx

/-- Package the inverse-Zak candidate as a Schwartz function from coefficient-side rapid decay. -/
def inverseZakSchwartzOfCoefficientDecay {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G) :
    SchwartzMap (RealCoord d) ℂ :=
  inverseZakSchwartzOfCellDecay G
    (inverseCandidateCellDecay_of_inverseZakFourierCoefficient_rapid_decay G hdecay)

theorem inverseZakSchwartzOfCoefficientDecay_apply {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G) (x : RealCoord d) :
    inverseZakSchwartzOfCoefficientDecay G hdecay x = inverseStandardZakCandidate G x :=
  rfl

theorem zakRaw_inverseZakSchwartzOfCoefficientDecay_eq_on_rectangle {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G)
    (hreconstruct : InverseZakCoefficientReconstructionOnRectangle G)
    {x ω : RealCoord d}
    (hx : x ∈ Q (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num))
    (hω : ω ∈ Qdual (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)) :
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (inverseZakSchwartzOfCoefficientDecay G hdecay) (x, ω) =
      G.F (x, ω) := by
  have hsum := hreconstruct x hx ω hω
  unfold zakRaw
  rw [show (Real.sqrt (1 : ℕ) : ℂ) = 1 by norm_num, one_mul]
  rw [← hsum.tsum_eq]
  refine tsum_congr ?_
  intro n
  simp only [lambdaOfInt_one]
  rw [inverseZakSchwartzOfCoefficientDecay_apply]
  rw [← inverseZakFourierCoefficient_eq_shifted_candidate G n x]
  simp [twistPhase, mul_comm, mul_assoc]

theorem zakRaw_inverseZakSchwartzOfCoefficientDecay_eq_of_rectangle_reconstruction {d : ℕ}
    (G : SmoothStandardZakSection d)
    (hdecay : InverseZakFourierCoefficientRapidDecay G)
    (hreconstruct : InverseZakCoefficientReconstructionOnRectangle G) :
    zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (inverseZakSchwartzOfCoefficientDecay G hdecay) =
      G.F := by
  funext p
  let hq : 0 < (1 : ℕ) := by norm_num
  let f : SchwartzMap (RealCoord d) ℂ := inverseZakSchwartzOfCoefficientDecay G hdecay
  let rep : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  let n : Fin d → ℤ := phaseRepTimeShift hq p
  let m : Fin d → ℤ := phaseRepFreqShift hq p
  have hrep_mem : rep ∈ Q hq ×ˢ Qdual hq :=
    phaseRep_mem_fundamentalRectangle hq (phaseToTorus hq p)
  have hrect :
      zakRaw (d := d) (q := 1) hq f rep = G.F rep := by
    exact zakRaw_inverseZakSchwartzOfCoefficientDecay_eq_on_rectangle G hdecay hreconstruct
      hrep_mem.1 hrep_mem.2
  have hphase_rep : phaseToTorus hq rep = phaseToTorus hq p := by
    simpa [rep] using phaseToTorus_phaseRep hq (phaseToTorus hq p)
  have htorus :
      zakTorus hq f (phaseToTorus hq p) = zakRaw hq f rep := by
    have htorus_rep := zakTorus_comp_phaseToTorus_of_mem_fundamental hq f hrep_mem
    simpa [hphase_rep] using htorus_rep
  have hp_shift : phaseShift n m rep = p := by
    have hp := phaseRep_phaseToTorus_eq_add hq p
    rw [hp]
    simp [phaseShift, rep, n, m]
  have hG : G.F p = twistPhase n rep.2 * G.F rep := by
    simpa [hp_shift] using G.quasiperiodic n m rep
  calc
    zakRaw (d := d) (q := 1) hq f p =
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) rep.2 : ℂ)) *
          zakTorus hq f (phaseToTorus hq p) := by
            simpa [f, rep, n] using zakRaw_eq_rewrap_phase_zakTorus_phaseToTorus hq f p
    _ = twistPhase n rep.2 * zakRaw hq f rep := by
          rw [htorus]
          simp [twistPhase]
    _ = twistPhase n rep.2 * G.F rep := by
          rw [hrect]
    _ = G.F p := hG.symm

/-- Coefficient rapid decay plus exact reconstruction imply the standard inverse-Zak theorem. -/
theorem StandardInverseZakTheorem.of_coefficient_decay_and_reconstruction {d : ℕ}
    (hdecay : ∀ G : SmoothStandardZakSection d, InverseZakFourierCoefficientRapidDecay G)
    (hreconstruct : ∀ G : SmoothStandardZakSection d,
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
          (inverseZakSchwartzOfCoefficientDecay G (hdecay G)) =
        G.F) :
    StandardInverseZakTheorem d := by
  intro G
  exact ⟨inverseZakSchwartzOfCoefficientDecay G (hdecay G), hreconstruct G⟩

theorem StandardInverseZakTheorem.of_coefficient_decay_and_rectangle_reconstruction {d : ℕ}
    (hdecay : ∀ G : SmoothStandardZakSection d, InverseZakFourierCoefficientRapidDecay G)
    (hreconstruct :
      ∀ G : SmoothStandardZakSection d, InverseZakCoefficientReconstructionOnRectangle G) :
    StandardInverseZakTheorem d :=
  StandardInverseZakTheorem.of_coefficient_decay_and_reconstruction hdecay fun G =>
    zakRaw_inverseZakSchwartzOfCoefficientDecay_eq_of_rectangle_reconstruction G (hdecay G)
      (hreconstruct G)

/-- Coefficient rapid decay alone implies the standard inverse-Zak theorem. -/
theorem StandardInverseZakTheorem.of_coefficient_decay {d : ℕ}
    (hdecay : ∀ G : SmoothStandardZakSection d, InverseZakFourierCoefficientRapidDecay G) :
    StandardInverseZakTheorem d :=
  StandardInverseZakTheorem.of_coefficient_decay_and_rectangle_reconstruction hdecay fun G =>
    inverseZakCoefficientReconstructionOnRectangle_of_rapid_decay G (hdecay G)

/-- The standard inverse-Zak theorem for smooth standard Zak-quasiperiodic sections. -/
theorem standardInverseZakTheorem {d : ℕ} : StandardInverseZakTheorem d :=
  StandardInverseZakTheorem.of_coefficient_decay fun G =>
    inverseZakFourierCoefficientRapidDecay_all_dim G

/-- Package a Schwartz function as a `C_Z` window using its raw standard Zak transform. -/
def schwartzToCZWindow {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) : CZWindow d where
  toSignal := f.toLp 2 MeasureTheory.volume
  Z := zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f
  continuous_Z := (zakRaw_contDiff (d := d) (q := 1)
    (show 0 < (1 : ℕ) by norm_num) f).continuous
  quasiperiodic_Z := zakRaw_one_quasiperiodic f
  zak_ae_eq := by
    intro hd
    let hq : 0 < (1 : ℕ) := by norm_num
    simpa [zakTorus, hq] using zakL2_eq_zakTorus_ae (d := d) (q := 1) hq hd f

theorem schwartzToCZWindow_toSignal {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    (schwartzToCZWindow f).toSignal = f.toLp 2 MeasureTheory.volume :=
  rfl

theorem schwartzToCZWindow_Z {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    (schwartzToCZWindow f).Z =
      zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f :=
  rfl

theorem schwartzToCZWindow_continuous_Z {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    Continuous (schwartzToCZWindow f).Z :=
  (schwartzToCZWindow f).continuous_Z

theorem schwartzToCZWindow_quasiperiodic_Z {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    IsZakQuasiperiodic (schwartzToCZWindow f).Z :=
  (schwartzToCZWindow f).quasiperiodic_Z

theorem schwartzToCZWindow_zak_ae_eq {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    ∀ hd : 0 < d,
      (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
          (schwartzToCZWindow f).toSignal : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
         fun z => (schwartzToCZWindow f).Z
            (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) :=
  (schwartzToCZWindow f).zak_ae_eq

private theorem complex_norm_sq_contDiff {d : ℕ}
    (F : PhaseSpace d → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) fun p => ‖F p‖ ^ 2 := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) fun p => (F p).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.contDiff.comp hF
  have him : ContDiff ℝ (⊤ : ℕ∞) fun p => (F p).im := by
    simpa [Complex.imCLM_apply] using Complex.imCLM.contDiff.comp hF
  have hpoly : ContDiff ℝ (⊤ : ℕ∞)
      fun p => (F p).re * (F p).re + (F p).im * (F p).im :=
    (hre.mul hre).add (him.mul him)
  convert hpoly using 1
  funext p
  exact RCLike.norm_sq_eq_def (z := F p)

/-- Smooth raw Zak data has smooth shifted finite-index energy. -/
theorem standardRawEnergy_contDiff {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hF_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l)) :
    ContDiff ℝ (⊤ : ℕ∞) (standardRawEnergy S F) := by
  unfold standardRawEnergy
  refine ContDiff.sum ?_
  intro l _
  refine ContDiff.sum ?_
  intro j _
  exact complex_norm_sq_contDiff (fun p => F l (p - S.finiteIndex.reps j))
    ((hF_smooth l).comp (contDiff_id.sub contDiff_const))

/-- The energy-normalized raw Zak family is smooth whenever the raw family is smooth and its
shifted finite-index energy is everywhere positive. -/
theorem standardNormalizedZakFamily_contDiff {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hF_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l))
    (hpos : ∀ p, 0 < standardRawEnergy S F p) :
    ∀ l, ContDiff ℝ (⊤ : ℕ∞) (standardNormalizedZakFamily S F l) := by
  intro l
  unfold standardNormalizedZakFamily
  have henergy : ContDiff ℝ (⊤ : ℕ∞) (standardRawEnergy S F) :=
    standardRawEnergy_contDiff S F hF_smooth
  have hsqrt :
      ContDiff ℝ (⊤ : ℕ∞) fun p : PhaseSpace d => Real.sqrt (standardRawEnergy S F p) :=
    henergy.sqrt fun p => (hpos p).ne'
  have hinv :
      ContDiff ℝ (⊤ : ℕ∞) fun p : PhaseSpace d =>
        (Real.sqrt (standardRawEnergy S F p))⁻¹ :=
    ContDiff.inv hsqrt fun p => Real.sqrt_ne_zero'.mpr (hpos p)
  simpa [smul_eq_mul] using (Complex.ofRealCLM.contDiff.comp hinv).mul (hF_smooth l)

/-- The actual shifted `C_Z` windows obtained from Schwartz windows and finite-index
representatives. -/
def shiftedSchwartzWindows {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (f : Fin r → SchwartzMap (RealCoord d) ℂ) :
    Fin r × Fin N → CZWindow d :=
  fun i =>
    CZWindow.shift (S.finiteIndex.reps i.2).1 (S.finiteIndex.reps i.2).2
      (schwartzToCZWindow (f i.1))

theorem shiftedSchwartzWindows_signal_formula {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (f : Fin r → SchwartzMap (RealCoord d) ℂ) :
    ShiftedCosetSignalFormula
      (S.toProblem fun l => schwartzToCZWindow (f l)) (shiftedSchwartzWindows S f) := by
  intro i
  rfl

theorem standardCZEnergy_shiftedSchwartzWindows {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (f : Fin r → SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    standardCZEnergy (shiftedSchwartzWindows S f) p =
      ∑ l : Fin r, ∑ j : Fin N,
        ‖(schwartzToCZWindow (f l)).Z (p - S.finiteIndex.reps j)‖ ^ 2 := by
  classical
  unfold standardCZEnergy shiftedSchwartzWindows
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro l _
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [CZWindow.shift, CZWindow.shiftedZ, norm_modulationPhase]
  congr 1

/-- Standard Schwartz Parseval assembly from smooth raw Zak data, conditional only on the
standard inverse-Zak theorem for smooth quasiperiodic sections. -/
theorem exists_standard_schwartz_parseval_frame_of_raw_zak_family_of_inverse_zak
    {d r N : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hF_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l))
    (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (hpos : ∀ p, 0 < standardRawEnergy S F p)
    (henergy_phase :
      ∀ (n m : Fin d → ℤ) (p : PhaseSpace d),
        standardRawEnergy S F (phaseShift n m p) = standardRawEnergy S F p)
    (henergy_reps :
      ∀ (j : Fin N) (p : PhaseSpace d),
        standardRawEnergy S F (p - S.finiteIndex.reps j) = standardRawEnergy S F p)
    (hinv : StandardInverseZakTheorem d) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        (standardProblemFamily (S.toProblem fun l => schwartzToCZWindow (g l))) := by
  classical
  let G : Fin r → PhaseSpace d → ℂ := standardNormalizedZakFamily S F
  have hG_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (G l) :=
    standardNormalizedZakFamily_contDiff S F hF_smooth hpos
  have hG_quasi : ∀ l, IsZakQuasiperiodic (G l) :=
    standardNormalizedZakFamily_quasiperiodic S F hF_quasi henergy_phase
  have hpre :
      ∀ l : Fin r,
        ∃ f : SchwartzMap (RealCoord d) ℂ,
          zakRaw (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) f = G l := by
    intro l
    exact hinv { F := G l, smooth := hG_smooth l, quasiperiodic := hG_quasi l }
  choose g hg using hpre
  refine ⟨g, ?_⟩
  let shifted : Fin r × Fin N → CZWindow d := shiftedSchwartzWindows S g
  have hsignal :
      ShiftedCosetSignalFormula
        (S.toProblem fun l => schwartzToCZWindow (g l)) shifted :=
    shiftedSchwartzWindows_signal_formula S g
  have henergyG :
      ∀ p : PhaseSpace d,
        ∑ l : Fin r, ∑ j : Fin N, ‖G l (p - S.finiteIndex.reps j)‖ ^ 2 = 1 :=
    standardNormalizedZakFamily_energy_eq_one S F hpos henergy_reps
  have hZ : ∀ l, (schwartzToCZWindow (g l)).Z = G l := by
    intro l
    rw [schwartzToCZWindow_Z, hg l]
  have henergyShifted : ∀ p : PhaseSpace d, standardCZEnergy shifted p = 1 := by
    intro p
    rw [show shifted = shiftedSchwartzWindows S g by rfl]
    rw [standardCZEnergy_shiftedSchwartzWindows S g p]
    simpa [hZ] using henergyG p
  have hshiftParseval : IsParsevalFrame (shiftedStandardCZMultiGaborFamily shifted) :=
    standard_shifted_parseval_of_energy_eq_one hd shifted henergyShifted
  exact (standardCosetReduction_parseval_iff
    (S.toProblem fun l => schwartzToCZWindow (g l)) shifted hsignal).mp hshiftParseval

/-- Standard Schwartz Parseval assembly from a smooth quasiperiodic raw Zak family, conditional
on inverse Zak.  Energy invariance is supplied by quasiperiodicity. -/
theorem exists_standard_schwartz_parseval_frame_of_quasiperiodic_raw_zak_family_of_inverse_zak
    {d r N : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hF_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l))
    (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (hpos : ∀ p, 0 < standardRawEnergy S F p)
    (hinv : StandardInverseZakTheorem d) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        (standardProblemFamily (S.toProblem fun l => schwartzToCZWindow (g l))) :=
  exists_standard_schwartz_parseval_frame_of_raw_zak_family_of_inverse_zak hd S F hF_smooth
    hF_quasi hpos (standardRawEnergy_phaseShift_of_quasiperiodic S F hF_quasi)
    (standardRawEnergy_reps_sub_of_quasiperiodic S F hF_quasi) hinv

/-- Standard Schwartz Parseval assembly after choosing coefficients with no common zero on every
finite-index orbit, conditional on inverse Zak. -/
theorem exists_standard_schwartz_parseval_frame_of_coefficients_no_common_zero_of_inverse_zak
    {d r N K : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N)
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ)
    (hφ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (hφ_quasi : ∀ k, IsZakQuasiperiodic (φ k))
    (hpos : ∀ p : PhaseSpace d,
      0 < ∑ l : Fin r, ∑ j : Fin N,
        ‖∑ k : Fin K, c l k * φ k (p - S.finiteIndex.reps j)‖ ^ 2)
    (hinv : StandardInverseZakTheorem d) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        (standardProblemFamily (S.toProblem fun l => schwartzToCZWindow (g l))) := by
  let F : Fin r → PhaseSpace d → ℂ := coefficientRawZakFamily φ c
  have hF_smooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) :=
    coefficientRawZakFamily_contDiff φ c hφ_smooth
  have hF_quasi : ∀ l, IsZakQuasiperiodic (F l) :=
    coefficientRawZakFamily_quasiperiodic φ c hφ_quasi
  have hF_pos : ∀ p, 0 < standardRawEnergy S F p := by
    intro p
    simpa [F, coefficientRawZakFamily, standardRawEnergy] using hpos p
  exact exists_standard_schwartz_parseval_frame_of_quasiperiodic_raw_zak_family_of_inverse_zak
    hd S F hF_smooth hF_quasi hF_pos hinv

/-- Rank-level standard Schwartz positive theorem, conditional only on the standard inverse-Zak
theorem for smooth quasiperiodic sections. -/
theorem exists_standard_schwartz_parseval_frame_of_rank_index_gt_of_inverse_zak
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (S : StandardFiniteIndexConstructionData d N)
    (hinv : StandardInverseZakTheorem d) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        (standardProblemFamily (S.toProblem fun l => schwartzToCZWindow (g l))) := by
  rcases exists_standard_surjective_witnesses S with
    ⟨K, φ, hNK, hφ_smooth, hφ_quasi, hsurj⟩
  rcases exists_coefficients_no_common_zero_orbit hgt hNK S.finiteIndex.reps φ hφ_smooth
      hsurj with
    ⟨c, hpos⟩
  exact exists_standard_schwartz_parseval_frame_of_coefficients_no_common_zero_of_inverse_zak
    (Nat.zero_lt_one.trans hd) S φ c hφ_smooth hφ_quasi hpos hinv

/-- Rank-level standard Schwartz positive theorem. -/
theorem exists_standard_schwartz_parseval_frame_of_rank_index_gt
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (S : StandardFiniteIndexConstructionData d N) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        (standardProblemFamily (S.toProblem fun l => schwartzToCZWindow (g l))) :=
  exists_standard_schwartz_parseval_frame_of_rank_index_gt_of_inverse_zak hd hgt S
    standardInverseZakTheorem

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
