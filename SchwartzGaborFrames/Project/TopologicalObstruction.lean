/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.TwistedPeriodicity
import SchwartzGaborFrames.Common.PeriodicFormsOnCube
import SchwartzGaborFrames.Project.TwistedMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Project/TopologicalObstruction

Contradiction from a smooth twisted-periodic nowhere-zero map
`F : PhaseSlice q → ComplexCoord q`.
-/

namespace SchwartzGaborFrames
namespace Project

open Common

/-! ### Private helper block A: normalization -/

private theorem complexCoordNormSq_pos {q : ℕ} {z : ComplexCoord q} :
    0 < complexCoordNormSq z ↔ z ≠ 0 := by
  constructor
  · intro hz hz0
    subst hz0
    simp [complexCoordNormSq] at hz
  · intro hz
    classical
    by_cases hzero : ∀ r, z r = 0
    · exact (hz <| funext hzero).elim
    · push Not at hzero
      rcases hzero with ⟨r, hr⟩
      have hterm : 0 < Complex.normSq (z r) := Complex.normSq_pos.mpr hr
      have hle : Complex.normSq (z r) ≤ complexCoordNormSq z := by
        unfold complexCoordNormSq
        exact Finset.single_le_sum (fun s _ => Complex.normSq_nonneg _) (Finset.mem_univ r)
      exact hterm.trans_le hle

private theorem complexCoordNorm_ne_zero {q : ℕ} {z : ComplexCoord q} :
    complexCoordNorm z ≠ 0 ↔ z ≠ 0 := by
  unfold complexCoordNorm
  constructor
  · intro hz hz0
    apply hz
    subst hz0
    simp [complexCoordNormSq]
  · intro hz
    exact Real.sqrt_ne_zero'.mpr (complexCoordNormSq_pos.mpr hz)

private theorem complexCoordNormSq_smul {q : ℕ} (c : ℂ) (z : ComplexCoord q) :
    complexCoordNormSq (c • z) = Complex.normSq c * complexCoordNormSq z := by
  unfold complexCoordNormSq
  simp [Complex.normSq_mul, Finset.mul_sum]

private theorem complexCoordNormSq_nonneg {q : ℕ} (z : ComplexCoord q) :
    0 ≤ complexCoordNormSq z := by
  unfold complexCoordNormSq
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private theorem complexCoordNorm_smul_unit {q : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (z : ComplexCoord q) :
    complexCoordNorm (c • z) = complexCoordNorm z := by
  unfold complexCoordNorm
  rw [complexCoordNormSq_smul]
  have hcsq : Complex.normSq c = 1 := by
    calc
      Complex.normSq c = ‖c‖ ^ 2 := by simpa using (RCLike.normSq_eq_def' c)
      _ = 1 := by rw [hc]; norm_num
  rw [hcsq, one_mul]

private theorem complexCoordNorm_smul_real {q : ℕ} (a : ℝ) (ha : 0 ≤ a) (z : ComplexCoord q) :
    complexCoordNorm (a • z) = a * complexCoordNorm z := by
  unfold complexCoordNorm
  change Real.sqrt (complexCoordNormSq ((a : ℂ) • z)) = a * Real.sqrt (complexCoordNormSq z)
  rw [complexCoordNormSq_smul (a : ℂ) z]
  have hsq : Complex.normSq (a : ℂ) = a ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [hsq]
  have hmul : a ^ 2 = a * a := by ring
  rw [hmul, Real.sqrt_mul (mul_nonneg ha ha)]
  have hsqrt : Real.sqrt (a * a) = a := by
    rw [show a * a = a ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg ha]
  rw [hsqrt]

private theorem complexCoordNormSq_contDiff {q : ℕ} {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    {F : α → ComplexCoord q} (hF : ContDiff ℝ ((⊤ : ℕ∞)) F) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun x => complexCoordNormSq (F x)) := by
  unfold complexCoordNormSq
  refine ContDiff.sum ?_
  intro r _
  have hr : ContDiff ℝ ((⊤ : ℕ∞)) (fun x => F x r) := by
    simpa [ComplexCoord] using (contDiff_pi.mp hF) r
  have hre : ContDiff ℝ ((⊤ : ℕ∞)) (fun x => Complex.re (F x r)) := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.contDiff.comp hr
  have him : ContDiff ℝ ((⊤ : ℕ∞)) (fun x => Complex.im (F x r)) := by
    simpa [Complex.imCLM_apply] using Complex.imCLM.contDiff.comp hr
  simpa [Complex.normSq_apply, sq] using (hre.mul hre).add (him.mul him)

private theorem complexCoordNorm_contDiff {q : ℕ} {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    {F : α → ComplexCoord q} (hF : ContDiff ℝ ((⊤ : ℕ∞)) F) (hF_nonzero : ∀ x, F x ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun x => complexCoordNorm (F x)) := by
  unfold complexCoordNorm
  refine (complexCoordNormSq_contDiff hF).sqrt ?_
  intro x
  exact (complexCoordNormSq_pos.mpr (hF_nonzero x)).ne'

private noncomputable def normalize {q : ℕ} (F : PhaseSlice q → ComplexCoord q) :
    PhaseSlice q → ComplexCoord q :=
  fun p => (complexCoordNorm (F p))⁻¹ • F p

private theorem normalize_norm_eq_one {q : ℕ}
    {F : PhaseSlice q → ComplexCoord q} (hF_nonzero : ∀ p, F p ≠ 0) (p : PhaseSlice q) :
    complexCoordNorm (normalize F p) = 1 := by
  unfold normalize
  have hnonneg : 0 ≤ (complexCoordNorm (F p))⁻¹ := by
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsmul := complexCoordNorm_smul_real (q := q) ((complexCoordNorm (F p))⁻¹) hnonneg (F p)
  refine hsmul.trans ?_
  simpa using inv_mul_cancel₀ (complexCoordNorm_ne_zero.mpr (hF_nonzero p))

private theorem normalize_normSq_eq_one {q : ℕ}
    {F : PhaseSlice q → ComplexCoord q} (hF_nonzero : ∀ p, F p ≠ 0) (p : PhaseSlice q) :
    complexCoordNormSq (normalize F p) = 1 := by
  have hnorm : complexCoordNorm (normalize F p) = 1 := normalize_norm_eq_one hF_nonzero p
  have hsq := congrArg (fun t : ℝ => t ^ 2) hnorm
  have hnonneg : 0 ≤ complexCoordNormSq (normalize F p) := complexCoordNormSq_nonneg _
  simpa [complexCoordNorm, sq, Real.sq_sqrt hnonneg] using hsq

private theorem normalize_contDiff {q : ℕ}
    {F : PhaseSlice q → ComplexCoord q}
    (hF_smooth : ContDiff ℝ ((⊤ : ℕ∞)) F) (hF_nonzero : ∀ p, F p ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞)) (normalize F) := by
  unfold normalize
  have hnorm : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => complexCoordNorm (F p)) :=
    complexCoordNorm_contDiff hF_smooth hF_nonzero
  have hinv : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => (complexCoordNorm (F p))⁻¹) := by
    simpa using hnorm.inv (fun p => complexCoordNorm_ne_zero.mpr (hF_nonzero p))
  simpa using hinv.smul hF_smooth

private theorem normalize_isTwistedPeriodic {q : ℕ}
    {F : PhaseSlice q → ComplexCoord q}
    (hF_period : IsTwistedPeriodic F) (_ : ∀ p, F p ≠ 0) :
    IsTwistedPeriodic (normalize F) := by
  unfold normalize
  intro n m p
  have hperiod := hF_period n m p
  simp only
  rw [hperiod]
  have hnorm :
      complexCoordNorm (twistPhase n p.2 • F p) = complexCoordNorm (F p) :=
    complexCoordNorm_smul_unit _ (norm_twistPhase _ _) _
  rw [hnorm]
  simpa [smul_smul] using
    smul_comm ((complexCoordNorm (F p))⁻¹) (twistPhase n p.2) (F p)

/-! ### Private helper block B: coordinate and Liouville one-forms -/

private noncomputable def oneFormOfCLM {q : ℕ} (L : PhaseSlice q →L[ℝ] ℂ) :
    PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (PhaseSlice q) ℂ (0 : Fin 1)) L

private noncomputable def oneFormOfCLMLinear {q : ℕ} :
    (PhaseSlice q →L[ℝ] ℂ) →L[ℝ] PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := PhaseSlice q) (F := ℂ)
    (ι := Fin 1) (0 : Fin 1)).toContinuousLinearMap

private theorem oneFormOfCLM_eq_linear {q : ℕ} (L : PhaseSlice q →L[ℝ] ℂ) :
    oneFormOfCLM L = oneFormOfCLMLinear (q := q) L := by
  simp [oneFormOfCLM, oneFormOfCLMLinear, ContinuousAlternatingMap.ofSubsingletonLIE]

private noncomputable def uCoordCLM {q : ℕ} (j : Fin q) : PhaseSlice q →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (RealCoord q) (RealCoord q)))

private noncomputable def vCoordCLM {q : ℕ} (j : Fin q) : PhaseSlice q →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (RealCoord q) (RealCoord q)))

private noncomputable def timeShiftCocycleCLM {q : ℕ} (n : Fin q → ℤ) :
    PhaseSlice q →L[ℝ] ℂ :=
  ∑ j, ((n j : ℂ)) • vCoordCLM j

private noncomputable def twistPhaseArgCLM {q : ℕ} (n : Fin q → ℤ) :
    PhaseSlice q →L[ℝ] ℂ :=
  ((2 * Real.pi * Complex.I : ℂ)) • timeShiftCocycleCLM n

/-- The constant one-form `\sum_j n_j dv_j` attached to an integer time shift `n`. -/
private noncomputable def timeShiftCocycleForm {q : ℕ} (n : Fin q → ℤ) :
    PhaseSlice q → PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ :=
  fun _ => oneFormOfCLM (timeShiftCocycleCLM n)

private theorem twistPhase_eq_cexp_arg {q : ℕ} (n : Fin q → ℤ) (p : PhaseSlice q) :
    twistPhase n p.2 = Complex.exp (twistPhaseArgCLM n p) := by
  unfold twistPhase twistPhaseArgCLM timeShiftCocycleCLM
    SchwartzGaborFrames.Common.dotProduct intVec vCoordCLM
  simp [Algebra.smul_def, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

private theorem hasFDerivAt_phaseShift {q : ℕ} (n m : Fin q → ℤ) (p : PhaseSlice q) :
    HasFDerivAt (fun x : PhaseSlice q => phaseShift n m x)
      (ContinuousLinearMap.id ℝ (PhaseSlice q)) p := by
  let c : PhaseSlice q := (intVec n, intVec m)
  have hfun : (fun x : PhaseSlice q => phaseShift n m x) = fun x => x + c := by
    funext x
    ext <;> simp [phaseShift, c, intVec]
  rw [hfun]
  simpa using ((ContinuousLinearMap.id ℝ (PhaseSlice q)).hasFDerivAt.add_const c)

private theorem hasFDerivAt_twistPhase {q : ℕ} (n : Fin q → ℤ) (p : PhaseSlice q) :
    HasFDerivAt (fun x : PhaseSlice q => twistPhase n x.2)
      (twistPhase n p.2 • twistPhaseArgCLM n) p := by
  have harg : HasFDerivAt (fun x : PhaseSlice q => twistPhaseArgCLM n x)
      (twistPhaseArgCLM n) p := (twistPhaseArgCLM n).hasFDerivAt
  have hcexp :
      HasFDerivAt (fun x : PhaseSlice q => Complex.exp (twistPhaseArgCLM n x))
        (Complex.exp (twistPhaseArgCLM n p) • twistPhaseArgCLM n) p := harg.cexp
  convert hcexp using 1
  · ext x
    exact twistPhase_eq_cexp_arg n x
  · rw [twistPhase_eq_cexp_arg]

private theorem twistPhase_contDiff {q : ℕ} (n : Fin q → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun x : PhaseSlice q => twistPhase n x.2) := by
  have hcexp : ContDiff ℝ ((⊤ : ℕ∞)) (fun x : PhaseSlice q => Complex.exp (twistPhaseArgCLM n x)) :=
    (twistPhaseArgCLM n).contDiff.cexp
  convert hcexp using 1
  ext x
  exact twistPhase_eq_cexp_arg n x

private noncomputable def liouvilleCLM {q : ℕ} (p : PhaseSlice q) :
    PhaseSlice q →L[ℝ] ℂ :=
  ∑ j, (p.1 j : ℂ) • vCoordCLM j

private noncomputable def liouvilleCLMLinear {q : ℕ} :
    PhaseSlice q →L[ℝ] (PhaseSlice q →L[ℝ] ℂ) :=
  ∑ j, ContinuousLinearMap.smulRight (uCoordCLM j) (vCoordCLM j)

/-- The positive-sign Liouville primitive `\sum_j u_j dv_j`, whose exterior
derivative is the standard symplectic form `\sum_j du_j ∧ dv_j`. -/
private noncomputable def liouvilleForm {q : ℕ} :
    PhaseSlice q → PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ :=
  fun p => oneFormOfCLM (liouvilleCLM p)

private theorem liouvilleCLM_eq_linear {q : ℕ} :
    liouvilleCLM = (liouvilleCLMLinear (q := q) : PhaseSlice q → PhaseSlice q →L[ℝ] ℂ) := by
  funext p
  apply ContinuousLinearMap.ext
  intro y
  rcases y with ⟨u, v⟩
  simp [liouvilleCLM, liouvilleCLMLinear, uCoordCLM, vCoordCLM,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]

private theorem differentiableAt_liouvilleForm {q : ℕ} (p : PhaseSlice q) :
  DifferentiableAt ℝ (liouvilleForm (q := q)) p := by
  have hEq :
      liouvilleForm (q := q) =
        fun x => oneFormOfCLMLinear (q := q) (liouvilleCLMLinear (q := q) x) := by
    funext x
    rw [liouvilleForm, oneFormOfCLM_eq_linear, liouvilleCLM_eq_linear]
  rw [hEq]
  exact (oneFormOfCLMLinear (q := q)).differentiableAt.comp p
    (liouvilleCLMLinear (q := q)).differentiableAt

private theorem liouvilleForm_contDiff {q : ℕ} :
    ContDiff ℝ ((⊤ : ℕ∞)) (liouvilleForm (q := q)) := by
  have hEq :
      liouvilleForm (q := q) =
        fun x => oneFormOfCLMLinear (q := q) (liouvilleCLMLinear (q := q) x) := by
    funext x
    rw [liouvilleForm, oneFormOfCLM_eq_linear, liouvilleCLM_eq_linear]
  rw [hEq]
  exact (oneFormOfCLMLinear (q := q)).contDiff.comp (liouvilleCLMLinear (q := q)).contDiff

private theorem liouvilleCLM_shift {q : ℕ} (n m : Fin q → ℤ) (p : PhaseSlice q) :
    liouvilleCLM (phaseShift n m p) =
      liouvilleCLM p + ∑ j, ((n j : ℂ)) • vCoordCLM j := by
  apply ContinuousLinearMap.ext
  intro y
  rcases y with ⟨u, v⟩
  unfold liouvilleCLM phaseShift intVec vCoordCLM
  simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast, ContinuousLinearMap.coe_sum',
    ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_snd',
    Finset.sum_apply, Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.coe_smul, ContinuousLinearMap.add_apply]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1

private theorem liouvilleForm_shift {q : ℕ} (n m : Fin q → ℤ) (p : PhaseSlice q) :
    liouvilleForm (phaseShift n m p) =
      liouvilleForm p + timeShiftCocycleForm n p := by
  have hclm := liouvilleCLM_shift n m p
  ext w
  change liouvilleCLM (phaseShift n m p) (w 0) =
      (liouvilleCLM p + ∑ j, (n j : ℂ) • vCoordCLM j) (w 0)
  simpa using congrArg (fun L => L (w 0)) hclm

private theorem sum_conj_mul_eq_normSq {q : ℕ} (z : ComplexCoord q) :
    ∑ r, Complex.conjCLE (z r) * z r = (complexCoordNormSq z : ℂ) := by
  calc
    ∑ r, Complex.conjCLE (z r) * z r = ∑ r, z r * Complex.conjCLE (z r) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      rw [mul_comm]
    _ = ∑ r, (Complex.normSq (z r) : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro r hr
      rw [Complex.conjCLE_apply, Complex.mul_conj]
    _ = (complexCoordNormSq z : ℂ) := by
      simp [complexCoordNormSq]

private theorem twist_conj_mul_self {q : ℕ} (n : Fin q → ℤ) (p : PhaseSlice q) :
    Complex.conjCLE (twistPhase n p.2) * twistPhase n p.2 = 1 := by
  rw [Complex.conjCLE_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_twistPhase]
  norm_num

private theorem conj_mul_smul_of_unit {F : Type*} [AddCommMonoid F] [Module ℂ F]
    (a z : ℂ) (u : F) (ha : Complex.conjCLE a * a = 1) :
    (Complex.conjCLE (a * z)) • (a • u) = (Complex.conjCLE z) • u := by
  have ha' : starRingEnd ℂ a * a = 1 := by
    simpa [Complex.conjCLE_apply] using ha
  rw [Complex.conjCLE_apply, map_mul, smul_smul]
  have hs : (starRingEnd ℂ a * starRingEnd ℂ z) * a = starRingEnd ℂ z := by
    calc
      starRingEnd ℂ a * starRingEnd ℂ z * a = starRingEnd ℂ z * (starRingEnd ℂ a * a) := by ring
      _ = starRingEnd ℂ z := by rw [ha', mul_one]
  simpa [Complex.conjCLE_apply] using congrArg (fun c : ℂ => c • u) hs

private theorem conj_mul_self_smul_of_unit {F : Type*} [AddCommMonoid F] [Module ℂ F]
    (a z : ℂ) (u : F) (ha : Complex.conjCLE a * a = 1) :
    (Complex.conjCLE (a * z)) • ((a * z) • u) = (Complex.conjCLE z * z) • u := by
  have ha' : starRingEnd ℂ a * a = 1 := by
    simpa [Complex.conjCLE_apply] using ha
  rw [Complex.conjCLE_apply, map_mul, smul_smul]
  have hs : (starRingEnd ℂ a * starRingEnd ℂ z) * (a * z) = starRingEnd ℂ z * z := by
    calc
      starRingEnd ℂ a * starRingEnd ℂ z * (a * z) =
          (starRingEnd ℂ z * z) * (starRingEnd ℂ a * a) := by ring
      _ = starRingEnd ℂ z * z := by rw [ha', mul_one]
  simpa [Complex.conjCLE_apply] using congrArg (fun c : ℂ => c • u) hs

private noncomputable def alphaCLM {q : ℕ} (ψ : PhaseSlice q → ComplexCoord q) (p : PhaseSlice q) :
    PhaseSlice q →L[ℝ] ℂ :=
  ((2 * Real.pi * Complex.I)⁻¹ : ℂ) •
    ∑ r, (Complex.conjCLE (ψ p r)) • fderiv ℝ (fun x => ψ x r) p

private noncomputable def alphaForm {q : ℕ} (ψ : PhaseSlice q → ComplexCoord q) :
    PhaseSlice q → PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ :=
  fun p => oneFormOfCLM (alphaCLM ψ p)

private instance continuousLinearMap_isScalarTower_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsScalarTower ℝ ℂ (E →L[ℝ] ℂ) where
  smul_assoc a b f := by
    ext x
    change ((a : ℂ) * b) * f x = a • (b * f x)
    simp [Algebra.smul_def, mul_assoc]

private theorem coord_contDiff {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (r : Fin q) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun x => ψ x r) := by
  simpa [ComplexCoord] using (contDiff_pi.mp hψ) r

private theorem alphaCLM_contDiff {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (alphaCLM ψ) := by
  unfold alphaCLM
  have hsum :
      ContDiff ℝ ((⊤ : ℕ∞))
        (fun p => ∑ r, (Complex.conjCLE (ψ p r)) • fderiv ℝ (fun x => ψ x r) p) := by
    refine ContDiff.sum ?_
    intro r _
    have hcoord : ContDiff ℝ ((⊤ : ℕ∞)) (fun x => ψ x r) := coord_contDiff hψ_smooth r
    have hconj : ContDiff ℝ ((⊤ : ℕ∞)) (fun x => Complex.conjCLE (ψ x r)) := by
      simpa [Complex.conjCLE_apply] using Complex.conjCLE.contDiff.comp hcoord
    have hfderiv :
        ContDiff ℝ ((⊤ : ℕ∞)) (fun x => fderiv ℝ (fun y => ψ y r) x) := by
      simpa using hcoord.fderiv_right (m := ((⊤ : ℕ∞))) (by simp)
    exact hconj.smul hfderiv
  exact ContDiff.const_smul (((2 * Real.pi * Complex.I)⁻¹ : ℂ)) hsum

private theorem alphaForm_contDiff {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (alphaForm ψ) := by
  have hEq :
      alphaForm ψ = fun p => oneFormOfCLMLinear (q := q) (alphaCLM ψ p) := by
    funext p
    rw [alphaForm, oneFormOfCLM_eq_linear]
  rw [hEq]
  exact (oneFormOfCLMLinear (q := q)).contDiff.comp (alphaCLM_contDiff hψ_smooth)

private theorem fderiv_coord_shift {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (hψ_period : IsTwistedPeriodic ψ)
    (n m : Fin q → ℤ) (p : PhaseSlice q) (r : Fin q) :
    fderiv ℝ (fun x => ψ x r) (phaseShift n m p) =
      twistPhase n p.2 • fderiv ℝ (fun x => ψ x r) p +
        (twistPhase n p.2 * ψ p r) • twistPhaseArgCLM n := by
  let fr : PhaseSlice q → ℂ := fun x => ψ x r
  have hfr_smooth : ContDiff ℝ ((⊤ : ℕ∞)) fr := coord_contDiff hψ_smooth r
  have hleft :
      HasFDerivAt (fun x : PhaseSlice q => fr (phaseShift n m x))
        (fderiv ℝ fr (phaseShift n m p)) p := by
    have hfr_at : HasFDerivAt fr (fderiv ℝ fr (phaseShift n m p)) (phaseShift n m p) :=
      ((hfr_smooth.differentiable (by simp)) (phaseShift n m p)).hasFDerivAt
    simpa [fr] using hfr_at.comp p (hasFDerivAt_phaseShift n m p)
  have htwist := hasFDerivAt_twistPhase n p
  have hfr_p : HasFDerivAt fr (fderiv ℝ fr p) p :=
    ((hfr_smooth.differentiable (by simp)) p).hasFDerivAt
  have hright0 :
      HasFDerivAt (fun x : PhaseSlice q => twistPhase n x.2 * fr x)
        (twistPhase n p.2 • fderiv ℝ fr p + fr p • (twistPhase n p.2 • twistPhaseArgCLM n)) p := by
    simpa [fr] using htwist.mul hfr_p
  have hfun :
      (fun x : PhaseSlice q => fr (phaseShift n m x)) = fun x => twistPhase n x.2 * fr x := by
    funext x
    exact congrArg (fun z => z r) (hψ_period n m x)
  have hright :
      HasFDerivAt (fun x : PhaseSlice q => fr (phaseShift n m x))
        (twistPhase n p.2 • fderiv ℝ fr p + fr p • (twistPhase n p.2 • twistPhaseArgCLM n)) p := by
    simpa [hfun] using hright0
  calc
    fderiv ℝ fr (phaseShift n m p) =
        twistPhase n p.2 • fderiv ℝ fr p + fr p • (twistPhase n p.2 • twistPhaseArgCLM n) :=
      hleft.unique hright
    _ =
        twistPhase n p.2 • fderiv ℝ fr p + (twistPhase n p.2 * fr p) • twistPhaseArgCLM n := by
      rw [smul_smul, mul_comm]
    _ = twistPhase n p.2 • fderiv ℝ (fun x => ψ x r) p +
        (twistPhase n p.2 * ψ p r) • twistPhaseArgCLM n := by
      rfl

private theorem alphaCLM_shift_of_normSq_one {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (hψ_period : IsTwistedPeriodic ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1)
    (n m : Fin q → ℤ) (p : PhaseSlice q) :
    alphaCLM ψ (phaseShift n m p) = alphaCLM ψ p + timeShiftCocycleCLM n := by
  let c : ℂ := ((2 * Real.pi * Complex.I)⁻¹ : ℂ)
  let tw : ℂ := twistPhase n p.2
  have htw : Complex.conjCLE tw * tw = 1 := by
    simpa [tw] using twist_conj_mul_self n p
  have hterm :
      ∀ r : Fin q,
        Complex.conjCLE (ψ (phaseShift n m p) r) • fderiv ℝ (fun x => ψ x r) (phaseShift n m p) =
          Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
            (Complex.conjCLE (ψ p r) * ψ p r) • twistPhaseArgCLM n := by
    intro r
    have hrper : ψ (phaseShift n m p) r = tw * ψ p r := by
      simpa [tw] using congrArg (fun z => z r) (hψ_period n m p)
    have hrder := fderiv_coord_shift hψ_smooth hψ_period n m p r
    rw [hrper, hrder, smul_add]
    rw [conj_mul_smul_of_unit tw (ψ p r) (fderiv ℝ (fun x => ψ x r) p) htw]
    rw [conj_mul_self_smul_of_unit tw (ψ p r) (twistPhaseArgCLM n) htw]
  unfold alphaCLM
  have hsum_terms :
      (∑ r : Fin q,
          (Complex.conjCLE (ψ (phaseShift n m p) r) •
            fderiv ℝ (fun x => ψ x r) (phaseShift n m p))) =
        (∑ r : Fin q,
          (Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
            (Complex.conjCLE (ψ p r) * ψ p r) • twistPhaseArgCLM n)) := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    exact hterm r
  have hsum :
      ∑ r : Fin q, Complex.conjCLE (ψ p r) * ψ p r = (1 : ℂ) := by
    calc
      ∑ r : Fin q, Complex.conjCLE (ψ p r) * ψ p r = (complexCoordNormSq (ψ p) : ℂ) :=
        sum_conj_mul_eq_normSq (ψ p)
      _ = 1 := by simp [hψ_normSq p]
  have hcoeff :
      c • twistPhaseArgCLM n = timeShiftCocycleCLM n := by
    unfold c twistPhaseArgCLM
    rw [smul_smul]
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      norm_num [Real.pi_ne_zero]
    rw [inv_mul_cancel₀ hne, one_smul]
  rw [hsum_terms]
  calc
    c •
        ∑ r : Fin q,
          (Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
            (Complex.conjCLE (ψ p r) * ψ p r) • twistPhaseArgCLM n)
        =
        c • ∑ r : Fin q, Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
          c • ∑ r : Fin q, (Complex.conjCLE (ψ p r) * ψ p r) • twistPhaseArgCLM n := by
      rw [Finset.sum_add_distrib, smul_add]
    _ =
        c • ∑ r : Fin q, Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
          ∑ r : Fin q, (Complex.conjCLE (ψ p r) * ψ p r) • (c • twistPhaseArgCLM n) := by
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro r hr
      rw [smul_smul, smul_smul, mul_comm]
    _ =
        c • ∑ r : Fin q, Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
          ∑ r : Fin q, (Complex.conjCLE (ψ p r) * ψ p r) • timeShiftCocycleCLM n := by
      rw [hcoeff]
    _ =
        c • ∑ r : Fin q, Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
          (∑ r : Fin q, Complex.conjCLE (ψ p r) * ψ p r) • timeShiftCocycleCLM n := by
      rw [← Finset.sum_smul]
    _ = c • ∑ r : Fin q, Complex.conjCLE (ψ p r) • fderiv ℝ (fun x => ψ x r) p +
          timeShiftCocycleCLM n := by
      rw [hsum, one_smul]

private theorem alphaForm_shift_of_normSq_one {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (hψ_period : IsTwistedPeriodic ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1)
    (n m : Fin q → ℤ) (p : PhaseSlice q) :
    alphaForm ψ (phaseShift n m p) = alphaForm ψ p + timeShiftCocycleForm n p := by
  have hclm := alphaCLM_shift_of_normSq_one hψ_smooth hψ_period hψ_normSq n m p
  ext w
  change alphaCLM ψ (phaseShift n m p) (w 0) = (alphaCLM ψ p + timeShiftCocycleCLM n) (w 0)
  simpa using congrArg (fun L => L (w 0)) hclm

private noncomputable def betaForm {q : ℕ} (ψ : PhaseSlice q → ComplexCoord q) :
    PhaseSlice q → PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ :=
  fun p => alphaForm ψ p - liouvilleForm p

private theorem betaForm_contDiff {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ) := by
  unfold betaForm
  exact (alphaForm_contDiff hψ_smooth).sub liouvilleForm_contDiff

private theorem betaForm_periodic {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (hψ_period : IsTwistedPeriodic ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1) :
    IsZPhasePeriodicForm (betaForm ψ) := by
  intro n m p
  unfold betaForm
  rw [alphaForm_shift_of_normSq_one hψ_smooth hψ_period hψ_normSq, liouvilleForm_shift]
  abel

private theorem fderiv_liouvilleCoeff {q : ℕ} (w : PhaseSlice q) (p : PhaseSlice q) :
    fderiv ℝ (fun x : PhaseSlice q => ∑ j, x.1 j • (vCoordCLM j) w) p =
      ∑ j, ((vCoordCLM j) w) • uCoordCLM j := by
  have hL : (fun x : PhaseSlice q => ∑ j, x.1 j • (vCoordCLM j) w) =
      (∑ j, ((vCoordCLM j) w) • uCoordCLM j : PhaseSlice q →L[ℝ] ℂ) := by
    funext x
    simp only [uCoordCLM, vCoordCLM, Complex.real_smul, ContinuousLinearMap.coe_sum',
      ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_comp',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply]
    refine Finset.sum_congr rfl ?_
    intro j hj
    change ↑(x.1 j) * ↑(w.2 j) = (↑(w.2 j) : ℂ) * ↑(x.1 j)
    rw [mul_comm]
  rw [hL]
  simpa using (((∑ j, ((vCoordCLM j) w) • uCoordCLM j : PhaseSlice q →L[ℝ] ℂ).hasFDerivAt).fderiv :
    fderiv ℝ (↑(∑ j, ((vCoordCLM j) w) • uCoordCLM j : PhaseSlice q →L[ℝ] ℂ)) p =
      (∑ j, ((vCoordCLM j) w) • uCoordCLM j : PhaseSlice q →L[ℝ] ℂ))

private theorem extDeriv_liouville_eq_stdSymplectic {q : ℕ} :
    extDeriv (liouvilleForm (q := q)) = stdSymplecticForm q := by
  funext p
  ext v
  rw [extDeriv_apply]
  · rw [Common.stdSymplecticForm_apply]
    suffices
        (fderiv ℝ (fun x ↦ ∑ x_1, x.1 x_1 • (↑((v 1).2 x_1) : ℂ)) p) (v 0) +
            -(fderiv ℝ (fun x ↦ ∑ x_1, x.1 x_1 • (↑((v 0).2 x_1) : ℂ)) p) (v 1) =
          ∑ x, (((v 0).1 x : ℝ) : ℂ) * (((v 1).2 x : ℝ) : ℂ) -
            ∑ x, (((v 1).1 x : ℝ) : ℂ) * (((v 0).2 x : ℝ) : ℂ) by
      simpa [liouvilleForm, liouvilleCLM, oneFormOfCLM] using this
    have h0 :
        fderiv ℝ (fun x => ∑ j, x.1 j • (vCoordCLM j) (Fin.tail v 0)) p =
          ∑ j, ((vCoordCLM j) (Fin.tail v 0)) • uCoordCLM j := by
      simpa using fderiv_liouvilleCoeff (w := Fin.tail v 0) p
    have h1 :
        fderiv ℝ (fun x => ∑ c, x.1 c • (vCoordCLM c) (Fin.removeNth 1 v 0)) p =
          ∑ j, ((vCoordCLM j) (Fin.removeNth 1 v 0)) • uCoordCLM j := by
      simpa using fderiv_liouvilleCoeff (w := Fin.removeNth 1 v 0) p
    have h0v :
        (fderiv ℝ (fun x => ∑ j, x.1 j • (↑((v 1).2 j) : ℂ)) p) (v 0) =
          ∑ j, ((v 1).2 j : ℂ) * ((v 0).1 j : ℂ) := by
      simpa [uCoordCLM, vCoordCLM, Fin.tail, Function.comp_apply, smul_eq_mul] using
        (congrArg (fun L : PhaseSlice q →L[ℝ] ℂ => L (v 0)) h0)
    have h1v :
        (fderiv ℝ (fun x => ∑ c, x.1 c • (↑((v 0).2 c) : ℂ)) p) (v 1) =
          ∑ j, ((v 0).2 j : ℂ) * ((v 1).1 j : ℂ) := by
      simpa [uCoordCLM, vCoordCLM, Fin.removeNth, Function.comp_apply, smul_eq_mul] using
        (congrArg (fun L : PhaseSlice q →L[ℝ] ℂ => L (v 1)) h1)
    have hs0 :
        (∑ x, ((v 1).2 x : ℂ) * ((v 0).1 x : ℂ)) =
          ∑ x, ((v 0).1 x : ℂ) * ((v 1).2 x : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [mul_comm]
    have hs1 :
        (∑ x, ((v 0).2 x : ℂ) * ((v 1).1 x : ℂ)) =
          ∑ x, ((v 1).1 x : ℂ) * ((v 0).2 x : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [mul_comm]
    calc
      (fderiv ℝ (fun x ↦ ∑ x_1, x.1 x_1 • (↑((v 1).2 x_1) : ℂ)) p) (v 0) +
          -(fderiv ℝ (fun x ↦ ∑ x_1, x.1 x_1 • (↑((v 0).2 x_1) : ℂ)) p) (v 1)
          = ∑ x, ((v 1).2 x : ℂ) * ((v 0).1 x : ℂ) +
              -(∑ x, ((v 0).2 x : ℂ) * ((v 1).1 x : ℂ)) := by
              rw [h0v, h1v]
      _ = ∑ x, ((v 0).1 x : ℂ) * ((v 1).2 x : ℂ) +
            -(∑ x, ((v 1).1 x : ℂ) * ((v 0).2 x : ℂ)) := by
            rw [hs0, hs1]
      _ = ∑ x, ((v 0).1 x : ℂ) * ((v 1).2 x : ℂ) -
            ∑ x, ((v 1).1 x : ℂ) * ((v 0).2 x : ℂ) := by
            simp [sub_eq_add_neg]
  · simpa using differentiableAt_liouvilleForm (q := q) p

private theorem extDeriv_alpha_eq_stdSymplectic_add_extDeriv_beta
    {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) :
    extDeriv (alphaForm ψ) =
      fun p => stdSymplecticForm q p + extDeriv (betaForm ψ) p := by
  funext p
  have hα : DifferentiableAt ℝ (alphaForm ψ) p :=
    ((alphaForm_contDiff hψ_smooth).differentiable (by simp)) p
  have hℓ : DifferentiableAt ℝ (liouvilleForm (q := q)) p := differentiableAt_liouvilleForm p
  have hβ :
      extDeriv (betaForm ψ) p =
        extDeriv (alphaForm ψ) p - extDeriv (liouvilleForm (q := q)) p := by
    have hsum :
        betaForm ψ =
          fun x => alphaForm ψ x + (-1 : ℂ) • liouvilleForm (q := q) x := by
      funext x
      ext y
      simp [betaForm, sub_eq_add_neg]
    have hnegℓ : DifferentiableAt ℝ (fun x => (-1 : ℂ) • liouvilleForm (q := q) x) p := by
      simpa using hℓ.const_smul (-1 : ℂ)
    rw [hsum, extDeriv_fun_add hα hnegℓ]
    have hs :
        extDeriv (fun x => (-1 : ℂ) • liouvilleForm (q := q) x) p =
          (-1 : ℂ) • extDeriv (liouvilleForm (q := q)) p := by
      have hreal :
          (fun x => (-1 : ℂ) • liouvilleForm (q := q) x) =
            (-1 : ℝ) • liouvilleForm (q := q) := by
        funext x
        ext y
        simp [Pi.smul_apply]
      rw [hreal]
      rw [extDeriv_smul (x := p) (-1 : ℝ) (liouvilleForm (q := q))]
      simp
    rw [hs]
    simp [sub_eq_add_neg]
  rw [hβ, extDeriv_liouville_eq_stdSymplectic]
  ext v
  simp [sub_eq_add_neg]

private theorem extDeriv_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hω : ContDiff ℝ ((⊤ : ℕ∞)) ω) :
    ContDiff ℝ ((⊤ : ℕ∞)) (extDeriv ω) := by
  unfold extDeriv
  simpa using
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp
      (hω.fderiv_right (m := ((⊤ : ℕ∞))) (by simp))

private theorem extDeriv_periodic {q k : ℕ}
    {β : PhaseSlice q → PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) β)
    (hβ_periodic : IsZPhasePeriodicForm β) :
    IsZPhasePeriodicForm (extDeriv β) := by
  intro n m p
  let c : PhaseSlice q := (intVec n, intVec m)
  have hphase_fun : (fun x : PhaseSlice q => phaseShift n m x) = fun x => x + c := by
    funext x
    ext <;> simp [phaseShift, c, intVec]
  have hphase_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun x : PhaseSlice q => phaseShift n m x) := by
    rw [hphase_fun]
    simpa using ((ContinuousLinearMap.id ℝ (PhaseSlice q)).contDiff.add contDiff_const)
  have hpull :=
    extDeriv_pullback (ω := β) (f := fun x : PhaseSlice q => phaseShift n m x)
      (((hβ_smooth.differentiable (by simp)) (phaseShift n m p))) hphase_smooth.contDiffAt (by
        have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
          exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
        simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hphase_id :
      fderiv ℝ (fun y : PhaseSlice q => phaseShift n m y) p =
        ContinuousLinearMap.id ℝ (PhaseSlice q) := by
    rw [hphase_fun]
    simp
  have hfun :
      (fun x : PhaseSlice q =>
        (β (phaseShift n m x)).compContinuousLinearMap
          (fderiv ℝ (fun y : PhaseSlice q => phaseShift n m y) x)) = β := by
    funext x
    rw [hβ_periodic n m x, hphase_fun]
    ext v
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hpull' :
      (extDeriv β (phaseShift n m p)).compContinuousLinearMap
        (fderiv ℝ (fun y : PhaseSlice q => phaseShift n m y) p) =
      extDeriv β p := by
    simpa [hfun] using hpull.symm
  rw [hphase_id] at hpull'
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply] using hpull'

private theorem stdSymplecticForm_contDiff {q : ℕ} :
    ContDiff ℝ ((⊤ : ℕ∞)) (stdSymplecticForm q) := by
  simpa using
    (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞)) (fun _ : PhaseSlice q => stdSymplecticForm q 0))

private theorem stdSymplecticForm_periodic {q : ℕ} :
    IsZPhasePeriodicForm (stdSymplecticForm q) := by
  intro n m p
  rfl

set_option maxHeartbeats 250000 in
-- The bilinear split proof below elaborates a large casted `alternatizeUncurryFin` expression.
-- Raising the heartbeat locally keeps the project default unchanged.
private theorem extDeriv_formWedge_one_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {β : E → E [⋀^Fin 1]→L[ℝ] ℂ} {η : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) (hη : ContDiff ℝ ((⊤ : ℕ∞)) η) :
    extDeriv (fun x => formWedge (β x) (η x)) =
      fun x =>
        Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge (extDeriv β x) (η x)) -
        Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge (β x) (extDeriv η x)) := by
  funext x
  have hβ' : HasFDerivAt β (fderiv ℝ β x) x :=
    (hβ.differentiable (by simp) x).hasFDerivAt
  have hη' : HasFDerivAt η (fderiv ℝ η x) x :=
    (hη.differentiable (by simp) x).hasFDerivAt
  have hfw := (formWedgeCLM (m := 1) (n := n)).hasFDerivAt_of_bilinear hβ' hη'
  have hconstright : HasFDerivAt (fun y => formWedge (β y) (η x))
      (((ContinuousLinearMap.precompL E (formWedgeCLM (m := 1) (n := n)))
        (fderiv ℝ β x)) (η x)) x := by
    simpa using
      (formWedgeCLM (m := 1) (n := n)).hasFDerivAt_of_bilinear hβ'
        ((hasFDerivAt_const (x := x) (c := η x)) : HasFDerivAt (fun _ : E => η x) 0 x)
  have hconstleft : HasFDerivAt (fun y => formWedge (β x) (η y))
      (((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) (β x))
        (fderiv ℝ η x))) x := by
    simpa using ((formWedgeCLM (m := 1) (n := n) (β x)).hasFDerivAt.comp x hη')
  rw [extDeriv]
  change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun y => (formWedgeCLM (m := 1) (n := n) (β y)) (η y)) x) = _
  rw [hfw.fderiv]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_add]
  have hright :
      ContinuousAlternatingMap.alternatizeUncurryFin
        (((ContinuousLinearMap.precompL E (formWedgeCLM (m := 1) (n := n)))
          (fderiv ℝ β x)) (η x)) =
      Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge (extDeriv β x) (η x)) := by
    calc
      ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompL E (formWedgeCLM (m := 1) (n := n)))
            (fderiv ℝ β x)) (η x)) =
          ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (fun y => formWedge (β y) (η x)) x) := by
        rw [hconstright.fderiv]
      _ = Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
            (formWedge (extDeriv β x) (η x)) := by
        simpa [extDeriv] using
          congrArg (fun f => f x)
            (extDeriv_formWedge_const_right (β := β) (B := η x) hβ)
  have hleft :
      ContinuousAlternatingMap.alternatizeUncurryFin
        (((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) (β x))
          (fderiv ℝ η x))) =
      -Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge (β x) (extDeriv η x)) := by
    calc
      ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) (β x))
            (fderiv ℝ η x))) =
          ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (fun y => formWedge (β x) (η y)) x) := by
        rw [hconstleft.fderiv]
      _ = -Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
            (formWedge (β x) (extDeriv η x)) := by
        simpa [extDeriv] using
          congrArg (fun f => f x)
            (extDeriv_formWedge_const_left_one (a := β x) (β := η) hη)
  rw [hleft, hright]
  simp [sub_eq_add_neg, add_comm]

private theorem extDeriv_formWedge_one_eq_of_closed_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {β : E → E [⋀^Fin 1]→L[ℝ] ℂ} {η : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) (hη : ContDiff ℝ ((⊤ : ℕ∞)) η)
    (hη_closed : extDeriv η = 0) :
    extDeriv (fun x => formWedge (β x) (η x)) =
      fun x => Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge (extDeriv β x) (η x)) := by
  funext x
  rw [extDeriv_formWedge_one_left hβ hη]
  have hηx : extDeriv η x = 0 := by
    simpa using congrArg (fun f => f x) hη_closed
  simp [hηx]

/-! ### Private helper block C: vanishing of the pulled-back top wedge -/

private noncomputable def oneFormOfComplexCoordCLM {q : ℕ}
    (L : ComplexCoord q →L[ℝ] ℂ) :
    ComplexCoord q [⋀^Fin 1]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (ComplexCoord q) ℂ (0 : Fin 1)) L

private noncomputable def oneFormOfComplexCoordCLMLinear {q : ℕ} :
    (ComplexCoord q →L[ℝ] ℂ) →L[ℝ] ComplexCoord q [⋀^Fin 1]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ComplexCoord q) (F := ℂ) (ι := Fin 1) (0 : Fin 1)).toContinuousLinearMap

private noncomputable def ambientAlphaCLMLinear {q : ℕ} :
    ComplexCoord q →L[ℝ] (ComplexCoord q →L[ℝ] ℂ) :=
  ((2 * Real.pi * Complex.I)⁻¹ : ℂ) •
    ∑ r, ContinuousLinearMap.smulRight
      ((↑Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (R := ℝ) r))
      (ContinuousLinearMap.proj (R := ℝ) r)

private noncomputable def ambientAlphaForm {q : ℕ} :
    ComplexCoord q → ComplexCoord q [⋀^Fin 1]→L[ℝ] ℂ :=
  fun z => oneFormOfComplexCoordCLMLinear (q := q) (ambientAlphaCLMLinear (q := q) z)

private theorem ambientAlpha_pullback {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (p : PhaseSlice q) :
    alphaForm ψ p =
      (ambientAlphaForm (q := q) (ψ p)).compContinuousLinearMap (fderiv ℝ ψ p) := by
  have hcoord :
      ∀ r, fderiv ℝ (fun x => ψ x r) p =
        (ContinuousLinearMap.proj (R := ℝ) r).comp (fderiv ℝ ψ p) := by
    have hψ_p : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
      ((hψ_smooth.differentiable (by simp)) p).hasFDerivAt
    intro r
    exact (hasFDerivAt_pi'.mp hψ_p) r |>.fderiv
  ext w
  change alphaCLM ψ p (w 0) =
    ambientAlphaCLMLinear (q := q) (ψ p) (fderiv ℝ ψ p (w 0))
  simp [alphaCLM, ambientAlphaCLMLinear, hcoord, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

private theorem extDeriv_alpha_pullback {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (p : PhaseSlice q) :
    extDeriv (alphaForm ψ) p =
      (extDeriv (ambientAlphaForm (q := q)) (ψ p)).compContinuousLinearMap (fderiv ℝ ψ p) := by
  have hpull :
      alphaForm ψ = fun x =>
        (ambientAlphaForm (q := q) (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) := by
    funext x
    exact ambientAlpha_pullback hψ_smooth x
  rw [hpull]
  have hambient_diff : DifferentiableAt ℝ (ambientAlphaForm (q := q)) (ψ p) := by
    simpa [ambientAlphaForm] using
      ((oneFormOfComplexCoordCLMLinear (q := q)).differentiableAt.comp (ψ p)
        (ambientAlphaCLMLinear (q := q)).differentiableAt)
  simpa using extDeriv_pullback (ω := ambientAlphaForm (q := q)) (f := ψ)
    hambient_diff hψ_smooth.contDiffAt (by
      have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
      simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))

private noncomputable def complexCoordReCLM {q : ℕ} (j : Fin q) :
    ComplexCoord q →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj j)

private noncomputable def complexCoordImCLM {q : ℕ} (j : Fin q) :
    ComplexCoord q →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj j)

private noncomputable def complexCoordNormSqDerivCLM {q : ℕ} (z : ComplexCoord q) :
    ComplexCoord q →L[ℝ] ℝ :=
  Finset.sum Finset.univ fun j =>
    (2 * Complex.re (z j)) • complexCoordReCLM j +
      (2 * Complex.im (z j)) • complexCoordImCLM j

private theorem hasFDerivAt_complexCoordNormSq {q : ℕ} (z : ComplexCoord q) :
    HasFDerivAt complexCoordNormSq (complexCoordNormSqDerivCLM z) z := by
  unfold complexCoordNormSq complexCoordNormSqDerivCLM
  refine HasFDerivAt.fun_sum ?_
  intro j _
  have hre :
      HasFDerivAt (fun w : ComplexCoord q => Complex.re (w j))
        (complexCoordReCLM j) z := by
    simpa [complexCoordReCLM] using (complexCoordReCLM j).hasFDerivAt (x := z)
  have him :
      HasFDerivAt (fun w : ComplexCoord q => Complex.im (w j))
        (complexCoordImCLM j) z := by
    simpa [complexCoordImCLM] using (complexCoordImCLM j).hasFDerivAt (x := z)
  have hre_sq :
      HasFDerivAt (fun w : ComplexCoord q => Complex.re (w j) ^ 2)
        ((2 * Complex.re (z j)) • complexCoordReCLM j) z := by
    simpa [sq, two_mul, add_smul, complexCoordReCLM, mul_add,
      add_comm, add_left_comm, add_assoc] using hre.mul hre
  have him_sq :
      HasFDerivAt (fun w : ComplexCoord q => Complex.im (w j) ^ 2)
        ((2 * Complex.im (z j)) • complexCoordImCLM j) z := by
    simpa [sq, two_mul, add_smul, complexCoordImCLM, mul_add,
      add_comm, add_left_comm, add_assoc] using him.mul him
  simpa [Complex.normSq_apply, sq] using hre_sq.add him_sq

private theorem complexCoordNormSqDerivCLM_apply_self {q : ℕ} (z : ComplexCoord q) :
    complexCoordNormSqDerivCLM z z = 2 * complexCoordNormSq z := by
  unfold complexCoordNormSqDerivCLM complexCoordNormSq
  simp [complexCoordReCLM, complexCoordImCLM, Complex.normSq_apply,
    add_mul, Finset.mul_sum, mul_comm, mul_assoc]

private theorem fderiv_interleavedBasis_not_linearIndependent_of_normSq_one
    {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hq : 0 < q)
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1)
    (p : PhaseSlice q) :
    ¬ LinearIndependent ℝ (fun i : Fin (2 * q) => fderiv ℝ ψ p (interleavedBasis q i)) := by
  let T : ComplexCoord q →L[ℝ] ℝ := complexCoordNormSqDerivCLM (ψ p)
  have hcomp_zero : T.comp (fderiv ℝ ψ p) = 0 := by
    have hψ_p : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
      ((hψ_smooth.differentiable (by simp)) p).hasFDerivAt
    have hnorm :
        HasFDerivAt (fun x : PhaseSlice q => complexCoordNormSq (ψ x))
          (T.comp (fderiv ℝ ψ p)) p := by
      simpa [T] using (hasFDerivAt_complexCoordNormSq (ψ p)).comp p hψ_p
    have hconst :
        HasFDerivAt (fun x : PhaseSlice q => complexCoordNormSq (ψ x))
          (0 : PhaseSlice q →L[ℝ] ℝ) p := by
      have hfun : (fun x : PhaseSlice q => complexCoordNormSq (ψ x)) = fun _ => (1 : ℝ) := by
        funext x
        exact hψ_normSq x
      simpa [hfun] using (hasFDerivAt_const p (c := (1 : ℝ)))
    exact hnorm.unique hconst
  have hT_nonzero : T ≠ 0 := by
    intro hT
    have hz0 : T (ψ p) = 0 := by
      simpa using congrArg (fun L : ComplexCoord q →L[ℝ] ℝ => L (ψ p)) hT
    have hEval : T (ψ p) = 2 := by
      calc
        T (ψ p) = 2 * complexCoordNormSq (ψ p) := by
          simpa [T] using complexCoordNormSqDerivCLM_apply_self (ψ p)
        _ = 2 := by
          rw [hψ_normSq p]
          ring
    linarith
  have hker_finrank : Module.finrank ℝ ↥T.ker = 2 * q - 1 := by
    have hker_add_one :
        Module.finrank ℝ ↥T.ker + 1 = Module.finrank ℝ (ComplexCoord q) := by
      have hT_nonzero' : (T.toLinearMap : ComplexCoord q →ₗ[ℝ] ℝ) ≠ 0 := by
        intro hzero
        apply hT_nonzero
        ext z
        exact congrArg (fun L : ComplexCoord q →ₗ[ℝ] ℝ => L z) hzero
      simpa using Module.Dual.finrank_ker_add_one_of_ne_zero
        (f := (T.toLinearMap : ComplexCoord q →ₗ[ℝ] ℝ)) hT_nonzero'
    have hfin : Module.finrank ℝ (ComplexCoord q) = 2 * q := by
      simpa [ComplexCoord] using (finrank_real_of_complex (ComplexCoord q))
    omega
  let vK : Fin (2 * q) → ↥T.ker := fun i =>
    ⟨fderiv ℝ ψ p (interleavedBasis q i), by
      change T (fderiv ℝ ψ p (interleavedBasis q i)) = 0
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun L : PhaseSlice q →L[ℝ] ℝ => L (interleavedBasis q i)) hcomp_zero⟩
  have hnotK : ¬ LinearIndependent ℝ vK := by
    intro hlin
    have hcard := hlin.fintype_card_le_finrank
    have hcard' : 2 * q ≤ 2 * q - 1 := by
      simpa [hker_finrank] using hcard
    have hlt : 2 * q - 1 < 2 * q := by
      omega
    exact (not_le_of_gt hlt) hcard'
  intro hlin
  have hlinK : LinearIndependent ℝ vK := by
    refine LinearIndependent.of_comp T.ker.subtype ?_
    simpa [vK] using hlin
  exact hnotK hlinK

private theorem topFormCoeff_formPowTwo_extDeriv_alpha_eq_zero_of_normSq_one
    {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hq : 0 < q)
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1)
    (p : PhaseSlice q) :
    topFormCoeff (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) p = 0 := by
  have hnot_lin :=
    fderiv_interleavedBasis_not_linearIndependent_of_normSq_one hq hψ_smooth hψ_normSq p
  change formPowTwo (extDeriv (alphaForm ψ) p) q (interleavedBasis q) = 0
  rw [extDeriv_alpha_pullback hψ_smooth p, formPowTwo_compContinuousLinearMap]
  change formPowTwo (extDeriv (ambientAlphaForm (q := q)) (ψ p)) q
      (fun i => fderiv ℝ ψ p (interleavedBasis q i)) = 0
  exact AlternatingMap.map_linearDependent
    ((formPowTwo (extDeriv (ambientAlphaForm (q := q)) (ψ p)) q).toAlternatingMap)
    _ hnot_lin

private theorem integral_formPowTwo_extDeriv_alpha_eq_zero_of_normSq_one
    {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hq : 0 < q)
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1) :
    integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) = 0 := by
  unfold integralPhaseCubeTopForm
  simp [topFormCoeff_formPowTwo_extDeriv_alpha_eq_zero_of_normSq_one hq hψ_smooth hψ_normSq]

private theorem extDeriv_stdSymplectic_eq_zero {q : ℕ} :
    extDeriv (stdSymplecticForm q) = 0 := by
  rw [← extDeriv_liouville_eq_stdSymplectic]
  simpa using
    (extDeriv_extDeriv (liouvilleForm_contDiff (q := q)) (by
      have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
      simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))

private theorem extDeriv_const_form {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ω : E [⋀^Fin n]→L[ℝ] ℂ) :
    extDeriv (fun _ : E => ω) = 0 := by
  funext x
  rw [extDeriv]
  have hf : fderiv ℝ (fun _ : E => ω) x = 0 := by
    exact fderiv_const_apply (c := ω)
  rw [hf]
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

private theorem extDeriv_formPowTwo_stdSymplectic_eq_zero {q : ℕ} (k : ℕ) :
    extDeriv (fun p : PhaseSlice q => formPowTwo (stdSymplecticForm q p) k) = 0 := by
  simpa [stdSymplecticForm] using
    (extDeriv_const_form
      (E := PhaseSlice q) (n := 2 * k) (ω := formPowTwo (stdSymplecticForm q 0) k))

private theorem extDeriv_extDeriv_alpha_eq_zero {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) :
    extDeriv (fun p => extDeriv (alphaForm ψ) p) = 0 := by
  simpa using
    (extDeriv_extDeriv (alphaForm_contDiff hψ_smooth) (by
      have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
      simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))

private theorem false_of_integral_eq_stdSymplectic_pow
    {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hq : 0 < q)
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1)
    (hEq :
      integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) =
        integralPhaseCubeTopForm (stdSymplecticTopPow q)) :
    False := by
  have hzero :=
    integral_formPowTwo_extDeriv_alpha_eq_zero_of_normSq_one hq hψ_smooth hψ_normSq
  have hstd := integralPhaseCubeTopForm_stdSymplectic_pow q
  have hfac : (q.factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero q)
  have hcontr : (q.factorial : ℂ) = 0 := by
    calc
      (q.factorial : ℂ) = integralPhaseCubeTopForm (stdSymplecticTopPow q) := by
        symm
        exact hstd
      _ = integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) := by
        symm
        exact hEq
      _ = 0 := hzero
  exact hfac hcontr

/-! ### Private helper block C: top-form extensionality -/

private noncomputable def sumIndexToFin (q : ℕ) : Fin q ⊕ Fin q → Fin (2 * q)
  | Sum.inl j => ⟨2 * j.1, by omega⟩
  | Sum.inr j => ⟨2 * j.1 + 1, by omega⟩

private noncomputable def finToSumIndex (q : ℕ) : Fin (2 * q) → Fin q ⊕ Fin q :=
  fun i =>
    if h : Even i.1 then
      Sum.inl ⟨i.1 / 2, by omega⟩
    else
      Sum.inr ⟨i.1 / 2, by omega⟩

private theorem finToSumIndex_left_inv (q : ℕ) :
    Function.LeftInverse (finToSumIndex q) (sumIndexToFin q) := by
  intro x
  cases x with
  | inl j =>
      simp [sumIndexToFin, finToSumIndex]
  | inr j =>
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [sumIndexToFin, finToSumIndex, hdiv]

private theorem finToSumIndex_right_inv (q : ℕ) :
    Function.RightInverse (finToSumIndex q) (sumIndexToFin q) := by
  intro i
  by_cases h : Even i.1
  · rcases h with ⟨k, hk⟩
    have hdiv : (k + k) / 2 = k := by omega
    apply Fin.ext
    simp [sumIndexToFin, finToSumIndex, hk, hdiv]
    omega
  · rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    apply Fin.ext
    simp [sumIndexToFin, finToSumIndex, hk, hdiv]

private noncomputable def sumIndexEquiv (q : ℕ) : Fin q ⊕ Fin q ≃ Fin (2 * q) where
  toFun := sumIndexToFin q
  invFun := finToSumIndex q
  left_inv := finToSumIndex_left_inv q
  right_inv := finToSumIndex_right_inv q

private noncomputable def phaseBasis (q : ℕ) :
    Module.Basis (Fin (2 * q)) ℝ (PhaseSlice q) :=
  ((Pi.basisFun ℝ (Fin q)).prod (Pi.basisFun ℝ (Fin q))).reindex (sumIndexEquiv q)

private theorem pi_single_eq_ite_val {q : ℕ} (k : ℕ) (hk : k < q) (j : Fin q) :
    ((Pi.single ⟨k, hk⟩ (1 : ℝ) : Fin q → ℝ) j) = if ↑j = k then 1 else 0 := by
  by_cases hj : (j : ℕ) = k
  · have hj' : j = ⟨k, hk⟩ := Fin.ext hj
    subst hj'
    simp
  · have hj' : j ≠ ⟨k, hk⟩ := by
      intro hEq
      exact hj (congrArg Fin.val hEq)
    simp [Pi.single, hj, hj']

private theorem phaseBasis_apply (q : ℕ) (i : Fin (2 * q)) :
    phaseBasis q i = interleavedBasis q i := by
  by_cases h : Even i.1
  · rcases h with ⟨k, hk⟩
    have hdiv : (k + k) / 2 = k := by omega
    ext j <;>
      simp [phaseBasis, Module.Basis.reindex_apply, sumIndexEquiv, finToSumIndex,
        interleavedBasis, Module.Basis.prod_apply, hk, hdiv, pi_single_eq_ite_val]
  · rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    ext j <;>
      simp [phaseBasis, Module.Basis.reindex_apply, sumIndexEquiv, finToSumIndex,
        interleavedBasis, Module.Basis.prod_apply, hk, hdiv, pi_single_eq_ite_val]

private theorem topForm_eq_of_coeff_eq {q : ℕ}
    {ω η : PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ}
    (hcoeff : ω (interleavedBasis q) = η (interleavedBasis q)) :
    ω = η := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  let b := phaseBasis q
  have hb : (b : Fin (2 * q) → PhaseSlice q) = interleavedBasis q := by
    funext i
    exact phaseBasis_apply q i
  apply Module.Basis.ext_alternating b
  intro v hv
  have hvb : Function.Bijective v := Finite.injective_iff_bijective.mp hv
  let σ : Equiv.Perm (Fin (2 * q)) := Equiv.ofBijective v hvb
  have hω := ω.toAlternatingMap.map_perm (b : Fin (2 * q) → PhaseSlice q) σ
  have hη := η.toAlternatingMap.map_perm (b : Fin (2 * q) → PhaseSlice q) σ
  have hbase :
      ω.toAlternatingMap (b : Fin (2 * q) → PhaseSlice q) =
        η.toAlternatingMap (b : Fin (2 * q) → PhaseSlice q) := by
    simpa [hb] using hcoeff
  calc
    ω.toAlternatingMap (fun i => b (v i)) = Equiv.Perm.sign σ • ω.toAlternatingMap b := by
      simpa [σ] using hω
    _ = Equiv.Perm.sign σ • η.toAlternatingMap b := by rw [hbase]
    _ = η.toAlternatingMap (fun i => b (v i)) := by
      simpa [σ] using hη.symm

private noncomputable def castPhaseDegree {q n m : ℕ} (h : n = m)
    (ω : PhaseSlice q → PhaseSlice q [⋀^Fin n]→L[ℝ] ℂ) :
    PhaseSlice q → PhaseSlice q [⋀^Fin m]→L[ℝ] ℂ :=
  fun p => Eq.mp (by cases h; rfl) (ω p)

private theorem castPhaseDegree_contDiff {q n m : ℕ}
    {ω : PhaseSlice q → PhaseSlice q [⋀^Fin n]→L[ℝ] ℂ} (h : n = m)
    (hω : ContDiff ℝ ((⊤ : ℕ∞)) ω) :
    ContDiff ℝ ((⊤ : ℕ∞)) (castPhaseDegree h ω) := by
  cases h
  simpa [castPhaseDegree] using hω

private theorem castPhaseDegree_periodic {q n m : ℕ}
    {ω : PhaseSlice q → PhaseSlice q [⋀^Fin n]→L[ℝ] ℂ} (h : n = m)
    (hω : IsZPhasePeriodicForm ω) :
    IsZPhasePeriodicForm (castPhaseDegree h ω) := by
  cases h
  simpa [castPhaseDegree] using hω

private theorem extDeriv_castPhaseDegree {q n m : ℕ}
    {ω : PhaseSlice q → PhaseSlice q [⋀^Fin n]→L[ℝ] ℂ} (h : n = m) :
    extDeriv (castPhaseDegree h ω) =
      castPhaseDegree (by cases h; simp) (extDeriv ω) := by
  cases h
  rfl

private theorem extDeriv_castPhaseDegree_formWedge_one_eq_of_closed_right {q n m : ℕ}
    (hdeg : 1 + n = m)
    {β : PhaseSlice q → PhaseSlice q [⋀^Fin 1]→L[ℝ] ℂ}
    {η : PhaseSlice q → PhaseSlice q [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) (hη : ContDiff ℝ ((⊤ : ℕ∞)) η)
    (hη_closed : extDeriv η = 0) :
    extDeriv (castPhaseDegree hdeg (fun p => formWedge (β p) (η p))) =
      castPhaseDegree (by omega) (fun p => formWedge (extDeriv β p) (η p)) := by
  cases hdeg
  rw [extDeriv_castPhaseDegree (h := rfl)]
  simpa using
    congrArg
      (castPhaseDegree (q := q) (by omega))
      (extDeriv_formWedge_one_eq_of_closed_right hβ hη hη_closed)

private theorem extDeriv_alpha_periodic {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hψ_period : IsTwistedPeriodic ψ)
    (hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1) :
    IsZPhasePeriodicForm (fun p => extDeriv (alphaForm ψ) p) := by
  have hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ) := betaForm_contDiff hψ_smooth
  have hβ_periodic : IsZPhasePeriodicForm (betaForm ψ) :=
    betaForm_periodic hψ_smooth hψ_period hψ_normSq
  have hdβ_periodic : IsZPhasePeriodicForm (fun p => extDeriv (betaForm ψ) p) :=
    extDeriv_periodic hβ_smooth hβ_periodic
  have hsplit := extDeriv_alpha_eq_stdSymplectic_add_extDeriv_beta (ψ := ψ) hψ_smooth
  intro n m p
  calc
    extDeriv (alphaForm ψ) (phaseShift n m p) =
        stdSymplecticForm q (phaseShift n m p) +
          extDeriv (betaForm ψ) (phaseShift n m p) := by
      simpa using congrArg (fun f => f (phaseShift n m p)) hsplit
    _ = stdSymplecticForm q p + extDeriv (betaForm ψ) p := by
      rw [stdSymplecticForm_periodic (q := q) n m p]
      simpa using congrArg (fun z => stdSymplecticForm q p + z) (hdβ_periodic n m p)
    _ = extDeriv (alphaForm ψ) p := by
      simpa using (congrArg (fun f => f p) hsplit).symm

private theorem transgressionSummand_deg {q : ℕ} (k : Fin q) :
    1 + (2 * (k : ℕ) + 2 * (q - 1 - (k : ℕ))) = 2 * q - 1 := by
  have hk : (k : ℕ) < q := k.isLt
  omega

private theorem transgressionInner_deg {q : ℕ} (k : Fin q) :
    2 * (k : ℕ) + 2 * (q - 1 - (k : ℕ)) = 2 * q - 2 := by
  have hk : (k : ℕ) < q := k.isLt
  omega

private noncomputable def transgressionInnerRaw {q : ℕ}
    (ψ : PhaseSlice q → ComplexCoord q) (k : Fin q) :
    PhaseSlice q → PhaseSlice q [⋀^Fin (2 * (k : ℕ) + 2 * (q - 1 - (k : ℕ)))]→L[ℝ] ℂ :=
  fun p =>
    formWedge
      (formPowTwo (extDeriv (alphaForm ψ) p) (k : ℕ))
      (formPowTwo (stdSymplecticForm q p) (q - 1 - (k : ℕ)))

private noncomputable def transgressionInner {q : ℕ}
    (ψ : PhaseSlice q → ComplexCoord q) (k : Fin q) :
    PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q - 2)]→L[ℝ] ℂ :=
  castPhaseDegree (q := q) (transgressionInner_deg k) (transgressionInnerRaw ψ k)

private noncomputable def transgressionSummand {q : ℕ}
    (ψ : PhaseSlice q → ComplexCoord q) (k : Fin q) :
    PhaseOneLessTopForm q :=
  castPhaseDegree (q := q) (transgressionSummand_deg k) fun p =>
    formWedge (betaForm ψ p)
      (formWedge
        (formPowTwo (extDeriv (alphaForm ψ) p) (k : ℕ))
        (formPowTwo (stdSymplecticForm q p) (q - 1 - (k : ℕ))))

private theorem extDeriv_transgressionSummand_eq_of_inner_closed {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q} (k : Fin q)
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hinner_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (transgressionInnerRaw ψ k))
    (hinner_closed : extDeriv (transgressionInnerRaw ψ k) = 0) :
    extDeriv (transgressionSummand ψ k) =
      castPhaseDegree
        (by
          have hk : 0 < q := lt_of_le_of_lt (Nat.zero_le _) k.isLt
          omega)
        (fun p => formWedge (extDeriv (betaForm ψ) p) (transgressionInnerRaw ψ k p)) := by
  unfold transgressionSummand
  simpa [transgressionInnerRaw] using
    extDeriv_castPhaseDegree_formWedge_one_eq_of_closed_right
      (hdeg := transgressionSummand_deg k) hβ_smooth hinner_smooth hinner_closed

private theorem transgressionInnerRaw_contDiff {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q} (k : Fin q)
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p)) :
    ContDiff ℝ ((⊤ : ℕ∞)) (transgressionInnerRaw ψ k) := by
  unfold transgressionInnerRaw
  refine ContDiff.formWedge ?_ ?_
  · simpa using ContDiff.formPowTwo hα_smooth (k : ℕ)
  · simpa using
      ContDiff.formPowTwo (stdSymplecticForm_contDiff (q := q)) (q - 1 - (k : ℕ))

private theorem transgressionInner_contDiff {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q} (k : Fin q)
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p)) :
    ContDiff ℝ ((⊤ : ℕ∞)) (transgressionInner ψ k) := by
  unfold transgressionInner
  exact castPhaseDegree_contDiff _ (transgressionInnerRaw_contDiff k hα_smooth)

private theorem transgressionSummand_contDiff {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q} (k : Fin q)
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p)) :
    ContDiff ℝ ((⊤ : ℕ∞)) (transgressionSummand ψ k) := by
  unfold transgressionSummand
  apply castPhaseDegree_contDiff
  refine ContDiff.formWedge hβ_smooth ?_
  refine ContDiff.formWedge ?_ ?_
  · simpa using ContDiff.formPowTwo hα_smooth (k : ℕ)
  · simpa using
      ContDiff.formPowTwo (stdSymplecticForm_contDiff (q := q)) (q - 1 - (k : ℕ))

private theorem transgressionSummand_periodic {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q} (k : Fin q)
    (hβ_periodic : IsZPhasePeriodicForm (betaForm ψ))
    (hα_periodic : IsZPhasePeriodicForm (fun p => extDeriv (alphaForm ψ) p)) :
    IsZPhasePeriodicForm (transgressionSummand ψ k) := by
  unfold transgressionSummand
  apply castPhaseDegree_periodic
  refine IsZPhasePeriodicForm.formWedge hβ_periodic ?_
  refine IsZPhasePeriodicForm.formWedge ?_ ?_
  · simpa using IsZPhasePeriodicForm.formPowTwo hα_periodic (k : ℕ)
  · simpa using
      IsZPhasePeriodicForm.formPowTwo (stdSymplecticForm_periodic (q := q))
        (q - 1 - (k : ℕ))

private noncomputable def transgressionForm {q : ℕ}
    (ψ : PhaseSlice q → ComplexCoord q) : PhaseOneLessTopForm q :=
  fun p => ∑ k : Fin q, transgressionSummand ψ k p

private theorem transgressionForm_contDiff {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p)) :
    ContDiff ℝ ((⊤ : ℕ∞)) (transgressionForm ψ) := by
  unfold transgressionForm
  simpa using
    (ContDiff.sum (s := Finset.univ) (f := fun k : Fin q => transgressionSummand ψ k)
      (fun k _ => transgressionSummand_contDiff k hβ_smooth hα_smooth))

private theorem transgressionForm_periodic {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_periodic : IsZPhasePeriodicForm (betaForm ψ))
    (hα_periodic : IsZPhasePeriodicForm (fun p => extDeriv (alphaForm ψ) p)) :
    IsZPhasePeriodicForm (transgressionForm ψ) := by
  intro n m p
  unfold transgressionForm
  refine Finset.sum_congr rfl ?_
  intro k hk
  exact transgressionSummand_periodic k hβ_periodic hα_periodic n m p

private theorem integral_extDeriv_transgression_eq_zero {q : ℕ}
    (hq : 0 < q) {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hβ_periodic : IsZPhasePeriodicForm (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p))
    (hα_periodic : IsZPhasePeriodicForm (fun p => extDeriv (alphaForm ψ) p)) :
    integralPhaseCubeTopForm
      (Eq.mp (by dsimp [PhaseTopForm]; rw [Nat.sub_add_cancel]; omega)
        (extDeriv (transgressionForm ψ))) = 0 := by
  have htrans_smooth : ContDiff ℝ 1 (transgressionForm ψ) :=
    (transgressionForm_contDiff hβ_smooth hα_smooth).of_le (by simp)
  exact integralPhaseCubeTopForm_extDeriv_eq_zero_of_periodic hq (transgressionForm ψ)
    htrans_smooth (transgressionForm_periodic hβ_periodic hα_periodic)

private noncomputable def transgressionTopForm {q : ℕ}
    (hq : 0 < q) (ψ : PhaseSlice q → ComplexCoord q) : PhaseTopForm q :=
  Eq.mp (by dsimp [PhaseTopForm]; rw [Nat.sub_add_cancel]; omega)
    (extDeriv (transgressionForm ψ))

private theorem transgressionTopForm_integral_eq_zero {q : ℕ}
    (hq : 0 < q) {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hβ_periodic : IsZPhasePeriodicForm (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p))
    (hα_periodic : IsZPhasePeriodicForm (fun p => extDeriv (alphaForm ψ) p)) :
    integralPhaseCubeTopForm (transgressionTopForm hq ψ) = 0 := by
  simpa [transgressionTopForm] using
    integral_extDeriv_transgression_eq_zero hq hβ_smooth hβ_periodic hα_smooth hα_periodic

private theorem extDeriv_transgressionForm_eq_sum {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p)) :
    extDeriv (transgressionForm ψ) =
      fun x => ∑ k : Fin q, extDeriv (transgressionSummand ψ k) x := by
  funext x
  classical
  have hsum :
      extDeriv (fun p => ∑ k : Fin q, transgressionSummand ψ k p) x =
        ∑ k : Fin q, extDeriv (transgressionSummand ψ k) x := by
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin q))) ?_ ?_
    · unfold extDeriv
      ext w
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      simp
    · intro a s ha hs
      have hdiff_a : DifferentiableAt ℝ (transgressionSummand ψ a) x :=
        ((transgressionSummand_contDiff a hβ_smooth hα_smooth).differentiable (by simp)) x
      have hsum_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => ∑ k ∈ s, transgressionSummand ψ k p) := by
        simpa using
          (ContDiff.sum (s := s) (f := fun k : Fin q => transgressionSummand ψ k)
            (fun k _ => transgressionSummand_contDiff k hβ_smooth hα_smooth))
      have hdiff_s : DifferentiableAt ℝ (fun p => ∑ k ∈ s, transgressionSummand ψ k p) x :=
        (hsum_smooth.differentiable (by simp)) x
      have hfun :
          (fun p => ∑ k ∈ insert a s, transgressionSummand ψ k p) =
            fun p => transgressionSummand ψ a p + ∑ k ∈ s, transgressionSummand ψ k p := by
        funext p
        simp [Finset.sum_insert, ha]
      rw [hfun, extDeriv_fun_add hdiff_a hdiff_s, hs]
      simp [Finset.sum_insert, ha]
  simpa [transgressionForm] using hsum

private theorem extDeriv_transgressionForm_eq_sum_of_inner_closed {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p))
    (hinner_closed : ∀ k : Fin q, extDeriv (transgressionInnerRaw ψ k) = 0) :
    extDeriv (transgressionForm ψ) =
      fun x => ∑ k : Fin q,
        castPhaseDegree
          (by
            have hk : 0 < q := lt_of_le_of_lt (Nat.zero_le _) k.isLt
            omega)
          (fun p => formWedge (extDeriv (betaForm ψ) p) (transgressionInnerRaw ψ k p)) x := by
  funext x
  rw [extDeriv_transgressionForm_eq_sum hβ_smooth hα_smooth]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simpa using
    congrArg (fun f => f x)
      (extDeriv_transgressionSummand_eq_of_inner_closed k hβ_smooth
        (transgressionInnerRaw_contDiff k hα_smooth) (hinner_closed k))

private theorem transgressionTopForm_eval_eq_sum {q : ℕ} (hq : 0 < q)
    {ψ : PhaseSlice q → ComplexCoord q}
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p))
    (x : PhaseSlice q) (v : Fin (2 * q) → PhaseSlice q) :
    (transgressionTopForm hq ψ x) v =
      (∑ k, extDeriv (transgressionSummand ψ k) x)
        (fun i => v (Fin.cast (by omega) i)) := by
  have hdeg : 2 * q - 1 + 1 = 2 * q := by omega
  unfold transgressionTopForm
  have hcastval :
      (Eq.mp
        (show (PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q - 1 + 1)]→L[ℝ] ℂ) =
            (PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ) by
          simp [hdeg])
        (extDeriv (transgressionForm ψ)) x) v =
      (Eq.mp
        (show PhaseSlice q [⋀^Fin (2 * q - 1 + 1)]→L[ℝ] ℂ =
            PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ by
          simp [hdeg])
        (extDeriv (transgressionForm ψ) x)) v := by
    simpa using congrArg
      (fun ω : PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ => ω v)
      (cast_form_fun_apply (X := PhaseSlice q) (E := PhaseSlice q) (h := hdeg)
        (ω := extDeriv (transgressionForm ψ)) x)
  rw [hcastval]
  rw [cast_form_apply (h := hdeg)]
  rw [extDeriv_transgressionForm_eq_sum hβ_smooth hα_smooth]

private theorem extDeriv_ambientAlphaForm_const {q : ℕ} :
    extDeriv (ambientAlphaForm (q := q)) = fun _ => extDeriv (ambientAlphaForm (q := q)) 0 := by
  funext z
  have hfd : fderiv ℝ (ambientAlphaForm (q := q)) z = fderiv ℝ (ambientAlphaForm (q := q)) 0 := by
    have hz : HasFDerivAt (ambientAlphaForm (q := q))
        ((oneFormOfComplexCoordCLMLinear (q := q)).comp (ambientAlphaCLMLinear (q := q))) z := by
      simpa [ambientAlphaForm] using
        ((oneFormOfComplexCoordCLMLinear (q := q)).hasFDerivAt.comp z
          (ambientAlphaCLMLinear (q := q)).hasFDerivAt)
    have h0 : HasFDerivAt (ambientAlphaForm (q := q))
        ((oneFormOfComplexCoordCLMLinear (q := q)).comp (ambientAlphaCLMLinear (q := q))) 0 := by
      simpa [ambientAlphaForm] using
        ((oneFormOfComplexCoordCLMLinear (q := q)).hasFDerivAt.comp (0 : ComplexCoord q)
          (ambientAlphaCLMLinear (q := q)).hasFDerivAt)
    rw [hz.fderiv, h0.fderiv]
  rw [extDeriv, extDeriv, hfd]

private theorem extDeriv_formPowTwo_extDeriv_alpha_eq_zero {q : ℕ}
    {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (k : ℕ) :
    extDeriv (fun p : PhaseSlice q => formPowTwo (extDeriv (alphaForm ψ) p) k) = 0 := by
  let Ω : ComplexCoord q → ComplexCoord q [⋀^Fin (2 * k)]→L[ℝ] ℂ :=
    fun z => formPowTwo (extDeriv (ambientAlphaForm (q := q)) z) k
  have hpull :
      (fun p : PhaseSlice q => formPowTwo (extDeriv (alphaForm ψ) p) k) =
        fun p => (Ω (ψ p)).compContinuousLinearMap (fderiv ℝ ψ p) := by
    funext p
    have hAconst :
        extDeriv (ambientAlphaForm (q := q)) (ψ p) = extDeriv (ambientAlphaForm (q := q)) 0 := by
      simpa using congrArg (fun f => f (ψ p)) (extDeriv_ambientAlphaForm_const (q := q))
    calc
      formPowTwo (extDeriv (alphaForm ψ) p) k =
          formPowTwo ((extDeriv (ambientAlphaForm (q := q)) (ψ p)).compContinuousLinearMap
            (fderiv ℝ ψ p)) k := by
        rw [extDeriv_alpha_pullback hψ_smooth p]
      _ = (formPowTwo (extDeriv (ambientAlphaForm (q := q)) (ψ p)) k).compContinuousLinearMap
          (fderiv ℝ ψ p) := by
        rw [formPowTwo_compContinuousLinearMap]
      _ = (formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) k).compContinuousLinearMap
          (fderiv ℝ ψ p) := by
        rw [congrArg (fun ω => formPowTwo ω k) hAconst]
      _ = (Ω (ψ p)).compContinuousLinearMap (fderiv ℝ ψ p) := by
        change
          (formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) k).compContinuousLinearMap
              (fderiv ℝ ψ p) =
            (formPowTwo (extDeriv (ambientAlphaForm (q := q)) (ψ p)) k).compContinuousLinearMap
              (fderiv ℝ ψ p)
        rw [congrArg (fun ω => formPowTwo ω k) hAconst]
  rw [hpull]
  have hΩconst : Ω = fun _ => formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) k := by
    funext z
    simpa [Ω] using
      congrArg (fun ω => formPowTwo ω k)
        (congrArg (fun f => f z) (extDeriv_ambientAlphaForm_const (q := q)))
  have hΩclosed : extDeriv Ω = 0 := by
    rw [hΩconst]
    simpa using
      (extDeriv_const_form
        (E := ComplexCoord q) (n := 2 * k)
        (ω := formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) k))
  funext x
  have hΩdiff : DifferentiableAt ℝ Ω (ψ x) := by
    rw [hΩconst]
    simp
  rw [extDeriv_pullback (ω := Ω) (f := ψ) hΩdiff hψ_smooth.contDiffAt (by
    have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
    simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))]
  have hΩx : extDeriv Ω (ψ x) = 0 := by
    simpa using congrArg (fun f => f (ψ x)) hΩclosed
  rw [hΩx]
  ext w
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

private theorem transgressionInnerRaw_closed {q : ℕ} {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ) (k : Fin q) :
    extDeriv (transgressionInnerRaw ψ k) = 0 := by
  let m := q - 1 - (k : ℕ)
  let C : (ComplexCoord q × PhaseSlice q) [⋀^Fin (2 * (k : ℕ))]→L[ℝ] ℂ :=
    (formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) (k : ℕ)).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ (ComplexCoord q) (PhaseSlice q))
  let D : (ComplexCoord q × PhaseSlice q) [⋀^Fin (2 * m)]→L[ℝ] ℂ :=
    (formPowTwo (stdSymplecticForm q 0) m).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ (ComplexCoord q) (PhaseSlice q))
  let Ω : ComplexCoord q × PhaseSlice q →
      (ComplexCoord q × PhaseSlice q) [⋀^Fin (2 * (k : ℕ) + 2 * m)]→L[ℝ] ℂ :=
    fun _ => formWedge C D
  let F : PhaseSlice q → ComplexCoord q × PhaseSlice q := fun p => (ψ p, p)
  have hpull :
      transgressionInnerRaw ψ k = fun p => (Ω (F p)).compContinuousLinearMap (fderiv ℝ F p) := by
    funext p
    have hAconst :
        extDeriv (ambientAlphaForm (q := q)) (ψ p) = extDeriv (ambientAlphaForm (q := q)) 0 := by
      simpa using congrArg (fun f => f (ψ p)) (extDeriv_ambientAlphaForm_const (q := q))
    have hstd :
        formPowTwo (stdSymplecticForm q p) (q - 1 - (k : ℕ)) =
          formPowTwo (stdSymplecticForm q 0) (q - 1 - (k : ℕ)) := by
      simp [stdSymplecticForm]
    let A :=
      ((formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) (k : ℕ)).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ (ComplexCoord q) (PhaseSlice q)))
    let B :=
      ((formPowTwo (stdSymplecticForm q 0) m).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (ComplexCoord q) (PhaseSlice q)))
    calc
      transgressionInnerRaw ψ k p =
          formWedge
            ((formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) (k : ℕ)).compContinuousLinearMap
              (fderiv ℝ ψ p))
            (formPowTwo (stdSymplecticForm q 0) m) := by
        dsimp [transgressionInnerRaw, m]
        rw [extDeriv_alpha_pullback hψ_smooth p]
        rw [formPowTwo_compContinuousLinearMap]
        rw [congrArg (fun ω => formPowTwo ω (k : ℕ)) hAconst]
        rw [hstd]
      _ =
          (formWedge A B).compContinuousLinearMap
            (fderiv ℝ F p) := by
        have hFderiv :
            fderiv ℝ F p = (fderiv ℝ ψ p).prod (1 : PhaseSlice q →L[ℝ] PhaseSlice q) := by
          simpa [F] using
            (hψ_smooth.differentiable (by simp) p).fderiv_prodMk differentiableAt_id
        have hA :
            A.compContinuousLinearMap (fderiv ℝ F p) =
              (formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) (k : ℕ)).compContinuousLinearMap
                (fderiv ℝ ψ p) := by
          rw [hFderiv]
          ext v
          change
            (formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) (k : ℕ))
                (fun i => (((fderiv ℝ ψ p).prod (1 : PhaseSlice q →L[ℝ] PhaseSlice q)) (v i)).1) =
              (formPowTwo (extDeriv (ambientAlphaForm (q := q)) 0) (k : ℕ))
                (fun i => (fderiv ℝ ψ p) (v i))
          simp
        have hB :
            B.compContinuousLinearMap (fderiv ℝ F p) = formPowTwo (stdSymplecticForm q 0) m := by
          rw [hFderiv]
          ext v
          change
            (formPowTwo (stdSymplecticForm q 0) m)
                (fun i => (((fderiv ℝ ψ p).prod (1 : PhaseSlice q →L[ℝ] PhaseSlice q)) (v i)).2) =
              (formPowTwo (stdSymplecticForm q 0) m) v
          simp
        rw [← formWedge_compContinuousLinearMap (fderiv ℝ F p) A B, hA, hB]
      _ = (Ω (F p)).compContinuousLinearMap (fderiv ℝ F p) := by
        rfl
  rw [hpull]
  have hFsmooth : ContDiff ℝ ((⊤ : ℕ∞)) F := by
    simpa [F] using
      (show ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSlice q => (ψ p, p)) from
        ContDiff.prodMk hψ_smooth contDiff_id)
  have hΩclosed : extDeriv Ω = 0 := by
    dsimp [Ω]
    simpa using extDeriv_const_form (E := ComplexCoord q × PhaseSlice q)
      (n := 2 * (k : ℕ) + 2 * m) (ω := formWedge C D)
  funext x
  have hΩdiffx : DifferentiableAt ℝ Ω (F x) := by
    dsimp [Ω]
    simp
  rw [extDeriv_pullback (ω := Ω) (f := F) hΩdiffx hFsmooth.contDiffAt (by
    have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
    simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))]
  have hΩx : extDeriv Ω (F x) = 0 := by
    simpa using congrArg (fun f => f (F x)) hΩclosed
  rw [hΩx]
  ext w
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

private theorem formWedge_two_comm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E [⋀^Fin 2]→L[ℝ] ℂ) :
    formWedge a b = formWedge b a := by
  ext v
  have h1 :
      (formWedge a b) v =
        ∑ (i : Fin 3), ∑ j ≥ i,
          (-1 : ℂ) ^ (i + j : ℕ) * a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
            b (j.removeNth <| i.castSucc.removeNth v) := by
    simpa using formWedge_two_left_apply_eq_ordered_sum (a := a) (b := b) (v := v)
  have h2 :
      (formWedge b a) v =
        ∑ (i : Fin 3), ∑ j ≥ i,
          (-1 : ℂ) ^ (i + j : ℕ) * b (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
            a (j.removeNth <| i.castSucc.removeNth v) := by
    simpa using formWedge_two_left_apply_eq_ordered_sum (a := b) (b := a) (v := v)
  have hIci0 : (Finset.Ici (0 : Fin 3)) = {0, 1, 2} := by
    decide
  have hIci1 : (Finset.Ici (1 : Fin 3)) = {1, 2} := by
    decide
  have hIci2 : (Finset.Ici (2 : Fin 3)) = {2} := by
    decide
  have h23 : Fin.tail (Fin.tail v) = Matrix.vecCons (v 2) fun _ => v 3 := by
    funext i
    fin_cases i <;> rfl
  have h13 : Fin.removeNth 1 (Fin.tail v) = Matrix.vecCons (v 1) fun _ => v 3 := by
    funext i
    fin_cases i <;> rfl
  have h12 : Fin.removeNth 2 (Fin.tail v) = Matrix.vecCons (v 1) fun _ => v 2 := by
    funext i
    fin_cases i <;> rfl
  have h03 : Fin.removeNth 1 (Fin.removeNth 1 v) = Matrix.vecCons (v 0) fun _ => v 3 := by
    funext i
    fin_cases i <;> rfl
  have h02 : Fin.removeNth 2 (Fin.removeNth 1 v) = Matrix.vecCons (v 0) fun _ => v 2 := by
    funext i
    fin_cases i <;> rfl
  have h01 : Fin.removeNth 2 (Fin.removeNth 2 v) = Matrix.vecCons (v 0) fun _ => v 1 := by
    funext i
    fin_cases i <;> rfl
  calc
    (formWedge a b) v =
        ∑ (i : Fin 3), ∑ j ≥ i,
          (-1 : ℂ) ^ (i + j : ℕ) * a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
            b (j.removeNth <| i.castSucc.removeNth v) := h1
    _ =
        ∑ (i : Fin 3), ∑ j ≥ i,
          (-1 : ℂ) ^ (i + j : ℕ) * b (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
            a (j.removeNth <| i.castSucc.removeNth v) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hIci0, hIci1, hIci2]
      simp [Finset.sum_insert, Finset.sum_singleton, h23, h13, h12, h03, h02, h01,
        mul_comm, mul_left_comm]
      ring_nf
    _ = (formWedge b a) v := h2.symm

private theorem alternatization_domDomCongr {ι ι' M N R : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    (e : ι ≃ ι') (m : MultilinearMap R (fun _ : ι => M) N) :
    AlternatingMap.domDomCongr e (MultilinearMap.alternatization m) =
      MultilinearMap.alternatization (m.domDomCongr e) := by
  apply AlternatingMap.coe_injective
  ext v
  change (MultilinearMap.alternatization m) (v ∘ e) =
    (MultilinearMap.alternatization (m.domDomCongr e)) v
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply]
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  rw [Equiv.Perm.sign_permCongr]
  rw [MultilinearMap.domDomCongr_apply, MultilinearMap.domDomCongr_apply]
  simp [Equiv.permCongr]

private theorem domCoprod_smul_left {R M N1 N2 ιa ιb : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [Fintype ιa] [Fintype ιb] [DecidableEq ιa] [DecidableEq ιb]
    (r : R) (a : M [⋀^ιa]→ₗ[R] N1) (b : M [⋀^ιb]→ₗ[R] N2) :
    (r • a).domCoprod b = r • (a.domCoprod b) := by
  rw [← AlternatingMap.domCoprod'_apply, ← AlternatingMap.domCoprod'_apply,
    ← TensorProduct.smul_tmul', LinearMap.map_smul]

private theorem domCoprod_smul_right {R M N1 N2 ιa ιb : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [Fintype ιa] [Fintype ιb] [DecidableEq ιa] [DecidableEq ιb]
    (r : R) (a : M [⋀^ιa]→ₗ[R] N1) (b : M [⋀^ιb]→ₗ[R] N2) :
    a.domCoprod (r • b) = r • (a.domCoprod b) := by
  rw [← AlternatingMap.domCoprod'_apply, ← AlternatingMap.domCoprod'_apply,
    TensorProduct.tmul_smul, LinearMap.map_smul]

private theorem domCoprod_three_smul {R M N1 N2 N3 ιa ιb ιc : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [AddCommGroup N3] [Module R N3]
    [Fintype ιa] [Fintype ιb] [Fintype ιc]
    [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc]
    (r s t : R) (a : M [⋀^ιa]→ₗ[R] N1) (b : M [⋀^ιb]→ₗ[R] N2) (c : M [⋀^ιc]→ₗ[R] N3) :
    (r • a).domCoprod ((s • b).domCoprod (t • c)) =
      (r * s * t) • (a.domCoprod (b.domCoprod c)) := by
  have hinner : ((s • b).domCoprod (t • c)) = (s * t) • (b.domCoprod c) := by
    rw [domCoprod_smul_right, domCoprod_smul_left]
    simp [smul_smul, mul_comm]
  rw [hinner, domCoprod_smul_right, domCoprod_smul_left]
  have hscalar : (s * t) * r = r * s * t := by
    ac_rfl
  simpa [smul_smul] using
    congrArg (fun z : R => z • (a.domCoprod (b.domCoprod c))) hscalar

private theorem domCoprod_three_smul' {R M N1 N2 N3 ιa ιb ιc : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [AddCommGroup N3] [Module R N3]
    [Fintype ιa] [Fintype ιb] [Fintype ιc]
    [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc]
    (r s t : R) (a : M [⋀^ιa]→ₗ[R] N1) (b : M [⋀^ιb]→ₗ[R] N2) (c : M [⋀^ιc]→ₗ[R] N3) :
    ((r • a).domCoprod (s • b)).domCoprod (t • c) =
      (r * s * t) • ((a.domCoprod b).domCoprod c) := by
  have hab : ((r • a).domCoprod (s • b)) = (r * s) • (a.domCoprod b) := by
    rw [domCoprod_smul_left, domCoprod_smul_right]
    simp [smul_smul]
  rw [hab, domCoprod_smul_right, domCoprod_smul_left]
  have hscalar : t * (r * s) = r * s * t := by
    ac_rfl
  simpa [smul_smul] using
    congrArg (fun z : R => z • ((a.domCoprod b).domCoprod c)) hscalar

private theorem multilinear_domCoprod_assoc
    {R M N1 N2 N3 ιa ιb ιc : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N1] [Module R N1] [AddCommMonoid N2] [Module R N2]
    [AddCommMonoid N3] [Module R N3]
    (a : MultilinearMap R (fun _ : ιa => M) N1)
    (b : MultilinearMap R (fun _ : ιb => M) N2)
    (c : MultilinearMap R (fun _ : ιc => M) N3) :
    MultilinearMap.domCoprod a (MultilinearMap.domCoprod b c) =
      (TensorProduct.assoc R N1 N2 N3).compMultilinearMap
        ((MultilinearMap.domCoprod (MultilinearMap.domCoprod a b) c).domDomCongr
          (Equiv.sumAssoc ιa ιb ιc)) := by
  ext v
  simp [MultilinearMap.domCoprod_apply]

private theorem domCoprod_assoc_complex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n l : ℕ}
    (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) (c : E [⋀^Fin l]→L[ℝ] ℂ) :
    (TensorProduct.assoc ℝ ℂ ℂ ℂ).compAlternatingMap
        (AlternatingMap.domDomCongr (Equiv.sumAssoc (Fin m) (Fin n) (Fin l))
          ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domCoprod c.toAlternatingMap)) =
      a.toAlternatingMap.domCoprod (b.toAlternatingMap.domCoprod c.toAlternatingMap) := by
  let r : ℝ := Nat.factorial (Fintype.card (Fin m))
  let s : ℝ := Nat.factorial (Fintype.card (Fin n))
  let t : ℝ := Nat.factorial (Fintype.card (Fin l))
  have hML := multilinear_domCoprod_assoc
    (a := (a.toAlternatingMap : MultilinearMap ℝ (fun _ : Fin m => E) ℂ))
    (b := (b.toAlternatingMap : MultilinearMap ℝ (fun _ : Fin n => E) ℂ))
    (c := (c.toAlternatingMap : MultilinearMap ℝ (fun _ : Fin l => E) ℂ))
  have hAlt := congrArg MultilinearMap.alternatization hML
  rw [MultilinearMap.domCoprod_alternization, MultilinearMap.domCoprod_alternization,
    AlternatingMap.coe_alternatization, AlternatingMap.coe_alternatization,
    AlternatingMap.coe_alternatization, LinearMap.compMultilinearMap_alternatization,
    ← alternatization_domDomCongr, MultilinearMap.domCoprod_alternization,
    AlternatingMap.coe_alternatization, MultilinearMap.domCoprod_alternization,
    AlternatingMap.coe_alternatization, AlternatingMap.coe_alternatization] at hAlt
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ] at hAlt
  have hLeftScaled :
      (TensorProduct.assoc ℝ ℂ ℂ ℂ).compAlternatingMap
          (AlternatingMap.domDomCongr (Equiv.sumAssoc (Fin m) (Fin n) (Fin l))
            (((r • a.toAlternatingMap).domCoprod (s • b.toAlternatingMap)).domCoprod
              (t • c.toAlternatingMap))) =
        (r * s * t) •
          (TensorProduct.assoc ℝ ℂ ℂ ℂ).compAlternatingMap
            (AlternatingMap.domDomCongr (Equiv.sumAssoc (Fin m) (Fin n) (Fin l))
              ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domCoprod
                c.toAlternatingMap)) := by
    simpa [LinearMap.map_smul, smul_smul, mul_assoc] using
      congrArg
        ((TensorProduct.assoc ℝ ℂ ℂ ℂ).compAlternatingMap ∘
          AlternatingMap.domDomCongr (Equiv.sumAssoc (Fin m) (Fin n) (Fin l)))
        (domCoprod_three_smul' (R := ℝ) (r := r) (s := s) (t := t)
          a.toAlternatingMap b.toAlternatingMap c.toAlternatingMap)
  have hRightScaled :
      (r • a.toAlternatingMap).domCoprod
        ((s • b.toAlternatingMap).domCoprod (t • c.toAlternatingMap)) =
        (r * s * t) •
          (a.toAlternatingMap.domCoprod (b.toAlternatingMap.domCoprod c.toAlternatingMap)) := by
    simpa using domCoprod_three_smul (R := ℝ) (r := r) (s := s) (t := t)
      a.toAlternatingMap b.toAlternatingMap c.toAlternatingMap
  dsimp [r, s, t] at hLeftScaled hRightScaled
  rw [hLeftScaled, hRightScaled] at hAlt
  have hfactor :
      (((Nat.factorial (Fintype.card (Fin m)) : ℕ) : ℝ) *
        ((Nat.factorial (Fintype.card (Fin n)) : ℕ) : ℝ) *
        ((Nat.factorial (Fintype.card (Fin l)) : ℕ) : ℝ)) ≠ 0 := by
    positivity
  exact (smul_right_injective _ hfactor) hAlt.symm

private noncomputable def mulLeft3 : TensorProduct ℝ (TensorProduct ℝ ℂ ℂ) ℂ →ₗ[ℝ] ℂ :=
  LinearMap.comp (LinearMap.mul' ℝ ℂ)
    (TensorProduct.map (LinearMap.mul' ℝ ℂ) (LinearMap.id : ℂ →ₗ[ℝ] ℂ))

private noncomputable def mulRight3 : TensorProduct ℝ ℂ (TensorProduct ℝ ℂ ℂ) →ₗ[ℝ] ℂ :=
  LinearMap.comp (LinearMap.mul' ℝ ℂ)
    (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (LinearMap.mul' ℝ ℂ))

private theorem mulLeft3_eq_mulRight3_assoc :
    mulLeft3 = LinearMap.comp mulRight3 (TensorProduct.assoc ℝ ℂ ℂ ℂ).toLinearMap := by
  apply TensorProduct.ext_threefold
  intro x y z
  simp [mulLeft3, mulRight3, mul_assoc]

private theorem domCoprod_compAlternatingMap_left {R M N1 N1' N2 ιa ιb : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N1] [Module R N1] [AddCommGroup N1'] [Module R N1']
    [AddCommGroup N2] [Module R N2]
    [Fintype ιa] [Fintype ιb] [DecidableEq ιa] [DecidableEq ιb]
    (f : N1 →ₗ[R] N1') (a : M [⋀^ιa]→ₗ[R] N1) (b : M [⋀^ιb]→ₗ[R] N2) :
    (f.compAlternatingMap a).domCoprod b =
      (TensorProduct.map f (LinearMap.id : N2 →ₗ[R] N2)).compAlternatingMap (a.domCoprod b) := by
  apply AlternatingMap.coe_injective
  ext v
  simp only [AlternatingMap.domCoprod_apply, MultilinearMap.coe_sum, Finset.sum_apply,
    LinearMap.compAlternatingMap_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ hσ
  induction σ using Quotient.inductionOn'
  simp [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearMap.compAlternatingMap_apply]

private theorem domCoprod_compAlternatingMap_right {R M N1 N2 N2' ιa ιb : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [AddCommGroup N2'] [Module R N2']
    [Fintype ιa] [Fintype ιb] [DecidableEq ιa] [DecidableEq ιb]
    (f : N2 →ₗ[R] N2') (a : M [⋀^ιa]→ₗ[R] N1) (b : M [⋀^ιb]→ₗ[R] N2) :
    a.domCoprod (f.compAlternatingMap b) =
      (TensorProduct.map (LinearMap.id : N1 →ₗ[R] N1) f).compAlternatingMap (a.domCoprod b) := by
  apply AlternatingMap.coe_injective
  ext v
  simp only [AlternatingMap.domCoprod_apply, MultilinearMap.coe_sum, Finset.sum_apply,
    LinearMap.compAlternatingMap_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ hσ
  induction σ using Quotient.inductionOn'
  simp [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearMap.compAlternatingMap_apply]

private theorem cast_alt_form_apply {R E F : Type*}
    [Semiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
    {n m : ℕ} (h : n = m) (ω : E [⋀^Fin n]→ₗ[R] F) (v : Fin m → E) :
    (Eq.mp (show E [⋀^Fin n]→ₗ[R] F = E [⋀^Fin m]→ₗ[R] F by cases h; rfl) ω) v =
      ω (fun i : Fin n => v (Fin.cast h i)) := by
  cases h
  rfl

private theorem cast_cont_form_toAlternatingMap {R E F : Type*}
    [Semiring R] [TopologicalSpace E] [AddCommMonoid E] [Module R E]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F]
    {n m : ℕ} (h : n = m) (ω : E [⋀^Fin n]→L[R] F) :
    (Eq.mp (show E [⋀^Fin n]→L[R] F = E [⋀^Fin m]→L[R] F by cases h; rfl) ω).toAlternatingMap =
      Eq.mp (show E [⋀^Fin n]→ₗ[R] F = E [⋀^Fin m]→ₗ[R] F by cases h; rfl) ω.toAlternatingMap := by
  cases h
  rfl

private theorem formWedge_toAlternatingMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    (formWedge a b).toAlternatingMap =
      (LinearMap.mul' ℝ ℂ).compAlternatingMap
        ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domDomCongr
          (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))) := by
  rfl

private theorem domCoprod_domDomCongr_left {M N1 N2 ιa ιa' ιb : Type*}
    [AddCommMonoid M] [Module ℝ M]
    [AddCommGroup N1] [Module ℝ N1] [AddCommGroup N2] [Module ℝ N2]
    [Fintype ιa] [DecidableEq ιa] [Fintype ιa'] [DecidableEq ιa']
    [Fintype ιb] [DecidableEq ιb]
    (e : ιa ≃ ιa') (a : M [⋀^ιa]→ₗ[ℝ] N1) (b : M [⋀^ιb]→ₗ[ℝ] N2) :
    (a.domDomCongr e).domCoprod b =
      (a.domCoprod b).domDomCongr (Equiv.sumCongr e (Equiv.refl ιb)) := by
  let c : ℝ := ((Fintype.card ιa).factorial : ℝ) * ((Fintype.card ιb).factorial : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hdom :
      MultilinearMap.domCoprod ((a : MultilinearMap ℝ (fun _ : ιa => M) N1).domDomCongr e)
          (b : MultilinearMap ℝ (fun _ : ιb => M) N2) =
        (MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
          (b : MultilinearMap ℝ (fun _ : ιb => M) N2)).domDomCongr
          (Equiv.sumCongr e (Equiv.refl ιb)) := by
    simpa using (MultilinearMap.domCoprod_domDomCongr_sumCongr
      (a := (a : MultilinearMap ℝ (fun _ : ιa => M) N1))
      (b := (b : MultilinearMap ℝ (fun _ : ιb => M) N2))
      (σa := e) (σb := Equiv.refl ιb)).symm
  have hleft := MultilinearMap.domCoprod_alternization_eq (a := a.domDomCongr e) (b := b)
  have hright := MultilinearMap.domCoprod_alternization_eq (a := a) (b := b)
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ] at hleft hright
  have hcalc :
      c • ((a.domDomCongr e).domCoprod b) =
        c • ((a.domCoprod b).domDomCongr (Equiv.sumCongr e (Equiv.refl ιb))) := by
    calc
      c • ((a.domDomCongr e).domCoprod b) =
          MultilinearMap.alternatization
            (MultilinearMap.domCoprod ((a : MultilinearMap ℝ (fun _ : ιa => M) N1).domDomCongr e)
              (b : MultilinearMap ℝ (fun _ : ιb => M) N2)) := by
            simpa [c, AlternatingMap.coe_domDomCongr, Fintype.card_congr e] using hleft.symm
      _ =
          MultilinearMap.alternatization
            ((MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
              (b : MultilinearMap ℝ (fun _ : ιb => M) N2)).domDomCongr
              (Equiv.sumCongr e (Equiv.refl ιb))) := by
            rw [hdom]
      _ =
          (MultilinearMap.alternatization
            (MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
              (b : MultilinearMap ℝ (fun _ : ιb => M) N2))).domDomCongr
              (Equiv.sumCongr e (Equiv.refl ιb)) := by
            symm
            exact alternatization_domDomCongr (e := Equiv.sumCongr e (Equiv.refl ιb)) _
      _ = (c • (a.domCoprod b)).domDomCongr (Equiv.sumCongr e (Equiv.refl ιb)) := by
            simpa [c] using
              congrArg (AlternatingMap.domDomCongr (Equiv.sumCongr e (Equiv.refl ιb))) hright
      _ = c • ((a.domCoprod b).domDomCongr (Equiv.sumCongr e (Equiv.refl ιb))) := by
            rw [AlternatingMap.domDomCongr_smul]
  exact smul_right_injective _ hc hcalc

private theorem domCoprod_domDomCongr_right {M N1 N2 ιa ιb ιb' : Type*}
    [AddCommMonoid M] [Module ℝ M]
    [AddCommGroup N1] [Module ℝ N1] [AddCommGroup N2] [Module ℝ N2]
    [Fintype ιa] [DecidableEq ιa] [Fintype ιb] [DecidableEq ιb]
    [Fintype ιb'] [DecidableEq ιb']
    (e : ιb ≃ ιb') (a : M [⋀^ιa]→ₗ[ℝ] N1) (b : M [⋀^ιb]→ₗ[ℝ] N2) :
    a.domCoprod (b.domDomCongr e) =
      (a.domCoprod b).domDomCongr (Equiv.sumCongr (Equiv.refl ιa) e) := by
  let c : ℝ := ((Fintype.card ιa).factorial : ℝ) * ((Fintype.card ιb).factorial : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hdom :
      MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
          ((b : MultilinearMap ℝ (fun _ : ιb => M) N2).domDomCongr e) =
        (MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
          (b : MultilinearMap ℝ (fun _ : ιb => M) N2)).domDomCongr
          (Equiv.sumCongr (Equiv.refl ιa) e) := by
    simpa using (MultilinearMap.domCoprod_domDomCongr_sumCongr
      (a := (a : MultilinearMap ℝ (fun _ : ιa => M) N1))
      (b := (b : MultilinearMap ℝ (fun _ : ιb => M) N2))
      (σa := Equiv.refl ιa) (σb := e)).symm
  have hleft := MultilinearMap.domCoprod_alternization_eq (a := a) (b := b.domDomCongr e)
  have hright := MultilinearMap.domCoprod_alternization_eq (a := a) (b := b)
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ] at hleft hright
  have hcalc :
      c • (a.domCoprod (b.domDomCongr e)) =
        c • ((a.domCoprod b).domDomCongr (Equiv.sumCongr (Equiv.refl ιa) e)) := by
    calc
      c • (a.domCoprod (b.domDomCongr e)) =
          MultilinearMap.alternatization
            (MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
              ((b : MultilinearMap ℝ (fun _ : ιb => M) N2).domDomCongr e)) := by
            simpa [c, AlternatingMap.coe_domDomCongr, Fintype.card_congr e] using hleft.symm
      _ =
          MultilinearMap.alternatization
            ((MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
              (b : MultilinearMap ℝ (fun _ : ιb => M) N2)).domDomCongr
              (Equiv.sumCongr (Equiv.refl ιa) e)) := by
            rw [hdom]
      _ =
          (MultilinearMap.alternatization
            (MultilinearMap.domCoprod (a : MultilinearMap ℝ (fun _ : ιa => M) N1)
              (b : MultilinearMap ℝ (fun _ : ιb => M) N2))).domDomCongr
              (Equiv.sumCongr (Equiv.refl ιa) e) := by
            symm
            exact alternatization_domDomCongr (e := Equiv.sumCongr (Equiv.refl ιa) e) _
      _ = (c • (a.domCoprod b)).domDomCongr (Equiv.sumCongr (Equiv.refl ιa) e) := by
            simpa [c] using
              congrArg (AlternatingMap.domDomCongr (Equiv.sumCongr (Equiv.refl ιa) e)) hright
      _ = c • ((a.domCoprod b).domDomCongr (Equiv.sumCongr (Equiv.refl ιa) e)) := by
            rw [AlternatingMap.domDomCongr_smul]
  exact smul_right_injective _ hc hcalc

private theorem tripleIndex_assoc {E : Type*} {m n l : ℕ} (v : Fin (m + (n + l)) → E) :
    (((fun i : Fin ((m + n) + l) => v (Fin.cast (by simp [Nat.add_assoc]) i)) ∘
        (finSumFinEquiv : Fin (m + n) ⊕ Fin l ≃ Fin ((m + n) + l))) ∘
      Equiv.sumCongr (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) (Equiv.refl (Fin l))) =
    ((((v ∘ (finSumFinEquiv : Fin m ⊕ Fin (n + l) ≃ Fin (m + (n + l)))) ∘
        Equiv.sumCongr (Equiv.refl (Fin m))
          (finSumFinEquiv : Fin n ⊕ Fin l ≃ Fin (n + l))) :
        Fin m ⊕ Fin n ⊕ Fin l → E) ∘
      Equiv.sumAssoc (Fin m) (Fin n) (Fin l)) := by
  funext x
  rcases x with (x | x) | x
  · apply congrArg v
    apply Fin.ext
    simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_left]
  · apply congrArg v
    apply Fin.ext
    simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.natAdd]
  · apply congrArg v
    apply Fin.ext
    simp [Equiv.sumCongr_apply, finSumFinEquiv_apply_right, Fin.natAdd, Nat.add_assoc]

private theorem formWedge_assoc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n l : ℕ}
    (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) (c : E [⋀^Fin l]→L[ℝ] ℂ) :
    Eq.mp
      (by simp [Nat.add_assoc])
      (formWedge (formWedge a b) c) = formWedge a (formWedge b c) := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [cast_cont_form_toAlternatingMap (h := by simp [Nat.add_assoc])]
  apply AlternatingMap.coe_injective
  ext v
  rw [cast_alt_form_apply (h := by simp [Nat.add_assoc])]
  rw [formWedge_toAlternatingMap, formWedge_toAlternatingMap, formWedge_toAlternatingMap,
    formWedge_toAlternatingMap]
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  rw [domCoprod_compAlternatingMap_left, domCoprod_compAlternatingMap_right,
    domCoprod_domDomCongr_left, domCoprod_domDomCongr_right]
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  rw [tripleIndex_assoc]
  let u : Fin m ⊕ Fin n ⊕ Fin l → E :=
    ((v ∘ (finSumFinEquiv : Fin m ⊕ Fin (n + l) ≃ Fin (m + (n + l)))) ∘
      Equiv.sumCongr (Equiv.refl (Fin m))
        (finSumFinEquiv : Fin n ⊕ Fin l ≃ Fin (n + l)))
  rw [AlternatingMap.domCoprod_apply, AlternatingMap.domCoprod_apply]
  simp only [MultilinearMap.coe_sum, Finset.sum_apply, map_sum]
  have hAssoc := congrArg (fun ω => mulRight3 (ω u)) (domCoprod_assoc_complex a b c)
  have hLeft :
      ∑ x,
        (LinearMap.mul' ℝ ℂ)
          ((TensorProduct.map (LinearMap.mul' ℝ ℂ) LinearMap.id)
            ((AlternatingMap.domCoprod.summand (a.toAlternatingMap.domCoprod b.toAlternatingMap)
              c.toAlternatingMap x) (u ∘ Equiv.sumAssoc (Fin m) (Fin n) (Fin l)))) =
        ∑ x,
          mulRight3
            ((TensorProduct.assoc ℝ ℂ ℂ ℂ)
              ((AlternatingMap.domCoprod.summand (a.toAlternatingMap.domCoprod b.toAlternatingMap)
                c.toAlternatingMap x) (u ∘ Equiv.sumAssoc (Fin m) (Fin n) (Fin l)))) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    simpa [mulLeft3, mulRight3] using congrArg
      (fun f =>
        f ((AlternatingMap.domCoprod.summand (a.toAlternatingMap.domCoprod b.toAlternatingMap)
          c.toAlternatingMap x) (u ∘ Equiv.sumAssoc (Fin m) (Fin n) (Fin l))))
      mulLeft3_eq_mulRight3_assoc
  calc
    ∑ x,
        (LinearMap.mul' ℝ ℂ)
          ((TensorProduct.map (LinearMap.mul' ℝ ℂ) LinearMap.id)
            ((AlternatingMap.domCoprod.summand (a.toAlternatingMap.domCoprod b.toAlternatingMap)
              c.toAlternatingMap x) (u ∘ Equiv.sumAssoc (Fin m) (Fin n) (Fin l)))) =
      ∑ x,
        mulRight3
          ((TensorProduct.assoc ℝ ℂ ℂ ℂ)
            ((AlternatingMap.domCoprod.summand (a.toAlternatingMap.domCoprod b.toAlternatingMap)
              c.toAlternatingMap x) (u ∘ Equiv.sumAssoc (Fin m) (Fin n) (Fin l)))) := hLeft
    _ =
      ∑ x,
        (LinearMap.mul' ℝ ℂ)
          ((TensorProduct.map LinearMap.id (LinearMap.mul' ℝ ℂ))
            ((AlternatingMap.domCoprod.summand a.toAlternatingMap
              (b.toAlternatingMap.domCoprod c.toAlternatingMap) x) u)) := by
        simpa [u, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply] using hAssoc

private theorem modSumCongr_empty_left_subsingleton (n : ℕ) :
    Subsingleton (Equiv.Perm.ModSumCongr (Fin 0) (Fin n)) := by
  rw [QuotientGroup.subsingleton_iff]
  ext σ
  constructor
  · intro _
    simp
  · intro _
    change σ ∈ MonoidHom.range (Equiv.Perm.sumCongrHom (Fin 0) (Fin n))
    let e : Fin 0 ⊕ Fin n ≃ Fin n := Equiv.emptySum (Fin 0) (Fin n)
    let sr : Equiv.Perm (Fin n) := e.symm.trans (σ.trans e)
    refine ⟨(1, sr), ?_⟩
    ext x
    rcases x with x | x
    · exact Fin.elim0 x
    · cases h : σ (Sum.inr x) with
      | inl y => exact Fin.elim0 y
      | inr y =>
          simp [Equiv.Perm.sumCongrHom_apply, sr, e, h]

private theorem modSumCongr_empty_right_subsingleton (n : ℕ) :
    Subsingleton (Equiv.Perm.ModSumCongr (Fin n) (Fin 0)) := by
  rw [QuotientGroup.subsingleton_iff]
  ext σ
  constructor
  · intro _
    simp
  · intro _
    change σ ∈ MonoidHom.range (Equiv.Perm.sumCongrHom (Fin n) (Fin 0))
    let e : Fin n ⊕ Fin 0 ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin 0)
    let sl : Equiv.Perm (Fin n) := e.symm.trans (σ.trans e)
    refine ⟨(sl, 1), ?_⟩
    ext x
    rcases x with x | x
    · cases h : σ (Sum.inl x) with
      | inl y =>
          simp [Equiv.Perm.sumCongrHom_apply, sl, e, h]
      | inr y => exact Fin.elim0 y
    · exact Fin.elim0 x

private theorem formWedge_one_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (η : E [⋀^Fin n]→L[ℝ] ℂ) :
    Eq.mp
      (by simp)
      (formWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)) η) = η := by
  haveI := modSumCongr_empty_left_subsingleton n
  letI : Unique (Equiv.Perm.ModSumCongr (Fin 0) (Fin n)) := Unique.mk' _
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [cast_cont_form_toAlternatingMap (h := by simp)]
  apply AlternatingMap.coe_injective
  ext v
  rw [cast_alt_form_apply (h := by simp), formWedge_toAlternatingMap]
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply]
  rw [Fintype.sum_unique]
  change
    (LinearMap.mul' ℝ ℂ)
      ((AlternatingMap.domCoprod.summand (AlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
        η.toAlternatingMap
          ((Quotient.mk'' (1 : Equiv.Perm (Fin 0 ⊕ Fin n))) :
            Equiv.Perm.ModSumCongr (Fin 0) (Fin n)))
        ((fun i => v (Fin.cast (by simp) i)) ∘ (finSumFinEquiv : Fin 0 ⊕ Fin n ≃ Fin (0 + n)))) =
      η v
  simp [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, AlternatingMap.constOfIsEmpty_apply]

private theorem formWedge_one_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (η : E [⋀^Fin n]→L[ℝ] ℂ) :
    Eq.mp
      (by simp)
      (formWedge η (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ))) = η := by
  haveI := modSumCongr_empty_right_subsingleton n
  letI : Unique (Equiv.Perm.ModSumCongr (Fin n) (Fin 0)) := Unique.mk' _
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [cast_cont_form_toAlternatingMap (h := by simp)]
  apply AlternatingMap.coe_injective
  ext v
  rw [cast_alt_form_apply (h := by simp), formWedge_toAlternatingMap]
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply]
  rw [Fintype.sum_unique]
  change
    (LinearMap.mul' ℝ ℂ)
      ((AlternatingMap.domCoprod.summand η.toAlternatingMap
        (AlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
          ((Quotient.mk'' (1 : Equiv.Perm (Fin n ⊕ Fin 0))) :
            Equiv.Perm.ModSumCongr (Fin n) (Fin 0)))
        ((fun i => v i) ∘ (finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin (n + 0)))) =
      η v
  have hv :
      (fun i₁ : Fin n => v ((finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin n) (Sum.inl i₁))) = v := by
    funext i
    have hi : ((finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin n) (Sum.inl i)) = i := by
      rfl
    simp [hi]
  calc
    (LinearMap.mul' ℝ ℂ)
        ((AlternatingMap.domCoprod.summand η.toAlternatingMap
          (AlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1)
            ((Quotient.mk'' (1 : Equiv.Perm (Fin n ⊕ Fin 0))) :
              Equiv.Perm.ModSumCongr (Fin n) (Fin 0)))
          ((fun i => v i) ∘ (finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin (n + 0)))) =
        η (fun i₁ : Fin n => v ((finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin n) (Sum.inl i₁))) := by
          simp [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.domDomCongr_apply,
            MultilinearMap.domCoprod_apply, AlternatingMap.constOfIsEmpty_apply]
    _ = η v := by simpa using congrArg η hv

private theorem formWedge_cast_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m m' n : ℕ} (h : m = m')
    (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge
        (Eq.mp
          (show E [⋀^Fin m]→L[ℝ] ℂ = E [⋀^Fin m']→L[ℝ] ℂ by
            cases h
            rfl)
          a) b =
      Eq.mp
        (show E [⋀^Fin (m + n)]→L[ℝ] ℂ = E [⋀^Fin (m' + n)]→L[ℝ] ℂ by
          cases h
          simp)
        (formWedge a b) := by
  cases h
  rfl

private theorem formWedge_cast_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n n' : ℕ} (h : n = n')
    (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge a
        (Eq.mp
          (show E [⋀^Fin n]→L[ℝ] ℂ = E [⋀^Fin n']→L[ℝ] ℂ by
            cases h
            rfl)
          b) =
      Eq.mp
        (show E [⋀^Fin (m + n)]→L[ℝ] ℂ = E [⋀^Fin (m + n')]→L[ℝ] ℂ by
          cases h
          simp)
        (formWedge a b) := by
  cases h
  rfl

private theorem formWedge_formPowTwo_two_comm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω η : E [⋀^Fin 2]→L[ℝ] ℂ) :
    ∀ k : ℕ,
      formWedge (formPowTwo ω k) η =
        Eq.mp (by simp [Nat.add_comm])
          (formWedge η (formPowTwo ω k))
  | 0 => by
      calc
        formWedge (formPowTwo ω 0) η = η := by
              simpa [formPowTwo_zero] using formWedge_one_left (η := η)
        _ = Eq.mp (by simp)
              (formWedge η (formPowTwo ω 0)) := by
              simpa [formPowTwo_zero] using (formWedge_one_right (η := η)).symm
  | k + 1 => by
      calc
        formWedge (formPowTwo ω (k + 1)) η =
            formWedge (formPowTwo ω k) (formWedge ω η) := by
              rw [formPowTwo_succ]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                formWedge_assoc (a := formPowTwo ω k) (b := ω) (c := η)
        _ =
            formWedge (formPowTwo ω k) (formWedge η ω) := by
              rw [formWedge_two_comm]
        _ =
            Eq.mp
              (congrArg
                (fun n => E [⋀^Fin n]→L[ℝ] ℂ)
                (by omega : 2 + 2 * (k + 1) = 2 * k + 4))
              (formWedge η (formPowTwo ω (k + 1))) := by
              rw [formPowTwo_succ]
              calc
                formWedge (formPowTwo ω k) (formWedge η ω) =
                formWedge
                      (Eq.mp (by simp [Nat.add_comm])
                        (formWedge (formPowTwo ω k) η)) ω := by
                          simpa [Nat.add_comm] using
                            (formWedge_assoc (a := formPowTwo ω k) (b := η) (c := ω)).symm
                _ =
                    formWedge
                      (Eq.mp (by simp [Nat.add_comm])
                        (formWedge η (formPowTwo ω k))) ω := by
                          have hcomm := congrArg
                            (fun θ : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℂ => formWedge θ ω)
                            (formWedge_formPowTwo_two_comm ω η k)
                          simpa [Nat.add_comm] using
                            hcomm
                _ = Eq.mp (by simp [Nat.add_comm])
                      (formWedge (formWedge η (formPowTwo ω k)) ω) := by
                      simpa [Nat.add_comm] using
                        (formWedge_cast_left
                          (h := by simp [Nat.add_comm])
                          (a := formWedge η (formPowTwo ω k)) (b := ω))
                _ = Eq.mp (by simp [Nat.mul_add, Nat.add_comm])
                      (formWedge η (formPowTwo ω (k + 1))) := by
                      rw [formPowTwo_succ]
                      rw [formWedge_cast_right
                        (h := by simp [Nat.mul_add, Nat.add_comm])]
                      simpa [Nat.add_comm] using
                        formWedge_assoc (a := η) (b := formPowTwo ω k) (c := ω)

private theorem formPowTwo_succ_raw {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    formWedge (formPowTwo ω k) ω = formPowTwo ω (k + 1) := by
  simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (formPowTwo_succ ω k).symm

private noncomputable def formPowTwoTelescopeTerm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W B : E [⋀^Fin 2]→L[ℝ] ℂ) (n : ℕ) (a : Fin (n + 1)) :
    E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℂ :=
  Eq.mp
    (by
      have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.isLt
      have hsub : n - (a : ℕ) + (a : ℕ) = n := Nat.sub_add_cancel ha
      apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
      omega)
    (formWedge B
          (formWedge (formPowTwo (W + B) (a : ℕ))
            (formPowTwo W (n - (a : ℕ)))))

private theorem cast_formPowTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E [⋀^Fin 2]→L[ℝ] ℂ) {m n : ℕ} (h : m = n) :
    Eq.mp
        (by
          apply congrArg (fun k => E [⋀^Fin (2 * k)]→L[ℝ] ℂ)
          exact h)
        (formPowTwo W m) =
      formPowTwo W n := by
  cases h
  rfl

private theorem formWedge_eval_castSucc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W B : E [⋀^Fin 2]→L[ℝ] ℂ) (n : ℕ) (a : Fin (n + 1))
    (hsub : n + 1 - (a.castSucc : ℕ) = n - (a : ℕ) + 1)
    (v : Fin (2 * (n + 1 + 1)) → E) :
    ((formWedge B
      (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ) + 1))))
      (fun i => v (Fin.cast (by omega) i))) =
    ((formWedge B
      (formWedge (formPowTwo (W + B) (a.castSucc : ℕ))
        (formPowTwo W (n + 1 - (a.castSucc : ℕ)))))
      (fun i => v (Fin.cast (by omega) i))) := by
  cases a with
  | mk val isLt =>
      have hsub' : n + 1 - val = n - val + 1 := by
        simpa using hsub
      have ha : val ≤ n := Nat.lt_succ_iff.mp isLt
      have hdegInner : 2 * (n + 1 - val) = 2 * (n - val + 1) := by
        exact congrArg (fun t => 2 * t) hsub'
      have hdegOuter : 2 * val + 2 * (n + 1 - val) = 2 * val + 2 * (n - val + 1) := by
        exact congrArg (fun t => 2 * val + 2 * t) hsub'
      have hdegEval :
          2 + (2 * val + 2 * (n + 1 - val)) = 2 + (2 * val + 2 * (n - val + 1)) := by
        exact congrArg (fun t => 2 + (2 * val + 2 * t)) hsub'
      have hW :
          Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                omega)
              (formPowTwo W (n + 1 - val)) =
            formPowTwo W (n - val + 1) := by
        simpa [hsub'] using cast_formPowTwo (W := W) (h := hsub')
      have hinner :
          formWedge (formPowTwo (W + B) val) (formPowTwo W (n - val + 1)) =
            Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                omega)
              (formWedge (formPowTwo (W + B) val) (formPowTwo W (n + 1 - val))) := by
        calc
          formWedge (formPowTwo (W + B) val) (formPowTwo W (n - val + 1)) =
              formWedge (formPowTwo (W + B) val)
                (Eq.mp
                  (by
                    apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                    omega)
                  (formPowTwo W (n + 1 - val))) := by
                    simpa using congrArg
                      (fun θ => formWedge (formPowTwo (W + B) val) θ)
                      hW.symm
          _ = Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                exact hdegOuter)
              (formWedge (formPowTwo (W + B) val) (formPowTwo W (n + 1 - val))) := by
                simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  (formWedge_cast_right
                    (h := hdegInner)
                    (a := formPowTwo (W + B) val)
                    (b := formPowTwo W (n + 1 - val)))
      have houter :
          formWedge B
              (formWedge (formPowTwo (W + B) val) (formPowTwo W (n - val + 1))) =
            Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                exact hdegEval)
              (formWedge B
                (formWedge (formPowTwo (W + B) val) (formPowTwo W (n + 1 - val)))) := by
        calc
          formWedge B
              (formWedge (formPowTwo (W + B) val) (formPowTwo W (n - val + 1))) =
            formWedge B
              (Eq.mp
                (by
                  apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                  omega)
                (formWedge (formPowTwo (W + B) val) (formPowTwo W (n + 1 - val)))) := by
                  simpa using congrArg (fun θ => formWedge B θ) hinner
          _ = Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                exact hdegEval)
              (formWedge B
                (formWedge (formPowTwo (W + B) val) (formPowTwo W (n + 1 - val)))) := by
                simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  (formWedge_cast_right
                    (h := hdegOuter)
                    (a := B)
                    (b := formWedge (formPowTwo (W + B) val)
                      (formPowTwo W (n + 1 - val))))
      have hEval :
          (formWedge B
              (formWedge (formPowTwo (W + B) val) (formPowTwo W (n - val + 1))))
            (fun i => v (Fin.cast (by omega) i)) =
          (Eq.mp
              (show E [⋀^Fin (2 + (2 * val + 2 * (n + 1 - val)))]→L[ℝ] ℂ =
                  E [⋀^Fin (2 + (2 * val + 2 * (n - val + 1)))]→L[ℝ] ℂ by
                exact congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ) hdegEval)
              (formWedge B
                (formWedge (formPowTwo (W + B) val) (formPowTwo W (n + 1 - val)))))
            (fun i => v (Fin.cast (by omega) i)) := by
        simpa using congrArg
          (fun ω : E [⋀^Fin (2 + (2 * val + 2 * (n - val + 1)))]→L[ℝ] ℂ =>
            ω (fun i => v (Fin.cast (by omega) i)))
          houter
      rw [cast_form_apply
        (h := hdegEval)] at hEval
      have hvcast :
          (fun i : Fin (2 + (2 * val + 2 * (n + 1 - val))) =>
            v (Fin.cast (by omega) (Fin.cast hdegEval i))) =
          (fun i : Fin (2 + (2 * val + 2 * (n + 1 - val))) =>
            v (Fin.cast (by omega) i)) := by
        funext i
        simp [Fin.cast_cast]
      simpa [hsub', Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hvcast] using hEval

private theorem formPowTwoTelescopeTerm_castSucc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W B : E [⋀^Fin 2]→L[ℝ] ℂ) (n : ℕ) (a : Fin (n + 1)) :
    formWedge (formPowTwoTelescopeTerm W B n a) W =
      formPowTwoTelescopeTerm W B (n + 1) a.castSucc := by
  unfold formPowTwoTelescopeTerm
  have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.isLt
  have hsub : n + 1 - (a : ℕ) = n - (a : ℕ) + 1 := by
    omega
  have hsub0 : n - (a : ℕ) + (a : ℕ) = n := Nat.sub_add_cancel ha
  rw [formWedge_cast_left
    (h := by omega)]
  have hWsucc :
      formWedge (formPowTwo W (n - (a : ℕ))) W = formPowTwo W (n - (a : ℕ) + 1) := by
    simpa using formPowTwo_succ_raw W (n - (a : ℕ))
  have hinner :
      formWedge (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ)))) W =
        Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
          (formWedge (formPowTwo (W + B) (a : ℕ))
            (formPowTwo W (n - (a : ℕ) + 1))) := by
    calc
      formWedge (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ)))) W =
          Eq.mp (by simp [Nat.add_comm, Nat.add_left_comm])
            (formWedge (formPowTwo (W + B) (a : ℕ))
              (formWedge (formPowTwo W (n - (a : ℕ))) W)) := by
                simpa [Nat.add_comm] using
                  formWedge_assoc (a := formPowTwo (W + B) (a : ℕ))
                    (b := formPowTwo W (n - (a : ℕ))) (c := W)
      _ = formWedge (formPowTwo (W + B) (a : ℕ))
          (formPowTwo W (n - (a : ℕ) + 1)) := by
              simpa using congrArg
                (fun θ => formWedge (formPowTwo (W + B) (a : ℕ)) θ) hWsucc
      _ = Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
          (formWedge (formPowTwo (W + B) (a : ℕ))
            (formPowTwo W (n - (a : ℕ) + 1))) := by
              rw [← formWedge_cast_right
                (h := by omega)
                (a := formPowTwo (W + B) (a : ℕ))
                (b := formPowTwo W (n - (a : ℕ) + 1))]
              rfl
  have houter :
      formWedge B
          (formWedge
            (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ)))) W) =
        Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
          (formWedge B
            (formWedge (formPowTwo (W + B) (a : ℕ))
              (formPowTwo W (n - (a : ℕ) + 1)))) := by
    calc
      formWedge B
          (formWedge
            (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ)))) W) =
        formWedge B
          (Eq.mp
            (by
              apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
              omega)
            (formWedge (formPowTwo (W + B) (a : ℕ))
              (formPowTwo W (n - (a : ℕ) + 1)))) := by
              simpa using congrArg (fun θ => formWedge B θ) hinner
      _ = Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
          (formWedge B
            (formWedge (formPowTwo (W + B) (a : ℕ))
              (formPowTwo W (n - (a : ℕ) + 1)))) := by
              rw [← formWedge_cast_right
                (h := by omega)
                (a := B)
                (b := formWedge (formPowTwo (W + B) (a : ℕ))
                  (formPowTwo W (n - (a : ℕ) + 1)))]
  calc
    Eq.mp
        (by
          apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
          omega)
        (formWedge
          (formWedge B
            (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ))))) W) =
      Eq.mp
        (by
          apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
          omega)
        (formWedge B
          (formWedge
            (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ)))) W)) := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              formWedge_assoc (a := B)
                (b := formWedge (formPowTwo (W + B) (a : ℕ))
                  (formPowTwo W (n - (a : ℕ)))) (c := W)
    _ = Eq.mp
        (by
          apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
          omega)
        (formWedge B
          (formWedge (formPowTwo (W + B) (a : ℕ))
            (formPowTwo W (n - (a : ℕ) + 1)))) := by
            simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using houter
    _ = formPowTwoTelescopeTerm W B (n + 1) a.castSucc := by
          unfold formPowTwoTelescopeTerm
          apply ContinuousAlternatingMap.toAlternatingMap_injective
          rw [cast_cont_form_toAlternatingMap
            (h := by
              have ha' : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.isLt
              omega)]
          rw [cast_cont_form_toAlternatingMap
            (h := by
              have ha' : (a.castSucc : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp a.castSucc.isLt
              omega)]
          apply AlternatingMap.coe_injective
          ext v
          rw [cast_alt_form_apply
            (h := by
              have ha' : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.isLt
              omega)]
          rw [cast_alt_form_apply
            (h := by
              have ha' : (a.castSucc : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp a.castSucc.isLt
              omega)]
          change
            (formWedge B
              (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ) + 1))))
              (fun i => v (Fin.cast (by omega) i)) =
            ((formWedge B
              (formWedge (formPowTwo (W + B) (a.castSucc : ℕ))
                (formPowTwo W (n + 1 - (a.castSucc : ℕ))))).toAlternatingMap
              (fun i => v (Fin.cast (by omega) i)))
          have hsame :
              let ωa :=
                formWedge B
                  (formWedge (formPowTwo (W + B) (a : ℕ)) (formPowTwo W (n - (a : ℕ) + 1)))
              ωa (fun i => v (Fin.cast (by omega) i)) =
                ωa.toAlternatingMap (fun i => v (Fin.cast (by omega) i)) := by
            rfl
          have hcontsucc := formWedge_eval_castSucc W B n a hsub v
          have hsame' :
              (formWedge B
                (formWedge (formPowTwo (W + B) (a.castSucc : ℕ))
                  (formPowTwo W (n + 1 - (a.castSucc : ℕ)))))
                (fun i => v (Fin.cast (by omega) i)) =
              (((formWedge B
                (formWedge (formPowTwo (W + B) (a.castSucc : ℕ))
                  (formPowTwo W (n + 1 - (a.castSucc : ℕ))))).toAlternatingMap)
                (fun i => v (Fin.cast (by omega) i))) := rfl
          exact hsame.trans (hcontsucc.trans hsame')

private theorem formPowTwo_zero_cast_toAlternatingMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E [⋀^Fin 2]→L[ℝ] ℂ) (n : ℕ) :
    Eq.mp
        (by
          apply congrArg (fun k => E [⋀^Fin k]→ₗ[ℝ] ℂ)
          omega)
        (formPowTwo W (n - n)).toAlternatingMap =
      (formPowTwo W 0).toAlternatingMap := by
  have hform :
      Eq.mp
          (show E [⋀^Fin (2 * (n - n))]→L[ℝ] ℂ = E [⋀^Fin 0]→L[ℝ] ℂ by
            simp)
          (formPowTwo W (n - n)) =
        formPowTwo W 0 := by
    simpa using cast_formPowTwo (W := W) (h := Nat.sub_self n)
  have hmap := congrArg ContinuousAlternatingMap.toAlternatingMap hform
  rw [cast_cont_form_toAlternatingMap (h := show 2 * (n - n) = 0 by simp)] at hmap
  simpa using hmap

private theorem formPowTwoTelescopeTerm_last {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W B : E [⋀^Fin 2]→L[ℝ] ℂ) (n : ℕ) :
    formPowTwoTelescopeTerm W B n (Fin.last n) =
      Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
        (formWedge B (formPowTwo (W + B) n)) := by
  unfold formPowTwoTelescopeTerm
  have hlast_val : ((Fin.last n : Fin (n + 1)) : ℕ) = n := by
    simp
  simp only [Fin.val_last, eq_mp_eq_cast]
  change Eq.mp
      (by
        apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
        omega)
      (formWedge B (formWedge (formPowTwo (W + B) n) (formPowTwo W (n - n)))) =
    Eq.mp
      (by
        apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
        omega)
      (formWedge B (formPowTwo (W + B) n))
  have hinner :
      Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
          (formWedge (formPowTwo (W + B) n) (formPowTwo W (n - n))) =
        formPowTwo (W + B) n := by
    calc
      Eq.mp
          (by
            apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
            omega)
          (formWedge (formPowTwo (W + B) n) (formPowTwo W (n - n))) =
        formWedge (formPowTwo (W + B) n)
          (Eq.mp
            (by
              apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
              omega)
            (formPowTwo W (n - n))) := by
              simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                (formWedge_cast_right
                  (h := show 2 * (n - n) = 0 by omega)
                  (a := formPowTwo (W + B) n)
                  (b := formPowTwo W (n - n))).symm
      _ = formWedge (formPowTwo (W + B) n) (formPowTwo W 0) := by
            have hzero :
                Eq.mp
                    (by
                      apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                      omega)
                    (formPowTwo W (n - n)) =
                  formPowTwo W 0 := by
              apply ContinuousAlternatingMap.toAlternatingMap_injective
              rw [cast_cont_form_toAlternatingMap (h := show 2 * (n - n) = 0 by omega)]
              simpa using formPowTwo_zero_cast_toAlternatingMap W n
            simpa using congrArg (fun θ => formWedge (formPowTwo (W + B) n) θ) hzero
      _ = formPowTwo (W + B) n := by
            simpa [formPowTwo_zero] using formWedge_one_right (η := formPowTwo (W + B) n)
  convert
      (calc
        Eq.mp
            (by
              apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
              omega)
            (formWedge B (formWedge (formPowTwo (W + B) n) (formPowTwo W (n - n)))) =
          formWedge B
            (Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                omega)
              (formWedge (formPowTwo (W + B) n) (formPowTwo W (n - n)))) := by
                simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  (formWedge_cast_right
                    (h := by omega)
                    (a := B)
                    (b := formWedge (formPowTwo (W + B) n) (formPowTwo W (n - n)))).symm
        _ = formWedge B (formPowTwo (W + B) n) := by rw [hinner]
        _ = Eq.mp
            (by
              apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
              omega)
            (formWedge B (formPowTwo (W + B) n)) := by
              simp) using 1
  · apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
    omega
  · simp
  · simp

private theorem formPowTwo_telescope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W B : E [⋀^Fin 2]→L[ℝ] ℂ) :
    ∀ n : ℕ,
      (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B n a) + formPowTwo W (n + 1) =
        formPowTwo (W + B) (n + 1)
  | 0 => by
      rw [Fin.sum_univ_one]
      rw [show (0 : Fin 1) = Fin.last 0 by ext; simp]
      rw [formPowTwoTelescopeTerm_last W B 0]
      have hB0 :
          Eq.mp
              (by
                apply congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ)
                omega)
              (formWedge B (formPowTwo (W + B) 0)) = B := by
        simpa [formPowTwo_zero] using formWedge_one_right (η := B)
      have hW0 :
          formPowTwo W (0 + 1) = W := by
        simpa [formPowTwo_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          formWedge_one_left (η := W)
      have hA0 :
          formPowTwo (W + B) (0 + 1) = W + B := by
        simpa [formPowTwo_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          formWedge_one_left (η := W + B)
      rw [hB0, hW0, hA0]
      simp [add_comm]
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      have hsumCastSucc :
          formWedge (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B n a) W =
            ∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B (n + 1) a.castSucc := by
        have hsumBase :
              formWedge (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B n a) W =
                ∑ a : Fin (n + 1), formWedge (formPowTwoTelescopeTerm W B n a) W := by
            change
              ((formWedgeCLM (m := 2 * (n + 1)) (n := 2)).flip W)
                  (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B n a) =
                ∑ a : Fin (n + 1),
                  ((formWedgeCLM (m := 2 * (n + 1)) (n := 2)).flip W)
                    (formPowTwoTelescopeTerm W B n a)
            exact map_sum
              ((formWedgeCLM (m := 2 * (n + 1)) (n := 2)).flip W)
              (fun a : Fin (n + 1) => formPowTwoTelescopeTerm W B n a) Finset.univ
        calc
          formWedge (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B n a) W =
              ∑ a : Fin (n + 1), formWedge (formPowTwoTelescopeTerm W B n a) W := by
                exact hsumBase
          _ = ∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B (n + 1) a.castSucc := by
                refine Finset.sum_congr rfl ?_
                intro a ha
                simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  formPowTwoTelescopeTerm_castSucc W B n a
      have hWsucc :
          formWedge (formPowTwo W (n + 1)) W = formPowTwo W (n + 2) := by
        simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (formPowTwo_succ W (n + 1)).symm
      have ihW :
          (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B (n + 1) a.castSucc) +
              formPowTwo W (n + 2) =
            formWedge (formPowTwo (W + B) (n + 1)) W := by
        have h :=
          congrArg
            (fun θ : E [⋀^Fin (2 * (n + 1))]→L[ℝ] ℂ => formWedge θ W)
            (formPowTwo_telescope W B n)
        have h' :
            formWedge ((∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B n a) +
                formPowTwo W (n + 1)) W =
              formWedge (formPowTwo (W + B) (n + 1)) W := by
          simpa using h
        rw [formWedge_add_left, hsumCastSucc, hWsucc] at h'
        simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
      have hlast :
          formPowTwoTelescopeTerm W B (n + 1) (Fin.last (n + 1)) =
            formWedge (formPowTwo (W + B) (n + 1)) B := by
        rw [formPowTwoTelescopeTerm_last W B (n + 1)]
        simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (formWedge_formPowTwo_two_comm (W + B) B (n + 1)).symm
      calc
        (∑ a : Fin (n + 1), formPowTwoTelescopeTerm W B (n + 1) a.castSucc) +
            formPowTwoTelescopeTerm W B (n + 1) (Fin.last (n + 1)) + formPowTwo W (n + 2) =
          formWedge (formPowTwo (W + B) (n + 1)) W +
            formPowTwoTelescopeTerm W B (n + 1) (Fin.last (n + 1)) := by
              simpa [add_assoc, add_left_comm, add_comm] using
                congrArg
                  (fun z : E [⋀^Fin (2 * (n + 2))]→L[ℝ] ℂ =>
                    z + formPowTwoTelescopeTerm W B (n + 1) (Fin.last (n + 1)))
                  ihW
        _ = formWedge (formPowTwo (W + B) (n + 1)) W +
            formWedge (formPowTwo (W + B) (n + 1)) B := by
              rw [hlast]
        _ = formWedge (formPowTwo (W + B) (n + 1)) (W + B) := by
              simpa using
                (formWedge_add_right (a := formPowTwo (W + B) (n + 1)) (b₁ := W) (b₂ := B)).symm
        _ = formPowTwo (W + B) (n + 2) := by
              simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                (formPowTwo_succ (W + B) (n + 1)).symm

private theorem transgressionTopForm_interleavedCoeff_eq_pow_diff {q : ℕ} (hq : 0 < q)
    {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p))
    (hα_split :
      extDeriv (alphaForm ψ) = fun p => stdSymplecticForm q p + extDeriv (betaForm ψ) p)
    (x : PhaseSlice q) :
    (transgressionTopForm hq ψ x) (interleavedBasis q) =
      (formPowTwo (extDeriv (alphaForm ψ) x) q) (interleavedBasis q) -
        (formPowTwo (stdSymplecticForm q x) q) (interleavedBasis q) := by
  have hdeg : 2 * q - 1 + 1 = 2 * q := by omega
  unfold transgressionTopForm
  have hcastval :
      (Eq.mp
        (show (PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q - 1 + 1)]→L[ℝ] ℂ) =
            (PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ) by
          simp [hdeg])
        (extDeriv (transgressionForm ψ)) x) (interleavedBasis q) =
      (Eq.mp
        (show PhaseSlice q [⋀^Fin (2 * q - 1 + 1)]→L[ℝ] ℂ =
            PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ by
          simp [hdeg])
        (extDeriv (transgressionForm ψ) x)) (interleavedBasis q) := by
    simpa using congrArg
      (fun ω : PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ => ω (interleavedBasis q))
      (cast_form_fun_apply (X := PhaseSlice q) (E := PhaseSlice q) (h := hdeg)
        (ω := extDeriv (transgressionForm ψ)) x)
  rw [hcastval]
  rw [cast_form_apply (h := hdeg)]
  rw [extDeriv_transgressionForm_eq_sum_of_inner_closed hβ_smooth hα_smooth
    (fun k => transgressionInnerRaw_closed hψ_smooth k)]
  suffices hmain :
      (∑ a : Fin q,
          (castPhaseDegree
              (q := q)
              (by
                have ha : (a : ℕ) ≤ q - 1 := by omega
                have hsub : q - 1 - (a : ℕ) + (a : ℕ) = q - 1 := Nat.sub_add_cancel ha
                omega)
              (fun p =>
                formWedge (extDeriv (betaForm ψ) p)
                  (formWedge (formPowTwo (stdSymplecticForm q p + extDeriv (betaForm ψ) p) (a : ℕ))
                    (formPowTwo (stdSymplecticForm q p) (q - 1 - (a : ℕ))))) x)
            (fun i => interleavedBasis q (Fin.cast hdeg i))) =
        (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q) (interleavedBasis q) -
          (formPowTwo (stdSymplecticForm q x) q) (interleavedBasis q) by
    simpa [transgressionInnerRaw, hα_split] using hmain
  apply eq_sub_iff_add_eq.mpr
  have htel :=
    congrArg
      (fun ω : PhaseSlice q [⋀^Fin (2 * ((q - 1) + 1))]→L[ℝ] ℂ =>
        ω
          (fun i =>
            interleavedBasis q
              (Fin.cast
                (by
                  simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hq)])
                i)))
      (formPowTwo_telescope (W := stdSymplecticForm q x) (B := extDeriv (betaForm ψ) x) (q - 1))
  have htel' :
      (∑ a : Fin q,
          (castPhaseDegree
              (q := q)
              (by
                have ha : (a : ℕ) ≤ q - 1 := by omega
                have hsub : q - 1 - (a : ℕ) + (a : ℕ) = q - 1 := Nat.sub_add_cancel ha
                omega)
              (fun p =>
                formWedge (extDeriv (betaForm ψ) p)
                  (formWedge (formPowTwo (stdSymplecticForm q p + extDeriv (betaForm ψ) p) (a : ℕ))
                    (formPowTwo (stdSymplecticForm q p) (q - 1 - (a : ℕ))))) x)
            (fun i => interleavedBasis q (Fin.cast hdeg i))) +
        (formPowTwo (stdSymplecticForm q x) q) (interleavedBasis q) =
        (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q) (interleavedBasis q) := by
    have htel0 := htel
    have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.succ_le_of_lt hq)
    have hsq : 2 * (q - 1 + 1) = 2 * q := by
      simp [hqsub]
    have hWterm :
        (formPowTwo (stdSymplecticForm q x) (q - 1 + 1))
            (fun i =>
              interleavedBasis q
                (Fin.cast
                  (by
                    simp [hqsub])
                  i)) =
          (formPowTwo (stdSymplecticForm q x) q) (interleavedBasis q) := by
      have hcast :
          Eq.mp
              (by
                apply congrArg (fun k => PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ)
                exact hsq)
              (formPowTwo (stdSymplecticForm q x) (q - 1 + 1)) =
            formPowTwo (stdSymplecticForm q x) q := by
        simpa [hqsub] using cast_formPowTwo (W := stdSymplecticForm q x) (h := hqsub)
      have heval :
          (Eq.mp
              (show PhaseSlice q [⋀^Fin (2 * (q - 1 + 1))]→L[ℝ] ℂ =
                  PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ by
                exact congrArg (fun k => PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ) hsq)
              (formPowTwo (stdSymplecticForm q x) (q - 1 + 1)))
            (interleavedBasis q) =
          (formPowTwo (stdSymplecticForm q x) q) (interleavedBasis q) := by
        simpa using congrArg
          (fun ω : PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ => ω (interleavedBasis q))
          hcast
      rw [cast_form_apply (h := hsq)] at heval
      simpa [hqsub, hdeg, Fin.cast_cast, Fin.cast_eq_self] using heval
    have hAterm :
        (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) (q - 1 + 1))
            (fun i =>
              interleavedBasis q
                (Fin.cast
                  (by
                    simp [hqsub])
                  i)) =
          (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q)
            (interleavedBasis q) := by
      have hcast :
          Eq.mp
              (by
                apply congrArg (fun k => PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ)
                exact hsq)
              (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) (q - 1 + 1)) =
            formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q := by
        simpa [hqsub] using
          cast_formPowTwo (W := stdSymplecticForm q x + extDeriv (betaForm ψ) x) (h := hqsub)
      have heval :
          (Eq.mp
              (show PhaseSlice q [⋀^Fin (2 * (q - 1 + 1))]→L[ℝ] ℂ =
                  PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ by
                exact congrArg (fun k => PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ) hsq)
              (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) (q - 1 + 1)))
            (interleavedBasis q) =
          (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q)
            (interleavedBasis q) := by
        simpa using congrArg
          (fun ω : PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ => ω (interleavedBasis q))
          hcast
      rw [cast_form_apply (h := hsq)] at heval
      simpa [hqsub, hdeg, Fin.cast_cast, Fin.cast_eq_self] using heval
    let termOld : Fin (q - 1 + 1) → ℂ := fun a =>
      (formPowTwoTelescopeTerm
          (stdSymplecticForm q x)
          (extDeriv (betaForm ψ) x)
          (q - 1)
          a)
        (fun i => interleavedBasis q (Fin.cast hsq i))
    let termNew : Fin q → ℂ := fun a =>
      (castPhaseDegree
          (q := q)
          (by
            have ha : (a : ℕ) ≤ q - 1 := by omega
            have hsub : q - 1 - (a : ℕ) + (a : ℕ) = q - 1 := Nat.sub_add_cancel ha
            omega)
          (fun p =>
            formWedge (extDeriv (betaForm ψ) p)
              (formWedge
                (formPowTwo (stdSymplecticForm q p + extDeriv (betaForm ψ) p) (a : ℕ))
                (formPowTwo (stdSymplecticForm q p) (q - 1 - (a : ℕ))))) x)
        (fun i => interleavedBasis q (Fin.cast hdeg i))
    have hterm :
        ∀ a : Fin (q - 1 + 1), termOld a = termNew ((finCongr hqsub) a) := by
      intro a
      simp only [termOld, termNew, formPowTwoTelescopeTerm, castPhaseDegree, finCongr_apply]
      rw [cast_form_apply, cast_form_apply]
      swap
      · omega
      swap
      · omega
      refine congrArg _ ?_
      funext i
      apply congrArg (interleavedBasis q)
      apply Fin.ext
      rfl
    have hsum :
        (∑ a : Fin (q - 1 + 1), termOld a) = ∑ a : Fin q, termNew a := by
      refine Fintype.sum_equiv (finCongr hqsub) termOld termNew ?_
      exact hterm
    have htel1 :
        (∑ a : Fin (q - 1 + 1), termOld a) +
            (formPowTwo (stdSymplecticForm q x) q) (interleavedBasis q) =
          (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q)
            (interleavedBasis q) := by
      simpa [termOld, hWterm, hAterm] using htel0
    have htel2 :
        (∑ a : Fin q, termNew a) + (formPowTwo (stdSymplecticForm q x) q)
              (interleavedBasis q) =
          (formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q)
            (interleavedBasis q) := by
      rw [← hsum]
      exact htel1
    simpa [termNew] using htel2
  exact htel'

private theorem transgressionTopForm_eq_pow_diff {q : ℕ} (hq : 0 < q)
    {ψ : PhaseSlice q → ComplexCoord q}
    (hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ)
    (hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ))
    (hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p))
    (hα_split :
      extDeriv (alphaForm ψ) = fun p => stdSymplecticForm q p + extDeriv (betaForm ψ) p) :
    transgressionTopForm hq ψ =
      fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q -
        formPowTwo (stdSymplecticForm q x) q := by
  funext x
  apply topForm_eq_of_coeff_eq
  have hAx : stdSymplecticForm q x + extDeriv (betaForm ψ) x = extDeriv (alphaForm ψ) x := by
    simpa using (congrArg (fun f => f x) hα_split).symm
  have hcoeff :=
    transgressionTopForm_interleavedCoeff_eq_pow_diff hq hψ_smooth hβ_smooth hα_smooth
      hα_split x
  simpa [hAx] using hcoeff

/-! ### Public theorem block A: impossibility -/

theorem no_smooth_nonvanishing_twistedPeriodic {q : ℕ} (hq : 0 < q)
    (F : PhaseSlice q → ComplexCoord q)
    (hF_smooth : ContDiff ℝ ((⊤ : ℕ∞)) F)
    (hF_period : IsTwistedPeriodic F)
    (hF_nonzero : ∀ p, F p ≠ 0) :
    False := by
  let ψ := normalize F
  have hψ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ψ := normalize_contDiff hF_smooth hF_nonzero
  have hψ_period : IsTwistedPeriodic ψ := normalize_isTwistedPeriodic hF_period hF_nonzero
  have hψ_normSq : ∀ p, complexCoordNormSq (ψ p) = 1 := normalize_normSq_eq_one hF_nonzero
  suffices
      hEq :
        integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) =
          integralPhaseCubeTopForm (stdSymplecticTopPow q) by
    exact false_of_integral_eq_stdSymplectic_pow hq hψ_smooth hψ_normSq hEq
  clear hF_smooth hF_period hF_nonzero
  have hψ_period' : IsTwistedPeriodic ψ := hψ_period
  have hβ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (betaForm ψ) := betaForm_contDiff hψ_smooth
  have hβ_periodic : IsZPhasePeriodicForm (betaForm ψ) :=
    betaForm_periodic hψ_smooth hψ_period' hψ_normSq
  have hα_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun p => extDeriv (alphaForm ψ) p) :=
    extDeriv_contDiff (alphaForm_contDiff hψ_smooth)
  have hα_periodic : IsZPhasePeriodicForm (fun p => extDeriv (alphaForm ψ) p) :=
    extDeriv_alpha_periodic hψ_smooth hψ_period' hψ_normSq
  have hα_split := extDeriv_alpha_eq_stdSymplectic_add_extDeriv_beta (ψ := ψ) hψ_smooth
  have htrans_zero :
      integralPhaseCubeTopForm (transgressionTopForm hq ψ) = 0 :=
    transgressionTopForm_integral_eq_zero hq hβ_smooth hβ_periodic hα_smooth hα_periodic
  suffices
      htrans_coeff :
        integralPhaseCubeTopForm (transgressionTopForm hq ψ) =
          integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) -
            integralPhaseCubeTopForm (stdSymplecticTopPow q) by
    have hEq' :
        integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) -
            integralPhaseCubeTopForm (stdSymplecticTopPow q) = 0 := by
      simpa [htrans_zero] using htrans_coeff.symm
    exact sub_eq_zero.mp hEq'
  have htrans_smooth₁ : ContDiff ℝ 1 (transgressionForm ψ) :=
    (transgressionForm_contDiff hβ_smooth hα_smooth).of_le (by simp)
  have htrans_coeff_at (x : PhaseSlice q) :=
    topFormCoeff_extDeriv_eq_coordinate_sum hq (transgressionForm ψ) htrans_smooth₁ x
  have htarget_rewrite :
      integralPhaseCubeTopForm (fun x => formPowTwo (extDeriv (alphaForm ψ) x) q) =
        integralPhaseCubeTopForm
          (fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q) := by
    simp [integralPhaseCubeTopForm, topFormCoeff, hα_split]
  have htrans_zero_cast :
      integralPhaseCubeTopForm
        (Eq.mp (by dsimp [PhaseTopForm]; rw [Nat.sub_add_cancel]; omega)
          (extDeriv (transgressionForm ψ))) = 0 := by
    simpa [transgressionTopForm] using htrans_zero
  have htrans_zero_coord := htrans_zero_cast
  unfold integralPhaseCubeTopForm at htrans_zero_coord
  simp only [htrans_coeff_at] at htrans_zero_coord
  rw [htarget_rewrite]
  have htrans_form :
      transgressionTopForm hq ψ =
        fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q -
          formPowTwo (stdSymplecticForm q x) q :=
    transgressionTopForm_eq_pow_diff hq hψ_smooth hβ_smooth hα_smooth hα_split
  let f : PhaseSlice q → ℂ := fun p =>
    (formPowTwo (stdSymplecticForm q p + extDeriv (betaForm ψ) p) q) (interleavedBasis q)
  let g : PhaseSlice q → ℂ := fun p =>
    -((formPowTwo (stdSymplecticForm q p) q) (interleavedBasis q))
  have hsum_smooth :
      ContDiff ℝ ((⊤ : ℕ∞)) (fun p => stdSymplecticForm q p + extDeriv (betaForm ψ) p) := by
    exact (stdSymplecticForm_contDiff (q := q)).add (extDeriv_contDiff hβ_smooth)
  have hcube : phaseCube q = Set.Icc (0 : PhaseSlice q) 1 := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · exact ⟨fun i => (hp.1 i).1, fun i => (hp.2 i).1⟩
      · exact ⟨fun i => (hp.1 i).2, fun i => (hp.2 i).2⟩
    · intro hp
      refine ⟨?_, ?_⟩
      · intro i
        exact ⟨hp.1.1 i, hp.2.1 i⟩
      · intro i
        exact ⟨hp.1.2 i, hp.2.2 i⟩
  have hf_int :
      MeasureTheory.Integrable f
        (MeasureTheory.Measure.restrict MeasureTheory.volume (phaseCube q)) := by
    have hf_cont : Continuous f := by
      simpa [f] using
        (Differentiable.continuousAlternatingMap_apply_const
          (((ContDiff.formPowTwo hsum_smooth q).differentiable (by simp)))
          (interleavedBasis q)).continuous
    simpa [MeasureTheory.IntegrableOn] using
      (hf_cont.continuousOn.integrableOn_compact (K := phaseCube q)
        (by simpa [hcube] using (isCompact_Icc (a := (0 : PhaseSlice q)) (b := 1))))
  have hg_int :
      MeasureTheory.Integrable g
        (MeasureTheory.Measure.restrict MeasureTheory.volume (phaseCube q)) := by
    have hg_cont : Continuous g := by
      simpa [g] using
        (((Differentiable.continuousAlternatingMap_apply_const
            (((ContDiff.formPowTwo (stdSymplecticForm_contDiff (q := q)) q).differentiable
              (by simp)))
            (interleavedBasis q)).continuous).neg)
    simpa [MeasureTheory.IntegrableOn] using
      (hg_cont.continuousOn.integrableOn_compact (K := phaseCube q)
        (by simpa [hcube] using (isCompact_Icc (a := (0 : PhaseSlice q)) (b := 1))))
  calc
    integralPhaseCubeTopForm (transgressionTopForm hq ψ) =
        integralPhaseCubeTopForm
          (fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q -
            formPowTwo (stdSymplecticForm q x) q) := by
      simpa using congrArg integralPhaseCubeTopForm htrans_form
    _ =
        integralPhaseCubeTopForm
            (fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q) -
          integralPhaseCubeTopForm (fun x => formPowTwo (stdSymplecticForm q x) q) := by
      calc
        (∫ p in phaseCube q, f p + g p) =
            (∫ p in phaseCube q, f p) + ∫ p in phaseCube q, g p := by
          exact MeasureTheory.integral_add hf_int hg_int
        _ =
            integralPhaseCubeTopForm
                (fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q) +
              -∫ p in phaseCube q, (formPowTwo (stdSymplecticForm q p) q) (interleavedBasis q) := by
          rw [MeasureTheory.integral_neg]
          rfl
        _ =
            integralPhaseCubeTopForm
                (fun x => formPowTwo (stdSymplecticForm q x + extDeriv (betaForm ψ) x) q) -
              integralPhaseCubeTopForm (fun x => formPowTwo (stdSymplecticForm q x) q) := by
          rfl

end Project
end SchwartzGaborFrames
