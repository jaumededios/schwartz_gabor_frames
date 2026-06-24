/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.PositiveStandardConstruction
import SchwartzGaborFrames.Project.FiniteIndexCriterion.GenericCoefficients
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Project/FiniteIndexCriterion/CoefficientSelection

Coefficient-selection infrastructure for the positive standard construction.

The full M1 coefficient theorem removes the union of finitely many lower-dimensional bad charts in
the coefficient space.  This file starts that step with a wrapper specialized to the actual source
and target spaces used by the coefficient argument.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Determinants of finite square matrices are smooth when all entries are smooth. -/
theorem contDiff_matrix_det_of_entries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ∞} (A : E → Matrix ι ι ℂ)
    (hA : ∀ i j, ContDiff ℝ n (fun x => A x i j)) :
    ContDiff ℝ n (fun x => (A x).det) := by
  have hsum : ContDiff ℝ n
      (fun x => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∏ i : ι, A x (σ i) i) := by
    fun_prop
  simpa [Matrix.det_apply'] using hsum

/-- The finite-dimensional inequality for the M1 bad charts, expressed as a `finrank` statement
for the actual source and coefficient spaces.

The chart source consists of a phase-space point and `r` free vectors in the complex
`K - N`-dimensional kernel coordinates.  The target is the full `r × K` complex coefficient
space. -/
theorem coefficient_bad_chart_finrank_lt {d r N K : ℕ}
    (hgt : d < r * N) (hK : N ≤ K) :
    Module.finrank ℝ (PhaseSpace d × (Fin r → Fin (K - N) → ℂ)) <
      Module.finrank ℝ (Fin r → Fin K → ℂ) := by
  have hsrc :
      Module.finrank ℝ (PhaseSpace d × (Fin r → Fin (K - N) → ℂ)) =
        2 * d + 2 * r * (K - N) := by
    rw [Module.finrank_prod]
    rw [Module.finrank_prod]
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    ring
  have htgt : Module.finrank ℝ (Fin r → Fin K → ℂ) = 2 * r * K := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    ring
  rw [hsrc, htgt]
  simpa using coefficient_bad_chart_dimension_lt (d := d) (r := r) (N := N) (K := K) hgt hK

/-- A finite family of smooth M1 bad charts has dense-complement image in coefficient space.

This is the coefficient-space specialization of
`finite_contDiffOn_open_images_dense_compl_of_finrank_lt`.  The remaining full M1 step is to
construct the finite chart family from the surjective minor cover and prove that every bad
coefficient lies in one of these images. -/
theorem coefficient_bad_charts_dense_compl {ι : Type*} [Finite ι] {d r N K : ℕ}
    (hgt : d < r * N) (hK : N ≤ K)
    (U : ι → Set (PhaseSpace d × (Fin r → Fin (K - N) → ℂ)))
    (hU : ∀ i, IsOpen (U i))
    (G : ι →
      PhaseSpace d × (Fin r → Fin (K - N) → ℂ) → (Fin r → Fin K → ℂ))
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) (U i)) :
    Dense (⋃ i : ι, G i '' U i)ᶜ :=
  finite_contDiffOn_open_images_dense_compl_of_finrank_lt
    (coefficient_bad_chart_finrank_lt (d := d) (r := r) (N := N) (K := K) hgt hK)
    U hU G hG

/-- A surjective finite column-combination map contains an invertible square minor.

This is the algebraic minor-extraction step used in M1: if the `K` columns of an
`N × K` complex matrix span the whole `N`-dimensional target, then some `N` of them form a
nonzero-determinant square matrix. -/
theorem exists_minor_det_ne_zero_of_surjective {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (hsurj : Function.Surjective
      (fun a : Fin K → ℂ => fun j : Fin N => ∑ k : Fin K, a k * A j k)) :
    ∃ e : Fin N ↪ Fin K, (Matrix.of fun j i => A j (e i)).det ≠ 0 := by
  classical
  by_cases hN : N = 0
  · subst N
    refine ⟨{ toFun := fun i : Fin 0 => Fin.elim0 i, inj' := ?_ }, ?_⟩
    · intro i
      exact Fin.elim0 i
    · simp
  let v : Fin K → (Fin N → ℂ) := fun k j => A j k
  have hsurj_lc : Function.Surjective (Fintype.linearCombination ℂ v) := by
    intro y
    obtain ⟨a, ha⟩ := hsurj y
    refine ⟨a, ?_⟩
    ext j
    simpa [Fintype.linearCombination_apply, v, Pi.smul_apply] using congr_fun ha j
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    exact (span_range_eq_top_iff_surjective_fintypeLinearCombination (R := ℂ) (v := v)).mpr
      hsurj_lc
  obtain ⟨κ, a, ha_inj, hspan_sel, hli⟩ := exists_linearIndependent' (K := ℂ) v
  haveI : Finite κ := Finite.of_injective a ha_inj
  haveI : Fintype κ := Fintype.ofFinite κ
  have hspan_sel_top : Submodule.span ℂ (Set.range (v ∘ a)) = ⊤ := by
    rw [hspan_sel, hspan]
  have hκcard : Fintype.card κ = N := by
    have hfin :
        Module.finrank ℂ (Submodule.span ℂ (Set.range (v ∘ a))) = Fintype.card κ :=
      finrank_span_eq_card hli
    have htop : Module.finrank ℂ (Submodule.span ℂ (Set.range (v ∘ a))) = N := by
      rw [hspan_sel_top]
      simp [finrank_top, Module.finrank_fintype_fun_eq_card]
    exact hfin.symm.trans htop
  have hκnat : Nat.card κ = N := by
    simpa [Nat.card_eq_fintype_card] using hκcard
  let ek : κ ≃ Fin N := Finite.equivFinOfCardEq hκnat
  let e : Fin N ↪ Fin K :=
    { toFun := fun i => a (ek.symm i)
      inj' := by
        intro i j hij
        exact ek.symm.injective (ha_inj hij) }
  refine ⟨e, ?_⟩
  let vsel : Fin N → (Fin N → ℂ) := fun i => v (a (ek.symm i))
  have hli_sel : LinearIndependent ℂ vsel := hli.comp ek.symm ek.symm.injective
  have hspan_sel_fin : Submodule.span ℂ (Set.range vsel) = ⊤ := by
    have hrange : Set.range vsel = Set.range (v ∘ a) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨ek.symm i, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨ek q, by simp [vsel]⟩
    rw [hrange, hspan_sel_top]
  have hunit : IsUnit ((Pi.basisFun ℂ (Fin N)).det vsel) := by
    exact (Module.Basis.is_basis_iff_det (Pi.basisFun ℂ (Fin N))).mp
      ⟨hli_sel, hspan_sel_fin⟩
  have hdet_vsel : (Matrix.of vsel).det ≠ 0 := by
    simpa [Pi.basisFun_det_apply] using hunit.ne_zero
  have htranspose :
      Matrix.transpose (Matrix.of fun j i => A j (e i)) = Matrix.of vsel := by
    ext i j
    simp [e, vsel, v]
  have hdet_eq : (Matrix.of fun j i => A j (e i)).det = (Matrix.of vsel).det := by
    rw [← Matrix.det_transpose, htranspose]
  exact hdet_eq.symm ▸ hdet_vsel

/-- Specialized minor extraction for the coefficient-evaluation matrix at one phase-space point. -/
theorem exists_coefficient_eval_minor_det_ne_zero_of_surjective {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ) (x : PhaseSpace d)
    (hsurj : Function.Surjective
      (fun a : Fin K → ℂ => fun j : Fin N => ∑ k : Fin K, a k * φ k (x - reps j))) :
    ∃ e : Fin N ↪ Fin K, (Matrix.of fun j i => φ (e i) (x - reps j)).det ≠ 0 := by
  simpa using
    exists_minor_det_ne_zero_of_surjective
      (A := Matrix.of fun j k => φ k (x - reps j)) hsurj

/-- The complement of the image of an `N`-minor inside `Fin K`, indexed by `Fin (K - N)`. -/
def minorComplementEquiv {N K : ℕ} (e : Fin N ↪ Fin K) :
    {k : Fin K // k ∉ Set.range e} ≃ Fin (K - N) := by
  classical
  refine Fintype.equivFinOfCardEq ?_
  rw [Fintype.card_subtype_compl (fun k : Fin K => k ∈ Set.range e)]
  rw [Fintype.card_range e]
  simp

/-- The complementary `K - N` column indices associated to a selected `N`-minor. -/
def minorComplementIndex {N K : ℕ} (e : Fin N ↪ Fin K) :
    Fin (K - N) → Fin K :=
  fun q => ((minorComplementEquiv e).symm q).1

theorem minorComplementIndex_not_mem_range {N K : ℕ} (e : Fin N ↪ Fin K)
    (q : Fin (K - N)) : minorComplementIndex e q ∉ Set.range e :=
  ((minorComplementEquiv e).symm q).2

theorem exists_minorComplementIndex_of_not_mem_range {N K : ℕ} (e : Fin N ↪ Fin K)
    {k : Fin K} (hk : k ∉ Set.range e) :
    ∃ q : Fin (K - N), minorComplementIndex e q = k := by
  refine ⟨minorComplementEquiv e ⟨k, hk⟩, ?_⟩
  simp [minorComplementIndex]

theorem minorComplementIndex_injective {N K : ℕ} (e : Fin N ↪ Fin K) :
    Function.Injective (minorComplementIndex e) := by
  intro q q' h
  apply (minorComplementEquiv e).symm.injective
  exact Subtype.ext h

/-- The selected minor indices together with their complement enumerate all column indices. -/
def minorSplitEquiv {N K : ℕ} (e : Fin N ↪ Fin K) :
    (Fin N ⊕ Fin (K - N)) ≃ Fin K := by
  classical
  refine Equiv.ofBijective (Sum.elim e (minorComplementIndex e)) ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | inl i =>
        cases b with
        | inl i' =>
            exact congrArg Sum.inl (e.injective hab)
        | inr q =>
            change e i = minorComplementIndex e q at hab
            exfalso
            exact minorComplementIndex_not_mem_range e q ⟨i, hab⟩
    | inr q =>
        cases b with
        | inl i =>
            change minorComplementIndex e q = e i at hab
            exfalso
            exact minorComplementIndex_not_mem_range e q ⟨i, hab.symm⟩
        | inr q' =>
            exact congrArg Sum.inr (minorComplementIndex_injective e hab)
  · intro k
    by_cases hk : k ∈ Set.range e
    · refine ⟨Sum.inl (Classical.choose hk), ?_⟩
      exact Classical.choose_spec hk
    · obtain ⟨q, hq⟩ := exists_minorComplementIndex_of_not_mem_range e hk
      exact ⟨Sum.inr q, hq⟩

@[simp]
theorem minorSplitEquiv_apply_inl {N K : ℕ} (e : Fin N ↪ Fin K) (i : Fin N) :
    minorSplitEquiv e (Sum.inl i) = e i :=
  rfl

@[simp]
theorem minorSplitEquiv_apply_inr {N K : ℕ} (e : Fin N ↪ Fin K) (q : Fin (K - N)) :
    minorSplitEquiv e (Sum.inr q) = minorComplementIndex e q :=
  rfl

theorem sum_eq_sum_minor_split {N K : ℕ} (e : Fin N ↪ Fin K) (F : Fin K → ℂ) :
    (∑ k : Fin K, F k) =
      (∑ i : Fin N, F (e i)) + ∑ q : Fin (K - N), F (minorComplementIndex e q) := by
  classical
  calc
    (∑ k : Fin K, F k) =
        ∑ a : Fin N ⊕ Fin (K - N), F (minorSplitEquiv e a) := by
          exact (Fintype.sum_equiv (minorSplitEquiv e)
            (fun a : Fin N ⊕ Fin (K - N) => F (minorSplitEquiv e a)) F
            (fun _ => rfl)).symm
    _ = (∑ i : Fin N, F (e i)) + ∑ q : Fin (K - N), F (minorComplementIndex e q) := by
          rw [Fintype.sum_sum_type]
          simp

/-- The selected square minor of the coefficient-evaluation matrix. -/
def coefficientEvalMinorMatrix {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j i => φ (e i) (x - reps j)

theorem coefficientEvalMinorMatrix_det_contDiff {d r N K : ℕ} {n : ℕ∞}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (hφ : ∀ k, ContDiff ℝ n (φ k)) :
    ContDiff ℝ n
      (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
        (coefficientEvalMinorMatrix reps φ e p.1).det) := by
  apply contDiff_matrix_det_of_entries
  intro j i
  dsimp [coefficientEvalMinorMatrix]
  fun_prop

theorem coefficientEvalMinorMatrix_adjugate_contDiff {d r N K : ℕ} {n : ℕ∞}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (i j : Fin N) (hφ : ∀ k, ContDiff ℝ n (φ k)) :
    ContDiff ℝ n
      (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
        (coefficientEvalMinorMatrix reps φ e p.1).adjugate i j) := by
  rw [show
      (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
        (coefficientEvalMinorMatrix reps φ e p.1).adjugate i j) =
      (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
        (Matrix.updateRow (coefficientEvalMinorMatrix reps φ e p.1) j
          (@Pi.single (Fin N) (fun _ => ℂ) _ _ i (1 : ℂ))).det) by
        funext p
        rw [Matrix.adjugate_apply]]
  apply contDiff_matrix_det_of_entries
  intro a b
  by_cases ha : a = j
  · simpa [Matrix.updateRow_apply, ha] using
      (contDiff_const
        (𝕜 := ℝ)
        (E := PhaseSpace d × (Fin r → Fin (K - N) → ℂ))
        (F := ℂ)
        (n := n)
        (c := (@Pi.single (Fin N) (fun _ => ℂ) _ _ i (1 : ℂ) b)))
  · have hentry : ContDiff ℝ n
        (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
          φ (e b) (p.1 - reps a)) := by
      fun_prop
    simpa [Matrix.updateRow_apply, ha, coefficientEvalMinorMatrix] using hentry

/-- The complementary columns of the coefficient-evaluation matrix. -/
def coefficientEvalFreeMatrix {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) : Matrix (Fin N) (Fin (K - N)) ℂ :=
  Matrix.of fun j q => φ (minorComplementIndex e q) (x - reps j)

/-- Open domain of the minor chart: points where the selected minor is invertible. -/
def coefficientMinorDomain {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) : Set (PhaseSpace d × (Fin r → Fin (K - N) → ℂ)) :=
  {p | (coefficientEvalMinorMatrix reps φ e p.1).det ≠ 0}

theorem coefficientMinorDomain_isOpen {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (hφ_cont : ∀ k, Continuous (φ k)) :
    IsOpen (coefficientMinorDomain (r := r) reps φ e) := by
  classical
  let detFun : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) → ℂ :=
    fun p => (coefficientEvalMinorMatrix reps φ e p.1).det
  have hdet_cont : Continuous detFun := by
    dsimp [detFun, coefficientEvalMinorMatrix]
    have hsum_cont : Continuous
        (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
          ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
            ∏ i : Fin N, φ (e i) (p.1 - reps (σ i))) := by
      fun_prop
    simpa [Matrix.det_apply'] using hsum_cont
  have hclosed : IsClosed (detFun ⁻¹' ({0} : Set ℂ)) :=
    isClosed_singleton.preimage hdet_cont
  have hdomain :
      coefficientMinorDomain (r := r) reps φ e = (detFun ⁻¹' ({0} : Set ℂ))ᶜ := by
    ext p
    simp [coefficientMinorDomain, detFun]
  rw [hdomain]
  exact hclosed.isOpen_compl

/-- The selected coefficient coordinates solved from the free coordinates for one row. -/
def coefficientMinorSelected {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) (free : Fin (K - N) → ℂ) :
    Fin N → ℂ :=
  -(Matrix.mulVec ((coefficientEvalMinorMatrix reps φ e x)⁻¹)
    (Matrix.mulVec (coefficientEvalFreeMatrix reps φ e x) free))

/-- The same selected coordinates, written as an adjugate-over-determinant rational formula. -/
def coefficientMinorSelectedRational {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) (free : Fin (K - N) → ℂ) :
    Fin N → ℂ :=
  fun i =>
    -∑ j : Fin N,
      ((coefficientEvalMinorMatrix reps φ e x).det)⁻¹ *
        (coefficientEvalMinorMatrix reps φ e x).adjugate i j *
          (∑ q : Fin (K - N), φ (minorComplementIndex e q) (x - reps j) * free q)

theorem coefficientMinorSelected_eq_rational_of_det_ne_zero {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) (free : Fin (K - N) → ℂ)
    (hdet : (coefficientEvalMinorMatrix reps φ e x).det ≠ 0) :
    coefficientMinorSelected reps φ e x free =
      coefficientMinorSelectedRational reps φ e x free := by
  classical
  funext i
  let B := coefficientEvalMinorMatrix reps φ e x
  let y := Matrix.mulVec (coefficientEvalFreeMatrix reps φ e x) free
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  simp only [coefficientMinorSelected, Matrix.nonsing_inv_apply B hunit,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec, coefficientEvalFreeMatrix,
    Matrix.mulVec_mulVec, Matrix.smul_mul, Pi.neg_apply, Matrix.mulVec, _root_.dotProduct,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, mul_assoc, coefficientMinorSelectedRational, neg_inj, B]
  rw [Finset.sum_comm]

theorem coefficientMinorSelected_contDiffOn {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (l : Fin r) (i : Fin N) :
    ContDiffOn ℝ 1
      (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
        coefficientMinorSelected reps φ e p.1 (p.2 l) i)
      (coefficientMinorDomain (r := r) reps φ e) := by
  classical
  let U := coefficientMinorDomain (r := r) reps φ e
  let detFun : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) → ℂ :=
    fun p => (coefficientEvalMinorMatrix reps φ e p.1).det
  have hle_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    simp
  have hdet_cd : ContDiffOn ℝ 1 detFun U := by
    exact ((coefficientEvalMinorMatrix_det_contDiff (r := r) reps φ e hφ).of_le hle_top).contDiffOn
  have hdet_inv : ContDiffOn ℝ 1 (fun p => (detFun p)⁻¹) U :=
    hdet_cd.inv fun p hp => hp
  have hadj_cd : ∀ j : Fin N,
      ContDiffOn ℝ 1
        (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
          (coefficientEvalMinorMatrix reps φ e p.1).adjugate i j) U := by
    intro j
    exact ((coefficientEvalMinorMatrix_adjugate_contDiff (r := r) reps φ e i j hφ).of_le
      hle_top).contDiffOn
  have hfree_cd : ∀ j : Fin N,
      ContDiffOn ℝ 1
        (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
          ∑ q : Fin (K - N), φ (minorComplementIndex e q) (p.1 - reps j) * p.2 l q) U := by
    intro j
    have hglobal : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
          ∑ q : Fin (K - N), φ (minorComplementIndex e q) (p.1 - reps j) * p.2 l q) := by
      fun_prop
    exact (hglobal.of_le hle_top).contDiffOn
  have hrat : ContDiffOn ℝ 1
      (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
        coefficientMinorSelectedRational reps φ e p.1 (p.2 l) i) U := by
    simp only [coefficientMinorSelectedRational]
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro j _hj
    exact (hdet_inv.mul (hadj_cd j)).mul (hfree_cd j)
  refine hrat.congr ?_
  intro p hp
  exact congr_fun
    (coefficientMinorSelected_eq_rational_of_det_ne_zero reps φ e p.1 (p.2 l) hp) i

/-- The solved selected coordinates cancel the free-column contribution. -/
theorem coefficientEvalMinorMatrix_mulVec_selected {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) (free : Fin (K - N) → ℂ)
    (hdet : (coefficientEvalMinorMatrix reps φ e x).det ≠ 0) :
    Matrix.mulVec (coefficientEvalMinorMatrix reps φ e x)
      (coefficientMinorSelected reps φ e x free) =
        -Matrix.mulVec (coefficientEvalFreeMatrix reps φ e x) free := by
  let B := coefficientEvalMinorMatrix reps φ e x
  let y := Matrix.mulVec (coefficientEvalFreeMatrix reps φ e x) free
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  change Matrix.mulVec B (-(Matrix.mulVec B⁻¹ y)) = -y
  rw [Matrix.mulVec_neg]
  have hmain : Matrix.mulVec B (Matrix.mulVec B⁻¹ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
  simp [hmain]

/-- The coefficient bad-chart map attached to an invertible minor. -/
def coefficientMinorChart {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) :
    PhaseSpace d × (Fin r → Fin (K - N) → ℂ) → Fin r → Fin K → ℂ :=
  fun p l k =>
    if hk : k ∈ Set.range e then
      coefficientMinorSelected reps φ e p.1 (p.2 l) (Classical.choose hk)
    else
      p.2 l (Classical.choose (exists_minorComplementIndex_of_not_mem_range e hk))

theorem coefficientMinorChart_apply_selected {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K)
    (p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ)) (l : Fin r) (i : Fin N) :
    coefficientMinorChart reps φ e p l (e i) =
      coefficientMinorSelected reps φ e p.1 (p.2 l) i := by
  classical
  unfold coefficientMinorChart
  let hk : e i ∈ Set.range e := ⟨i, rfl⟩
  rw [dif_pos hk]
  simp

theorem coefficientMinorChart_apply_free {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K)
    (p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ)) (l : Fin r) (q : Fin (K - N)) :
    coefficientMinorChart reps φ e p l (minorComplementIndex e q) = p.2 l q := by
  classical
  unfold coefficientMinorChart
  let hnot : minorComplementIndex e q ∉ Set.range e := minorComplementIndex_not_mem_range e q
  rw [dif_neg hnot]
  have hchoose :
      Classical.choose (exists_minorComplementIndex_of_not_mem_range e hnot) = q := by
    apply minorComplementIndex_injective e
    exact Classical.choose_spec (exists_minorComplementIndex_of_not_mem_range e hnot)
  simp [hchoose]

theorem coefficientMinorChart_contDiffOn {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) :
    ContDiffOn ℝ 1 (coefficientMinorChart reps φ e)
      (coefficientMinorDomain (r := r) reps φ e) := by
  classical
  let U := coefficientMinorDomain (r := r) reps φ e
  have hle_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    simp
  rw [contDiffOn_pi]
  intro l
  rw [contDiffOn_pi]
  intro k
  by_cases hk : k ∈ Set.range e
  · have hcoord :=
      coefficientMinorSelected_contDiffOn reps φ e hφ l (Classical.choose hk)
    refine hcoord.congr ?_
    intro p _hp
    simp [coefficientMinorChart, hk]
  · have hfree_global : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) =>
          p.2 l (Classical.choose (exists_minorComplementIndex_of_not_mem_range e hk))) := by
      fun_prop
    refine (hfree_global.of_le hle_top).contDiffOn.congr ?_
    intro p _hp
    simp [coefficientMinorChart, hk]

/-- On its minor domain, the chart produces coefficients with a common zero at the base point. -/
theorem coefficientMinorChart_eval_zero {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K)
    (p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ))
    (hp : p ∈ coefficientMinorDomain (r := r) reps φ e)
    (l : Fin r) (j : Fin N) :
    (∑ k : Fin K, coefficientMinorChart reps φ e p l k * φ k (p.1 - reps j)) = 0 := by
  classical
  let x := p.1
  let free : Fin (K - N) → ℂ := p.2 l
  let selected : Fin N → ℂ := coefficientMinorSelected reps φ e x free
  have hcancel_matrix :=
    coefficientEvalMinorMatrix_mulVec_selected reps φ e x free hp
  have hcancel_at_j :
      (∑ i : Fin N, selected i * φ (e i) (x - reps j)) +
        (∑ q : Fin (K - N), free q * φ (minorComplementIndex e q) (x - reps j)) = 0 := by
    have h := congr_fun hcancel_matrix j
    have h' :
        (∑ i : Fin N, selected i * φ (e i) (x - reps j)) =
          -(∑ q : Fin (K - N), free q * φ (minorComplementIndex e q) (x - reps j)) := by
      simpa [selected, free, x, Matrix.mulVec, coefficientEvalMinorMatrix,
        coefficientEvalFreeMatrix, _root_.dotProduct, mul_comm] using h
    rw [h']
    simp
  let F : Fin K → ℂ := fun k => coefficientMinorChart reps φ e p l k * φ k (p.1 - reps j)
  have hsplit :
      (∑ k : Fin K, F k) =
        (∑ i : Fin N, F (e i)) + ∑ q : Fin (K - N), F (minorComplementIndex e q) := by
    calc
      (∑ k : Fin K, F k) =
          ∑ a : Fin N ⊕ Fin (K - N), F (minorSplitEquiv e a) := by
            exact (Fintype.sum_equiv (minorSplitEquiv e)
              (fun a : Fin N ⊕ Fin (K - N) => F (minorSplitEquiv e a)) F
              (fun _ => rfl)).symm
      _ = (∑ i : Fin N, F (e i)) + ∑ q : Fin (K - N), F (minorComplementIndex e q) := by
            rw [Fintype.sum_sum_type]
            simp
  rw [show (∑ k : Fin K,
      coefficientMinorChart reps φ e p l k * φ k (p.1 - reps j)) = ∑ k : Fin K, F k by rfl]
  rw [hsplit]
  simpa [F, selected, free, x, coefficientMinorChart_apply_selected,
    coefficientMinorChart_apply_free] using hcancel_at_j

/-- The selected coordinates solved by an invertible minor agree with any coefficient row that
already satisfies the zero equations with the same complementary coordinates. -/
theorem coefficientMinorSelected_eq_of_common_zero {d N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) (c : Fin K → ℂ)
    (hdet : (coefficientEvalMinorMatrix reps φ e x).det ≠ 0)
    (hzero : ∀ j : Fin N, ∑ k : Fin K, c k * φ k (x - reps j) = 0) :
    coefficientMinorSelected reps φ e x (fun q => c (minorComplementIndex e q)) =
      fun i => c (e i) := by
  classical
  let B := coefficientEvalMinorMatrix reps φ e x
  let C := coefficientEvalFreeMatrix reps φ e x
  let free : Fin (K - N) → ℂ := fun q => c (minorComplementIndex e q)
  let selected : Fin N → ℂ := coefficientMinorSelected reps φ e x free
  let csel : Fin N → ℂ := fun i => c (e i)
  have hselected_cancel : Matrix.mulVec B selected = -Matrix.mulVec C free := by
    simpa [B, C, selected, free] using
      coefficientEvalMinorMatrix_mulVec_selected reps φ e x free hdet
  have hc_cancel : Matrix.mulVec B csel = -Matrix.mulVec C free := by
    ext j
    have hz := hzero j
    rw [sum_eq_sum_minor_split e (fun k : Fin K => c k * φ k (x - reps j))] at hz
    simpa [B, C, csel, free, Matrix.mulVec, coefficientEvalMinorMatrix,
      coefficientEvalFreeMatrix, _root_.dotProduct, mul_comm] using
      (eq_neg_of_add_eq_zero_left hz)
  have hmul_eq : Matrix.mulVec B selected = Matrix.mulVec B csel := by
    rw [hselected_cancel, hc_cancel]
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  have hleft_selected : Matrix.mulVec B⁻¹ (Matrix.mulVec B selected) = selected := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
  have hleft_csel : Matrix.mulVec B⁻¹ (Matrix.mulVec B csel) = csel := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
  calc
    selected = Matrix.mulVec B⁻¹ (Matrix.mulVec B selected) := hleft_selected.symm
    _ = Matrix.mulVec B⁻¹ (Matrix.mulVec B csel) := by rw [hmul_eq]
    _ = csel := hleft_csel

/-- A coefficient family with a common zero at `x` is represented by any chart whose minor is
invertible at `x`, using the complementary coordinates as chart parameters. -/
theorem coefficientMinorChart_eq_of_common_zero {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (e : Fin N ↪ Fin K) (x : PhaseSpace d) (c : Fin r → Fin K → ℂ)
    (hdet : (coefficientEvalMinorMatrix reps φ e x).det ≠ 0)
    (hzero : ∀ l : Fin r, ∀ j : Fin N,
      ∑ k : Fin K, c l k * φ k (x - reps j) = 0) :
    coefficientMinorChart reps φ e
      (x, fun l q => c l (minorComplementIndex e q)) = c := by
  classical
  funext l k
  by_cases hk : k ∈ Set.range e
  · rcases hk with ⟨i, rfl⟩
    rw [coefficientMinorChart_apply_selected]
    have hsel := coefficientMinorSelected_eq_of_common_zero reps φ e x (c l) hdet (hzero l)
    exact congr_fun hsel i
  · obtain ⟨q, hq⟩ := exists_minorComplementIndex_of_not_mem_range e hk
    rw [← hq, coefficientMinorChart_apply_free]

/-- Surjectivity of the coefficient-evaluation map gives a finite minor-chart cover of the bad set.

This is the main algebraic coverage statement for M1.  It does not assert yet that the chart
domains are open or that the charts are smooth; those are the remaining analytic regularity inputs
needed by the dense-complement argument. -/
theorem coefficient_bad_subset_minor_charts_of_surjective {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d) (φ : Fin K → PhaseSpace d → ℂ)
    (hsurj : ∀ x : PhaseSpace d,
      Function.Surjective fun a : Fin K → ℂ =>
        fun j : Fin N => ∑ k : Fin K, a k * φ k (x - reps j)) :
    {c : Fin r → Fin K → ℂ |
      ∃ x : PhaseSpace d,
        ∀ l : Fin r, ∀ j : Fin N,
          (∑ k : Fin K, c l k * φ k (x - reps j)) = 0} ⊆
      ⋃ e : Fin N ↪ Fin K,
        coefficientMinorChart reps φ e '' coefficientMinorDomain (r := r) reps φ e := by
  classical
  intro c hc
  rcases hc with ⟨x, hzero⟩
  obtain ⟨e, hdet⟩ :=
    exists_coefficient_eval_minor_det_ne_zero_of_surjective reps φ x (hsurj x)
  refine Set.mem_iUnion.mpr ⟨e, ?_⟩
  let p : PhaseSpace d × (Fin r → Fin (K - N) → ℂ) :=
    (x, fun l q => c l (minorComplementIndex e q))
  refine ⟨p, hdet, ?_⟩
  exact coefficientMinorChart_eq_of_common_zero reps φ e x c hdet hzero

/-- If at every phase-space point at least one coefficient-weighted orbit sample is nonzero, then
the shifted coefficient energy is strictly positive everywhere.

This is the final elementary bridge from "outside the bad coefficient set" to the positivity
hypothesis used by `exists_standard_cz_parseval_frame_of_coefficients_no_common_zero`. -/
theorem coefficient_orbit_energy_pos_of_exists_nonzero {d r N K : ℕ}
    (reps : Fin N → PhaseSpace d)
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ)
    (hnonzero :
      ∀ x : PhaseSpace d,
        ∃ l : Fin r, ∃ j : Fin N,
          (∑ k : Fin K, c l k * φ k (x - reps j)) ≠ 0) :
    ∀ x : PhaseSpace d,
      0 < ∑ l : Fin r, ∑ j : Fin N,
        ‖∑ k : Fin K, c l k * φ k (x - reps j)‖ ^ 2 := by
  intro x
  rcases hnonzero x with ⟨l₀, j₀, hval_ne⟩
  let term : Fin r → Fin N → ℝ :=
    fun l j => ‖∑ k : Fin K, c l k * φ k (x - reps j)‖ ^ 2
  have hterm_nonneg : ∀ l j, 0 ≤ term l j := fun l j => sq_nonneg _
  have hterm_pos : 0 < term l₀ j₀ := by
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hval_ne)
  have hinner_pos : 0 < ∑ j : Fin N, term l₀ j := by
    exact hterm_pos.trans_le
      (Finset.single_le_sum (fun j _ => hterm_nonneg l₀ j) (Finset.mem_univ j₀))
  have hinner_nonneg : ∀ l : Fin r, 0 ≤ ∑ j : Fin N, term l j := by
    intro l
    exact Finset.sum_nonneg fun j _ => hterm_nonneg l j
  exact hinner_pos.trans_le
    (Finset.single_le_sum (fun l _ => hinner_nonneg l) (Finset.mem_univ l₀))

/-- Conditional coefficient selection from a finite bad-chart cover.

Once the analytic/minor construction supplies finitely many smooth charts whose images contain all
coefficients admitting a common zero on the representative orbit, the dense-complement argument
produces coefficients with strictly positive shifted orbit energy. -/
theorem exists_coefficients_no_common_zero_orbit_of_bad_chart_cover
    {ι : Type*} [Finite ι] {d r N K : ℕ}
    (hgt : d < r * N) (hK : N ≤ K)
    (reps : Fin N → PhaseSpace d)
    (φ : Fin K → PhaseSpace d → ℂ)
    (U : ι → Set (PhaseSpace d × (Fin r → Fin (K - N) → ℂ)))
    (hU : ∀ i, IsOpen (U i))
    (G : ι →
      PhaseSpace d × (Fin r → Fin (K - N) → ℂ) → (Fin r → Fin K → ℂ))
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) (U i))
    (hbad_subset :
      {c : Fin r → Fin K → ℂ |
        ∃ x : PhaseSpace d,
          ∀ l : Fin r, ∀ j : Fin N,
            (∑ k : Fin K, c l k * φ k (x - reps j)) = 0} ⊆
        ⋃ i : ι, G i '' U i) :
    ∃ c : Fin r → Fin K → ℂ,
      ∀ x : PhaseSpace d,
        0 < ∑ l : Fin r, ∑ j : Fin N,
          ‖∑ k : Fin K, c l k * φ k (x - reps j)‖ ^ 2 := by
  classical
  let badCharts : Set (Fin r → Fin K → ℂ) := ⋃ i : ι, G i '' U i
  have hdense : Dense badChartsᶜ := by
    simpa [badCharts] using
      coefficient_bad_charts_dense_compl (ι := ι) (d := d) (r := r) (N := N) (K := K)
        hgt hK U hU G hG
  obtain ⟨c, hc_badCharts, _⟩ :=
    hdense.exists_mem_open (U := Set.univ) isOpen_univ (Set.univ_nonempty)
  have hnonzero :
      ∀ x : PhaseSpace d,
        ∃ l : Fin r, ∃ j : Fin N,
          (∑ k : Fin K, c l k * φ k (x - reps j)) ≠ 0 := by
    intro x
    by_contra hnot
    have hall_zero :
        ∀ l : Fin r, ∀ j : Fin N,
          (∑ k : Fin K, c l k * φ k (x - reps j)) = 0 := by
      intro l j
      by_contra hne
      exact hnot ⟨l, j, hne⟩
    exact hc_badCharts (hbad_subset ⟨x, hall_zero⟩)
  exact ⟨c, coefficient_orbit_energy_pos_of_exists_nonzero reps φ c hnonzero⟩

/-- Coefficient selection reduced to regularity of the finite minor charts. -/
theorem exists_coefficients_no_common_zero_orbit_of_surjective_minor_charts
    {d r N K : ℕ}
    (hgt : d < r * N) (hK : N ≤ K)
    (reps : Fin N → PhaseSpace d)
    (φ : Fin K → PhaseSpace d → ℂ)
    (hsurj : ∀ x : PhaseSpace d,
      Function.Surjective fun a : Fin K → ℂ =>
        fun j : Fin N => ∑ k : Fin K, a k * φ k (x - reps j))
    (hU : ∀ e : Fin N ↪ Fin K, IsOpen (coefficientMinorDomain (r := r) reps φ e))
    (hG : ∀ e : Fin N ↪ Fin K,
      ContDiffOn ℝ 1 (coefficientMinorChart reps φ e)
        (coefficientMinorDomain (r := r) reps φ e)) :
    ∃ c : Fin r → Fin K → ℂ,
      ∀ x : PhaseSpace d,
        0 < ∑ l : Fin r, ∑ j : Fin N,
          ‖∑ k : Fin K, c l k * φ k (x - reps j)‖ ^ 2 := by
  classical
  exact exists_coefficients_no_common_zero_orbit_of_bad_chart_cover
    (ι := Fin N ↪ Fin K) hgt hK reps φ
    (fun e => coefficientMinorDomain (r := r) reps φ e) hU
    (fun e => coefficientMinorChart reps φ e) hG
    (coefficient_bad_subset_minor_charts_of_surjective reps φ hsurj)

/-- The M1 coefficient-selection theorem for a smooth globally surjective witness family. -/
theorem exists_coefficients_no_common_zero_orbit
    {d r N K : ℕ}
    (hgt : d < r * N) (hK : N ≤ K)
    (reps : Fin N → PhaseSpace d)
    (φ : Fin K → PhaseSpace d → ℂ)
    (hφ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (hsurj : ∀ x : PhaseSpace d,
      Function.Surjective fun a : Fin K → ℂ =>
        fun j : Fin N => ∑ k : Fin K, a k * φ k (x - reps j)) :
    ∃ c : Fin r → Fin K → ℂ,
      ∀ x : PhaseSpace d,
        0 < ∑ l : Fin r, ∑ j : Fin N,
          ‖∑ k : Fin K, c l k * φ k (x - reps j)‖ ^ 2 := by
  exact exists_coefficients_no_common_zero_orbit_of_surjective_minor_charts
    hgt hK reps φ hsurj
    (fun e => coefficientMinorDomain_isOpen reps φ e (fun k => (hφ k).continuous))
    (fun e => coefficientMinorChart_contDiffOn reps φ e hφ)

/-- M1: the positive standard construction for every finite-index standard datum. -/
theorem exists_standard_cz_parseval_frame_of_rank_index_gt
    {d r N : ℕ} (hd : 0 < d) (hgt : d < r * N)
    (S : StandardFiniteIndexConstructionData d N) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (standardProblemFamily (S.toProblem g)) :=
  exists_standard_cz_parseval_frame_of_rank_index_gt_of_coefficient_selection hd hgt S
    (fun {_} hK φ hgt' hφ hsurj =>
      exists_coefficients_no_common_zero_orbit hgt' hK S.finiteIndex.reps φ hφ hsurj)

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
