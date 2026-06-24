/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.PhaseSpaceLattices

/-!
# Project/LambdaQ

The specific lattice `Λ_q = ℤ^d × Lperp(d,q)` as a bundled phase-space lattice.
-/

namespace SchwartzGaborFrames
namespace Project

open Common

/-! ### Definition block A: the lattice `Λ_q` -/

abbrev lambdaQIndex (d : ℕ) : Type := (Fin d → ℤ) × (Fin d → ℤ)

noncomputable def lambdaQPoint {d q : ℕ} (hq : 0 < q) (a : lambdaQIndex d) :
    PhaseSpace d :=
  (intVec a.1, muOfInt hq a.2)

/-- `Λ_q` is the `ℤ`-span of the points `lambdaQPoint hq a` for `a` ranging
over `lambdaQIndex d`. -/
noncomputable def LambdaQ {d q : ℕ} (hq : 0 < q) : Submodule ℤ (PhaseSpace d) :=
  Submodule.span ℤ (Set.range (lambdaQPoint hq))

/-
The image of `lambdaQPoint hq` is already closed under the `ℤ`-module structure,
so later arguments should work with it as a bundled submodule rather than by
expanding `Submodule.span`.
-/
private lemma intVec_neg' {d : ℕ} (n : Fin d → ℤ) :
    intVec (-n) = -intVec n := by
  funext i
  simp [intVec, Int.cast_neg]

private lemma intVec_zsmul' {d : ℕ} (k : ℤ) (n : Fin d → ℤ) :
    intVec (k • n) = k • intVec n := by
  funext i
  simp only [intVec, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma muOfInt_zero {d q : ℕ} (hq : 0 < q) :
    muOfInt (d := d) hq 0 = 0 := by
  funext i
  simp [muOfInt]

private lemma muOfInt_add {d q : ℕ} (hq : 0 < q) (m m' : Fin d → ℤ) :
    muOfInt hq (m + m') = muOfInt hq m + muOfInt hq m' := by
  funext i
  simp only [muOfInt, Pi.add_apply, Int.cast_add]
  split_ifs <;> ring

private lemma muOfInt_neg {d q : ℕ} (hq : 0 < q) (m : Fin d → ℤ) :
    muOfInt hq (-m) = -muOfInt hq m := by
  funext i
  simp only [muOfInt, Pi.neg_apply, Int.cast_neg]
  split_ifs <;> ring

private lemma muOfInt_zsmul {d q : ℕ} (hq : 0 < q) (k : ℤ) (m : Fin d → ℤ) :
    muOfInt hq (k • m) = k • muOfInt hq m := by
  funext i
  simp only [muOfInt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private lemma lambdaQPoint_zero {d q : ℕ} (hq : 0 < q) :
    lambdaQPoint (d := d) hq 0 = 0 := by
  simp [lambdaQPoint, intVec_zero, muOfInt_zero, Prod.mk_zero_zero]

private lemma lambdaQPoint_add {d q : ℕ} (hq : 0 < q) (a b : lambdaQIndex d) :
    lambdaQPoint hq (a + b) = lambdaQPoint hq a + lambdaQPoint hq b := by
  simp [lambdaQPoint, intVec_add, muOfInt_add, Prod.mk_add_mk]

private lemma lambdaQPoint_neg {d q : ℕ} (hq : 0 < q) (a : lambdaQIndex d) :
    lambdaQPoint hq (-a) = -lambdaQPoint hq a := by
  simp [lambdaQPoint, intVec_neg', muOfInt_neg, Prod.neg_mk]

private lemma lambdaQPoint_zsmul {d q : ℕ} (hq : 0 < q) (k : ℤ) (a : lambdaQIndex d) :
    lambdaQPoint hq (k • a) = k • lambdaQPoint hq a := by
  ext i <;> simp [lambdaQPoint, intVec, muOfInt]
  · ring_nf

private noncomputable def lambdaQRangeSubmodule {d q : ℕ} (hq : 0 < q) :
    Submodule ℤ (PhaseSpace d) where
  carrier := Set.range (lambdaQPoint hq)
  zero_mem' := ⟨0, lambdaQPoint_zero hq⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, lambdaQPoint_add hq a b⟩
  smul_mem' := by
    rintro k _ ⟨a, rfl⟩
    exact ⟨k • a, lambdaQPoint_zsmul hq k a⟩

private theorem lambdaQ_range_eq {d q : ℕ} (hq : 0 < q) :
    (LambdaQ (d := d) hq : Set (PhaseSpace d)) = Set.range (lambdaQPoint (d := d) hq) := by
  have h : LambdaQ (d := d) hq = lambdaQRangeSubmodule (d := d) hq := by
    apply Submodule.span_eq_of_le
    · intro p hp
      exact hp
    · intro p hp
      exact Submodule.subset_span hp
  exact congrArg (fun M : Submodule ℤ (PhaseSpace d) => (M : Set (PhaseSpace d))) h

theorem lambdaQ_mem_iff {d q : ℕ} (hq : 0 < q) (p : PhaseSpace d) :
    p ∈ LambdaQ (d := d) hq ↔ ∃ a : lambdaQIndex d, lambdaQPoint hq a = p := by
  change p ∈ ((LambdaQ (d := d) hq : Submodule ℤ (PhaseSpace d)) : Set (PhaseSpace d)) ↔
    ∃ a : lambdaQIndex d, lambdaQPoint hq a = p
  rw [lambdaQ_range_eq hq]
  exact Iff.rfl

/-! ### Public theorem block B: explicit symplectic pairing -/

theorem symplectic_lambdaQPoint {d q : ℕ} (hq : 0 < q) (a b : lambdaQIndex d) :
    ∃ k : ℤ, symplecticForm (lambdaQPoint hq a) (lambdaQPoint hq b)
      = (k : ℝ) / (q : ℝ) := by
  have hdot : ∀ n m : Fin d → ℤ,
      ∃ k : ℤ, Common.dotProduct (intVec n) (muOfInt hq m) = (k : ℝ) / (q : ℝ) := by
    intro n m
    refine ⟨∑ i, n i * (if (i : ℕ) + 1 = d then m i else (q : ℤ) * m i), ?_⟩
    rw [Common.dotProduct]
    have hq' : (q : ℝ) ≠ 0 := by
      exact_mod_cast hq.ne'
    rw [eq_div_iff hq']
    rw [Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simp only [intVec, muOfInt]
    split_ifs <;> field_simp
  obtain ⟨k₁, hk₁⟩ := hdot a.1 b.2
  obtain ⟨k₂, hk₂⟩ := hdot b.1 a.2
  refine ⟨k₁ - k₂, ?_⟩
  rw [symplecticForm]
  change Common.dotProduct (intVec a.1) (muOfInt hq b.2) -
      Common.dotProduct (intVec b.1) (muOfInt hq a.2) = ((k₁ - k₂ : ℤ) : ℝ) / (q : ℝ)
  rw [hk₁, hk₂]
  have hq' : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  field_simp [hq']
  push_cast
  rfl

/-! ### Public theorem block C: rationality -/

theorem lambdaQ_isRational {d q : ℕ} (hq : 0 < q) :
    IsRationalPhaseLattice (LambdaQ (d := d) hq) := by
  intro u v
  have hu : u.1 ∈ LambdaQ hq := u.2
  have hv : v.1 ∈ LambdaQ hq := v.2
  rw [lambdaQ_mem_iff hq] at hu hv
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  rw [← ha, ← hb]
  obtain ⟨k, hk⟩ := symplectic_lambdaQPoint hq a b
  refine ⟨(k : ℚ) / (q : ℚ), ?_⟩
  rw [hk]
  push_cast
  rfl

/-! ### Public theorem block D: covolume and density -/

/-- `LambdaQ hq` coincides with the `Submodule.prod` of the integer lattice and the
frequency lattice inside `PhaseSpace d`. -/
private theorem lambdaQ_eq_prod {d q : ℕ} (hq : 0 < q) :
    LambdaQ (d := d) hq = (integerLattice (d := d)).prod (freqLattice (d := d) hq) := by
  apply le_antisymm
  · rw [LambdaQ]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, m⟩, rfl⟩
    refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
    · change intVec n ∈ integerLattice
      unfold integerLattice
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨n, ?_⟩
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [intVec]
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · change muOfInt hq m ∈ freqLattice hq
      have : (muOfInt hq m : RealCoord d) ∈
          (↑(freqLattice (d := d) hq) : Set (RealCoord d)) := by
        rw [← muOfInt_range hq]
        exact Set.mem_range_self _
      exact this
  · rintro ⟨n', f⟩ ⟨hn' : n' ∈ integerLattice, hf : f ∈ freqLattice hq⟩
    rw [← SetLike.mem_coe, ← muOfInt_range hq] at hf
    obtain ⟨m, rfl⟩ := hf
    unfold integerLattice at hn'
    rw [Submodule.mem_span_range_iff_exists_fun] at hn'
    obtain ⟨c, rfl⟩ := hn'
    have hintVec : ∑ i, c i • Pi.single i (1 : ℝ) = intVec c := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [intVec]
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hintVec]
    change (intVec c, muOfInt hq m) ∈ LambdaQ hq
    have : (intVec c, muOfInt hq m) = lambdaQPoint hq (c, m) := rfl
    rw [this]
    exact Submodule.subset_span (Set.mem_range_self _)

theorem lambdaQ_covolume {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    ZLattice.covolume (LambdaQ (d := d) hq) MeasureTheory.volume = ((q : ℝ))⁻¹ := by
  have hd' : 0 < d := hd
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then ((q : ℝ))⁻¹ else 1 with hw_def
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    simp only [hw_def]
    split_ifs
    · exact isUnit_iff_ne_zero.mpr (inv_ne_zero hq')
    · exact isUnit_one
  let b1 : Module.Basis (Fin d) ℝ (RealCoord d) := Pi.basisFun ℝ (Fin d)
  let b2 : Module.Basis (Fin d) ℝ (RealCoord d) := (Pi.basisFun ℝ (Fin d)).isUnitSMul hw
  let b_big : Module.Basis (Fin d ⊕ Fin d) ℝ (PhaseSpace d) := b1.prod b2
  have hhaar : (MeasureTheory.volume :
      MeasureTheory.Measure (PhaseSpace d)).IsAddHaarMeasure := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hspan_prod :
      (Submodule.span ℤ (Set.range b1)).prod (Submodule.span ℤ (Set.range b2)) =
        Submodule.span ℤ (Set.range b_big) := by
    apply le_antisymm
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx1 : (x, (0 : RealCoord d)) ∈ Submodule.span ℤ (Set.range b_big) := by
        refine Submodule.span_induction
          (p := fun v _ => ((v, (0 : RealCoord d)) : PhaseSpace d) ∈
            Submodule.span ℤ (Set.range b_big))
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          refine Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl i, ?_⟩)
          apply Prod.ext
          · exact Module.Basis.prod_apply_inl_fst b1 b2 i
          · exact (Module.Basis.prod_apply_inl_snd b1 b2 i).symm ▸ rfl
        · exact Submodule.zero_mem _
        · intros u v _ _ hu hv
          have : ((u + v, (0 : RealCoord d)) : PhaseSpace d) = (u, 0) + (v, 0) := by simp
          rw [this]
          exact Submodule.add_mem _ hu hv
        · intros k u _ hu
          have : ((k • u, (0 : RealCoord d)) : PhaseSpace d) = k • (u, 0) := by simp
          rw [this]
          exact Submodule.smul_mem _ k hu
      have hy1 : ((0 : RealCoord d), y) ∈ Submodule.span ℤ (Set.range b_big) := by
        refine Submodule.span_induction
          (p := fun v _ => (((0 : RealCoord d), v) : PhaseSpace d) ∈
            Submodule.span ℤ (Set.range b_big))
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          refine Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr i, ?_⟩)
          apply Prod.ext
          · exact (Module.Basis.prod_apply_inr_fst b1 b2 i).symm ▸ rfl
          · exact Module.Basis.prod_apply_inr_snd b1 b2 i
        · exact Submodule.zero_mem _
        · intros u v _ _ hu hv
          have : (((0 : RealCoord d), u + v) : PhaseSpace d) = (0, u) + (0, v) := by simp
          rw [this]
          exact Submodule.add_mem _ hu hv
        · intros k u _ hu
          have : (((0 : RealCoord d), k • u) : PhaseSpace d) = k • (0, u) := by simp
          rw [this]
          exact Submodule.smul_mem _ k hu
      have : ((x, y) : PhaseSpace d) = (x, 0) + (0, y) := by simp
      rw [this]
      exact Submodule.add_mem _ hx1 hy1
    · apply Submodule.span_le.mpr
      rintro _ ⟨i | i, rfl⟩
      · refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
        · rw [Module.Basis.prod_apply_inl_fst]
          exact Submodule.subset_span (Set.mem_range_self _)
        · rw [Module.Basis.prod_apply_inl_snd]
          exact Submodule.zero_mem _
      · refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
        · rw [Module.Basis.prod_apply_inr_fst]
          exact Submodule.zero_mem _
        · rw [Module.Basis.prod_apply_inr_snd]
          exact Submodule.subset_span (Set.mem_range_self _)
  have hb1_span : integerLattice (d := d) = Submodule.span ℤ (Set.range b1) :=
    integerLattice_eq_spanBasisFun
  have hb2_span : freqLattice (d := d) hq = Submodule.span ℤ (Set.range b2) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Submodule.subset_span
      refine ⟨i, ?_⟩
      have hb2i : (b2 i : RealCoord d) = Pi.single i (w i) := by
        rw [show b2 = (Pi.basisFun ℝ (Fin d)).isUnitSMul hw from rfl,
          Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp
      rw [hb2i]
      simp only [hw_def]
      split_ifs <;> rfl
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Submodule.subset_span
      refine ⟨i, ?_⟩
      have hb2i : (b2 i : RealCoord d) = Pi.single i (w i) := by
        rw [show b2 = (Pi.basisFun ℝ (Fin d)).isUnitSMul hw from rfl,
          Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp
      rw [hb2i]
      simp only [hw_def]
      split_ifs <;> rfl
  have hlat : LambdaQ (d := d) hq = Submodule.span ℤ (Set.range b_big) := by
    rw [lambdaQ_eq_prod hq, hb1_span, hb2_span, hspan_prod]
  rw [hlat, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain b_big _)]
  have hfdEq :
      ZSpan.fundamentalDomain b_big =
        (ZSpan.fundamentalDomain b1) ×ˢ (ZSpan.fundamentalDomain b2) := by
    ext ⟨x, y⟩
    simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := h (Sum.inl i)
        rwa [Module.Basis.prod_repr_inl] at this
      · have := h (Sum.inr i)
        rwa [Module.Basis.prod_repr_inr] at this
    · rintro ⟨h1, h2⟩ i
      cases i with
      | inl i =>
          rw [Module.Basis.prod_repr_inl]
          exact h1 i
      | inr i =>
          rw [Module.Basis.prod_repr_inr]
          exact h2 i
  rw [hfdEq]
  unfold MeasureTheory.Measure.real
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod]
  have hvol1 : MeasureTheory.volume (ZSpan.fundamentalDomain b1) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : (Matrix.of ⇑b1) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      simp [b1, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this]
    simp
  have hvol2 : MeasureTheory.volume (ZSpan.fundamentalDomain b2) =
      ENNReal.ofReal ((q : ℝ))⁻¹ := by
    rw [ZSpan.volume_fundamentalDomain]
    have hb2Apply : ∀ i : Fin d, (b2 i : RealCoord d) = Pi.single i (w i) := by
      intro i
      rw [show b2 = (Pi.basisFun ℝ (Fin d)).isUnitSMul hw from rfl,
        Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp
    have hmat : (Matrix.of ⇑b2) = Matrix.diagonal w := by
      ext i j
      rw [Matrix.of_apply, hb2Apply, Matrix.diagonal_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have : j ≠ i := fun h => hij h.symm
        simp [hij, this]
    rw [hmat, Matrix.det_diagonal]
    have hprod : ∏ i : Fin d, w i = ((q : ℝ))⁻¹ := by
      simp only [hw_def]
      exact prod_w_eq_scale hd' ((q : ℝ))⁻¹
    rw [hprod, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rw [hvol1, hvol2, one_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

theorem lambdaQ_density {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    phaseDensity (LambdaQ (d := d) hq) = (q : ℝ) := by
  unfold phaseDensity
  rw [lambdaQ_covolume hq hd]
  have hq' : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  rw [inv_inv]

theorem lambdaQ_density_gt_one {d q : ℕ} (hq : 0 < q) (_hq1 : 1 < q) (hd : 0 < d) :
    1 < phaseDensity (LambdaQ (d := d) hq) := by
  rw [lambdaQ_density hq hd]
  exact_mod_cast _hq1

end Project
end SchwartzGaborFrames
