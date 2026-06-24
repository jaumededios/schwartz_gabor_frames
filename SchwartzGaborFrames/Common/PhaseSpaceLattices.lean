/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CoordinateSpaces
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Common/PhaseSpaceLattices

Rectangular lattice API specialized to the pair
`L(d,q) = ℤ^(d-1) × qℤ`, `Lperp(d,q) = ℤ^(d-1) × q⁻¹ℤ`.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex

/-! ### Definition block A: symplectic structure and density wrapper -/

noncomputable def symplecticForm {d : ℕ} (p q : PhaseSpace d) : ℝ :=
  dotProduct p.1 q.2 - dotProduct q.1 p.2

/-- A `ℤ`-submodule of `PhaseSpace d` is rational-phase when every symplectic
pairing of bundled lattice points is rational. -/
def IsRationalPhaseLattice {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d)) : Prop :=
  ∀ u v : Λ, ∃ r : ℚ, symplecticForm u.val v.val = (r : ℝ)

/-- Density of a phase-space lattice as `(covolume)⁻¹`. -/
noncomputable def phaseDensity {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d)) : ℝ :=
  (ZLattice.covolume Λ MeasureTheory.volume)⁻¹

theorem phaseDensity_mul_covolume {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d))
    (hpos : 0 < ZLattice.covolume Λ MeasureTheory.volume) :
    phaseDensity Λ * ZLattice.covolume Λ MeasureTheory.volume = 1 := by
  unfold phaseDensity
  field_simp [hpos.ne']

theorem phaseDensity_pos {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d))
    (hpos : 0 < ZLattice.covolume Λ MeasureTheory.volume) :
    0 < phaseDensity Λ := by
  unfold phaseDensity
  exact inv_pos.mpr hpos

/-! ### Definition block B: integer lattices in coordinates -/

noncomputable def integerLattice {d : ℕ} : Submodule ℤ (RealCoord d) :=
  Submodule.span ℤ (Set.range (fun i : Fin d => Pi.single i (1 : ℝ)))

noncomputable def timeLattice {d q : ℕ} (_hq : 0 < q) :
    Submodule ℤ (RealCoord d) :=
  Submodule.span ℤ (Set.range (fun i : Fin d =>
    if (i : ℕ) + 1 = d then Pi.single i (q : ℝ) else Pi.single i (1 : ℝ)))

noncomputable def freqLattice {d q : ℕ} (_hq : 0 < q) :
    Submodule ℤ (RealCoord d) :=
  Submodule.span ℤ (Set.range (fun i : Fin d =>
    if (i : ℕ) + 1 = d then Pi.single i ((q : ℝ))⁻¹ else Pi.single i (1 : ℝ)))

noncomputable def lambdaOfInt {d q : ℕ} (_hq : 0 < q) (n : Fin d → ℤ) :
    RealCoord d :=
  fun i => if (i : ℕ) + 1 = d then (q : ℝ) * (n i : ℝ) else (n i : ℝ)

noncomputable def muOfInt {d q : ℕ} (_hq : 0 < q) (m : Fin d → ℤ) :
    RealCoord d :=
  fun i => if (i : ℕ) + 1 = d then ((q : ℝ))⁻¹ * (m i : ℝ) else (m i : ℝ)

@[simp] theorem lambdaOfInt_one {d : ℕ} (n : Fin d → ℤ) :
    lambdaOfInt (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) n = intVec n := by
  ext i
  by_cases hi : (i : ℕ) + 1 = d <;> simp [lambdaOfInt, intVec, hi]

@[simp] theorem muOfInt_one {d : ℕ} (m : Fin d → ℤ) :
    muOfInt (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) m = intVec m := by
  ext i
  by_cases hi : (i : ℕ) + 1 = d <;> simp [muOfInt, intVec, hi]

theorem lambdaOfInt_range {d q : ℕ} (hq : 0 < q) :
    Set.range (lambdaOfInt (d := d) hq) = ↑(timeLattice (d := d) hq) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, timeLattice,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  · subst hy
    funext j
    rw [Finset.sum_apply]
    unfold lambdaOfInt
    rw [Finset.sum_eq_single j]
    · by_cases hj : (j : ℕ) + 1 = d
      · simp [hj, mul_comm]
      · simp [hj]
    · intro i _ hij
      by_cases hi : (i : ℕ) + 1 = d
      · simp [hi, hij.symm]
      · simp [hi, hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · subst hc
    funext j
    rw [Finset.sum_apply]
    unfold lambdaOfInt
    rw [Finset.sum_eq_single j]
    · by_cases hj : (j : ℕ) + 1 = d
      · simp [hj, mul_comm]
      · simp [hj]
    · intro i _ hij
      by_cases hi : (i : ℕ) + 1 = d
      · simp [hi, hij.symm]
      · simp [hi, hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

theorem muOfInt_range {d q : ℕ} (hq : 0 < q) :
    Set.range (muOfInt (d := d) hq) = ↑(freqLattice (d := d) hq) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, freqLattice,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  · subst hy
    funext j
    rw [Finset.sum_apply]
    unfold muOfInt
    rw [Finset.sum_eq_single j]
    · by_cases hj : (j : ℕ) + 1 = d
      · simp [hj, mul_comm]
      · simp [hj]
    · intro i _ hij
      by_cases hi : (i : ℕ) + 1 = d
      · simp [hi, hij.symm]
      · simp [hi, hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · subst hc
    funext j
    rw [Finset.sum_apply]
    unfold muOfInt
    rw [Finset.sum_eq_single j]
    · by_cases hj : (j : ℕ) + 1 = d
      · simp [hj, mul_comm]
      · simp [hj]
    · intro i _ hij
      by_cases hi : (i : ℕ) + 1 = d
      · simp [hi, hij.symm]
      · simp [hi, hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-! ### Definition block C: lattice-adapted basis and enumerations -/

/-- The coordinate basis with the last vector scaled by `q`. It spans `timeLattice hq`. -/
noncomputable def timeLatticeBasis {d q : ℕ} (hq : 0 < q) :
    Module.Basis (Fin d) ℝ (RealCoord d) := by
  let w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then (q : ℝ) else 1
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    by_cases hi : (i : ℕ) + 1 = d
    · simp [w, hi, Nat.cast_ne_zero.mpr hq.ne']
    · simp [w, hi]
  exact (Pi.basisFun ℝ (Fin d)).isUnitSMul hw

@[simp] theorem timeLatticeBasis_apply {d q : ℕ} (hq : 0 < q) (i : Fin d) :
    (timeLatticeBasis hq i : RealCoord d) =
      if (i : ℕ) + 1 = d then Pi.single i (q : ℝ) else Pi.single i (1 : ℝ) := by
  classical
  let w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then (q : ℝ) else 1
  have hw : ∀ i, IsUnit (w i) := by
    intro j
    by_cases hj : (j : ℕ) + 1 = d
    · simp [w, hj, Nat.cast_ne_zero.mpr hq.ne']
    · simp [w, hj]
  change (((Pi.basisFun ℝ (Fin d)).isUnitSMul hw) i : RealCoord d) = _
  rw [Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]
  funext j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) + 1 = d
    · simp [w, hi]
    · simp [w, hi]
  · by_cases hi : (i : ℕ) + 1 = d
    · simp [w, hi, hij]
    · simp [w, hi, hij]

theorem timeLattice_eq_span_timeLatticeBasis {d q : ℕ} (hq : 0 < q) :
    timeLattice (d := d) hq =
      Submodule.span ℤ (Set.range (fun i : Fin d => (timeLatticeBasis hq i : RealCoord d))) := by
  unfold timeLattice
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp [timeLatticeBasis_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp [timeLatticeBasis_apply]⟩

theorem injective_lambdaOfInt {d q : ℕ} (hq : 0 < q) :
    Function.Injective (lambdaOfInt (d := d) hq) := by
  intro n m hnm
  funext i
  have hi := congrFun hnm i
  by_cases hlast : (i : ℕ) + 1 = d
  · have hq0 : (q : ℝ) ≠ 0 := by
      exact_mod_cast hq.ne'
    have hmul : (q : ℝ) * (n i : ℝ) = (q : ℝ) * (m i : ℝ) := by
      simpa [lambdaOfInt, hlast] using hi
    have hcast : (n i : ℝ) = (m i : ℝ) := mul_left_cancel₀ hq0 hmul
    exact_mod_cast hcast
  · have hcast : (n i : ℝ) = (m i : ℝ) := by
      simpa [lambdaOfInt, hlast] using hi
    exact_mod_cast hcast

@[simp] theorem lambdaOfInt_zero {d q : ℕ} (hq : 0 < q) :
    lambdaOfInt (d := d) hq (0 : Fin d → ℤ) = 0 := by
  ext i
  by_cases hi : (i : ℕ) + 1 = d <;> simp [lambdaOfInt, hi]

/-- Enumerate `timeLattice hq` by integer index vectors via `lambdaOfInt`. -/
noncomputable def lambdaOfIntTimeLatticeEquiv {d q : ℕ} (hq : 0 < q) :
    (Fin d → ℤ) ≃ timeLattice (d := d) hq :=
  Equiv.ofBijective
    (fun n => ⟨lambdaOfInt hq n, by
      change lambdaOfInt hq n ∈ (↑(timeLattice (d := d) hq) : Set (RealCoord d))
      rw [← lambdaOfInt_range (d := d) hq]
      exact Set.mem_range_self n⟩)
    (by
      refine ⟨?_, ?_⟩
      · intro n m hnm
        exact injective_lambdaOfInt hq (by
          simpa using congrArg Subtype.val hnm)
      · intro v
        rcases v with ⟨v, hv⟩
        rcases (show v ∈ Set.range (lambdaOfInt (d := d) hq) from by
            simpa [lambdaOfInt_range (d := d) hq] using hv) with ⟨n, rfl⟩
        exact ⟨n, rfl⟩)

@[simp] theorem lambdaOfIntTimeLatticeEquiv_apply {d q : ℕ} (hq : 0 < q) (n : Fin d → ℤ) :
    ((lambdaOfIntTimeLatticeEquiv (d := d) hq n : timeLattice (d := d) hq) : RealCoord d) =
      lambdaOfInt hq n := rfl

theorem summable_norm_zpow_lambdaOfInt {d q : ℕ} (hq : 0 < q) :
    Summable (fun n : Fin d → ℤ => ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)) := by
  haveI : DiscreteTopology (timeLattice (d := d) hq) := by
    rw [timeLattice_eq_span_timeLatticeBasis (d := d) hq]
    infer_instance
  have hfinrank_le : Module.finrank ℤ (timeLattice (d := d) hq) ≤ d := by
    rw [timeLattice_eq_span_timeLatticeBasis (d := d) hq]
    refine (finrank_span_le_card (R := ℤ)
      (s := Set.range (fun i : Fin d => (timeLatticeBasis (d := d) hq i : RealCoord d)))).trans ?_
    have hcard :
        (Finset.image
          (fun i : Fin d => if (i : ℕ) + 1 = d then Pi.single i (q : ℝ) else Pi.single i (1 : ℝ))
          Finset.univ).card = d := by
      simpa using Finset.card_image_of_injective
        (s := Finset.univ)
        (f := fun i : Fin d => (timeLatticeBasis (d := d) hq i : RealCoord d))
        (timeLatticeBasis (d := d) hq).injective
    simp [hcard]
  have hsumL :
      Summable (fun v : timeLattice (d := d) hq => ‖(v : RealCoord d)‖ ^ (-(d + 1 : ℕ) : ℤ)) := by
    exact ZLattice.summable_norm_zpow (L := timeLattice (d := d) hq)
      (-(d + 1 : ℕ) : ℤ) (by
        have hlt : Module.finrank ℤ (timeLattice (d := d) hq) < d + 1 :=
          lt_of_le_of_lt hfinrank_le (Nat.lt_succ_self d)
        have hlt' : (Module.finrank ℤ (timeLattice (d := d) hq) : ℤ) < d + 1 := by
          exact_mod_cast hlt
        simpa using neg_lt_neg hlt')
  simpa using (lambdaOfIntTimeLatticeEquiv (d := d) hq).summable_iff.mpr hsumL

/-! ### Definition block C: fundamental boxes -/

noncomputable def Q {d q : ℕ} (_hq : 0 < q) : Set (RealCoord d) :=
  {x | ∀ i : Fin d,
    if (i : ℕ) + 1 = d then x i ∈ Set.Ico (0 : ℝ) (q : ℝ)
    else x i ∈ Set.Ico (0 : ℝ) 1}

noncomputable def Qdual {d q : ℕ} (_hq : 0 < q) : Set (RealCoord d) :=
  {x | ∀ i : Fin d,
    if (i : ℕ) + 1 = d then x i ∈ Set.Ico (0 : ℝ) ((q : ℝ))⁻¹
    else x i ∈ Set.Ico (0 : ℝ) 1}

/-! ### Definition block D: covolumes and density -/

/-- Express `integerLattice` as the ℤ-span of the standard ℝ-basis `Pi.basisFun`. -/
theorem integerLattice_eq_spanBasisFun {d : ℕ} :
    integerLattice (d := d) =
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) := by
  unfold integerLattice
  congr 1
  ext x
  simp [Pi.basisFun_apply]

/-- Helper: for a weight function `w : Fin d → ℝ` equal to `s` at the last index
`⟨d-1, _⟩` and `1` elsewhere, the product over `Fin d` equals `s`, provided `0 < d`. -/
lemma prod_w_eq_scale {d : ℕ} (hd : 0 < d) (s : ℝ) :
    ∏ i : Fin d, (if (i : ℕ) + 1 = d then s else 1) = s := by
  set w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then s else 1
  have hlast : (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) ∈
      (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  rw [show (∏ i : Fin d, (if (i : ℕ) + 1 = d then s else 1)) = ∏ i : Fin d, w i from rfl,
    ← Finset.prod_erase_mul _ _ hlast]
  have h1 : ∏ x ∈ (Finset.univ : Finset (Fin d)).erase
      ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩, w x = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simp only [w]
    have : (i : ℕ) + 1 ≠ d := by
      intro h
      apply hi
      apply Fin.ext
      change (i : ℕ) = d - 1
      omega
    simp [this]
  have h2 : w (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) = s := by
    simp only [w]
    have : ((⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) : ℕ) + 1 = d := by
      change (d - 1) + 1 = d
      omega
    simp [this]
  rw [h1, h2, one_mul]

/-- Core lemma: for a nonzero scalar `s`, the lattice spanned by the standard
basis vectors with the last one rescaled by `s` has covolume `|s|`, provided
`0 < d`. Used for both `timeLattice` and `freqLattice`. -/
private lemma covolume_scaled_last {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : s ≠ 0) :
    ZLattice.covolume
      (Submodule.span ℤ (Set.range (fun i : Fin d =>
        if (i : ℕ) + 1 = d then Pi.single i s else Pi.single i (1 : ℝ))))
      MeasureTheory.volume = |s| := by
  set w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then s else 1 with hw_def
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    simp only [hw_def]
    split_ifs
    · exact isUnit_iff_ne_zero.mpr hs
    · exact isUnit_one
  set b : Module.Basis (Fin d) ℝ (RealCoord d) :=
    (Pi.basisFun ℝ (Fin d)).isUnitSMul hw with hb_def
  have hbApply : ∀ i : Fin d, (b i : RealCoord d) =
      if (i : ℕ) + 1 = d then Pi.single i s else Pi.single i 1 := by
    intro i
    rw [hb_def, Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]
    funext j
    by_cases h1 : (i : ℕ) + 1 = d
    · simp only [h1, if_true, hw_def, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp
    · simp only [h1, if_false, hw_def, Pi.smul_apply, smul_eq_mul, one_mul]
  have hlat :
      Submodule.span ℤ (Set.range (fun i : Fin d =>
        if (i : ℕ) + 1 = d then Pi.single i s else Pi.single i (1 : ℝ))) =
      Submodule.span ℤ (Set.range b) := by
    congr 1
    ext x
    simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
    · rw [hbApply]
      exact hi
    · rw [← hi, hbApply]
  rw [hlat,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain b _)]
  unfold MeasureTheory.Measure.real
  rw [ZSpan.volume_fundamentalDomain]
  have hmat : (Matrix.of ⇑b) = Matrix.diagonal w := by
    ext i j
    rw [Matrix.of_apply, hbApply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : (i : ℕ) + 1 = d
      · simp [h1, hw_def]
      · simp [h1, hw_def]
    · have hij' : j ≠ i := fun h => hij h.symm
      by_cases h1 : (i : ℕ) + 1 = d
      · simp [h1, hij, hij']
      · simp [h1, hij, hij']
  rw [hmat, Matrix.det_diagonal]
  have hprod : ∏ i : Fin d, w i = s := by
    simp only [hw_def]
    exact prod_w_eq_scale hd s
  rw [hprod, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem integerLattice_covolume {d : ℕ} :
    ZLattice.covolume (integerLattice (d := d)) MeasureTheory.volume = 1 := by
  rw [integerLattice_eq_spanBasisFun,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) _)]
  unfold MeasureTheory.Measure.real
  rw [ZSpan.volume_fundamentalDomain]
  have hmat : (Matrix.of ⇑(Pi.basisFun ℝ (Fin d))) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hmat]
  simp

theorem timeLattice_covolume {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    ZLattice.covolume (timeLattice (d := d) hq) MeasureTheory.volume = (q : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq'' : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  rw [show timeLattice (d := d) hq =
        Submodule.span ℤ (Set.range (fun i : Fin d =>
          if (i : ℕ) + 1 = d then Pi.single i (q : ℝ)
          else Pi.single i (1 : ℝ))) from rfl,
    covolume_scaled_last hd hq', abs_of_nonneg hq'']

theorem freqLattice_covolume {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    ZLattice.covolume (freqLattice (d := d) hq) MeasureTheory.volume = ((q : ℝ))⁻¹ := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqinv : ((q : ℝ))⁻¹ ≠ 0 := inv_ne_zero hq'
  have hqinv' : 0 ≤ ((q : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [show freqLattice (d := d) hq =
        Submodule.span ℤ (Set.range (fun i : Fin d =>
          if (i : ℕ) + 1 = d then Pi.single i ((q : ℝ))⁻¹
          else Pi.single i (1 : ℝ))) from rfl,
    covolume_scaled_last hd hqinv, abs_of_nonneg hqinv']

/-! ### Definition block E: annihilator pairing -/

theorem dot_lambda_mu_int {d q : ℕ} (hq : 0 < q) (n m : Fin d → ℤ) :
    ∃ k : ℤ, dotProduct (lambdaOfInt (d := d) hq n) (muOfInt (d := d) hq m) = (k : ℝ) := by
  refine ⟨∑ i, n i * m i, ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  unfold dotProduct
  calc
    ∑ i, lambdaOfInt (d := d) hq n i * muOfInt (d := d) hq m i
      = ∑ i, ((n i : ℝ) * (m i : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hi : (i : ℕ) + 1 = d
          · simp [lambdaOfInt, muOfInt, hi]
            field_simp [hq0]
          · simp [lambdaOfInt, muOfInt, hi]
    _ = ((∑ i, n i * m i : ℤ) : ℝ) := by
          simp [Int.cast_sum]

theorem exp_twoPiI_dot_lambda_mu {d q : ℕ} (hq : 0 < q) (n m : Fin d → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (lambdaOfInt (d := d) hq n) (muOfInt (d := d) hq m) : ℂ)) = 1 := by
  rcases dot_lambda_mu_int (d := d) hq n m with ⟨k, hk⟩
  rw [hk]
  change Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1
  have hexp : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I k

end Common
end SchwartzGaborFrames
