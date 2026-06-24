/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.TimeFrequencyShifts
import SchwartzGaborFrames.Common.RectangularTorus

/-!
# Common/ZakTransformBasic

Schwartz-level Zak transform with the `sqrt(q)` normalization for the
lattice pair `L(d,q), Lperp(d,q)`.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex

/-! ### Definition block A: raw Zak transform -/

/-- The Schwartz-level Zak transform with the `sqrt q` normalization.

Sign convention: positive-sign phase `exp(+2π i ⟪lambdaOfInt hq n, ω⟫)`. -/
noncomputable def zakRaw {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseSpace d → ℂ :=
  fun p => (Real.sqrt q : ℂ) *
    ∑' n : Fin d → ℤ,
      f (p.1 - lambdaOfInt hq n) *
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) p.2 : ℂ))

/-! ### Public theorem block B: smoothness -/

/-- Smoothness of the real dot-product with a fixed vector. -/
private theorem dotProduct_const_contDiff {d : ℕ} (x : RealCoord d) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun ω : RealCoord d => dotProduct x ω) := by
  unfold dotProduct
  refine ContDiff.sum ?_
  intro i hi
  simpa using (contDiff_const.mul (contDiff_apply ℝ ℝ i))

/-- Smoothness of one Zak summand as a function on phase space. -/
private theorem zakRaw_summand_contDiff {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d =>
      f (p.1 - lambdaOfInt hq n) *
        Complex.exp ((((2 * Real.pi *
          dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I))) := by
  have hx : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => p.1 - lambdaOfInt hq n) := by
    simpa using (contDiff_fst.sub contDiff_const)
  have hf : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => f (p.1 - lambdaOfInt hq n)) := by
    simpa [Function.comp] using
      (ContDiff.comp (g := f.toFun) (f := fun p : PhaseSpace d => p.1 - lambdaOfInt hq n)
        f.smooth' hx)
  have hω : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => dotProduct (lambdaOfInt hq n) p.2) := by
    exact (dotProduct_const_contDiff (x := lambdaOfInt hq n)).comp contDiff_snd
  have hωc : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d =>
      (((2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I)) := by
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hω)).mul contDiff_const)
  exact hf.mul (Complex.contDiff_exp.comp hωc)

private noncomputable def zakRawSummand {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) :
    PhaseSpace d → ℂ :=
  fun p =>
    f (p.1 - lambdaOfInt hq n) *
      Complex.exp ((((2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I))

private noncomputable def zakRawSeries {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseSpace d → ℂ :=
  fun p => ∑' n : Fin d → ℤ, zakRawSummand (d := d) (q := q) hq f n p

private theorem zakRaw_eq_sqrt_mul_zakRawSeries {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    zakRaw (d := d) (q := q) hq f =
      fun p => (Real.sqrt q : ℂ) * zakRawSeries (d := d) (q := q) hq f p := by
  funext p
  unfold zakRaw zakRawSeries zakRawSummand
  congr 1
  refine tsum_congr ?_
  intro n
  congr 1
  apply congrArg Complex.exp
  change 2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ) =
    (((2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I)
  simp [mul_assoc, mul_comm]

private theorem zakRawSummand_contDiff {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (zakRawSummand (d := d) (q := q) hq f n) := by
  have hx : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => p.1 - lambdaOfInt hq n) := by
    simpa using (contDiff_fst.sub contDiff_const)
  have hf : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => f (p.1 - lambdaOfInt hq n)) := by
    simpa [Function.comp] using
      (ContDiff.comp (g := f.toFun) (f := fun p : PhaseSpace d => p.1 - lambdaOfInt hq n)
        f.smooth' hx)
  have hω : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => dotProduct (lambdaOfInt hq n) p.2) := by
    exact (dotProduct_const_contDiff (x := lambdaOfInt hq n)).comp contDiff_snd
  have hωc : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d =>
      (((2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I)) := by
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hω)).mul contDiff_const)
  exact hf.mul (Complex.contDiff_exp.comp hωc)

/-- Iterated derivatives of a continuous linear map are uniformly bounded. -/
private lemma norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {i : ℕ} (hi : 1 ≤ i) (x : E) :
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

/-- Basic Japanese-bracket style estimate for shifts. -/
private lemma one_add_norm_le_mul_one_add_norm_sub {d : ℕ} (x a : RealCoord d) :
    1 + ‖a‖ ≤ (1 + ‖x‖) * (1 + ‖x - a‖) := by
  have htri : ‖a‖ ≤ ‖x‖ + ‖x - a‖ := by
    calc
      ‖a‖ = ‖x - (x - a)‖ := by
        congr 1
        ext i
        simp
      _ ≤ ‖x‖ + ‖x - a‖ := norm_sub_le _ _
  calc
    1 + ‖a‖ ≤ 1 + (‖x‖ + ‖x - a‖) := by gcongr
    _ ≤ (1 + ‖x‖) * (1 + ‖x - a‖) := by
      nlinarith [norm_nonneg x, norm_nonneg (x - a)]

/-- On a closed phase-space ball, the time coordinate is uniformly bounded. -/
private lemma fst_norm_le_of_mem_closedBall {d : ℕ} {c p : PhaseSpace d} {R : ℝ}
    (hp : p ∈ Metric.closedBall c R) : ‖p.1‖ ≤ ‖c‖ + R := by
  have hdist : dist p c ≤ R := by
    simpa [Metric.mem_closedBall] using hp
  let fstL : PhaseSpace d →L[ℝ] RealCoord d :=
    ContinuousLinearMap.fst ℝ (RealCoord d) (RealCoord d)
  have hfst_norm : ‖fstL‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ (RealCoord d) (RealCoord d)
  have hfst_c : ‖c.1‖ ≤ ‖c‖ := by
    calc
      ‖c.1‖ = ‖fstL c‖ := by simp [fstL]
      _ ≤ ‖fstL‖ * ‖c‖ := fstL.le_opNorm c
      _ ≤ ‖c‖ := by exact mul_le_of_le_one_left (norm_nonneg _) hfst_norm
  have hfst_dist : ‖p.1 - c.1‖ ≤ ‖p - c‖ := by
    calc
      ‖p.1 - c.1‖ = ‖fstL (p - c)‖ := by simp [fstL]
      _ ≤ ‖fstL‖ * ‖p - c‖ := fstL.le_opNorm (p - c)
      _ ≤ ‖p - c‖ := by exact mul_le_of_le_one_left (norm_nonneg _) hfst_norm
  calc
    ‖p.1‖ ≤ ‖p.1 - c.1‖ + ‖c.1‖ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        norm_add_le (p.1 - c.1) c.1
    _ ≤ ‖p - c‖ + ‖c.1‖ := by gcongr
    _ ≤ ‖p - c‖ + ‖c‖ := by gcongr
    _ ≤ ‖c‖ + R := by
      simpa [dist_eq_norm, add_comm, add_left_comm, add_assoc] using add_le_add_right hdist ‖c‖

/-- Pointwise derivative bound for the translated Schwartz factor. The dependence on the lattice
index appears only through the shifted evaluation point; the later ballwise argument converts this
into decay in `‖lambdaOfInt hq n‖`. -/
private lemma norm_iteratedFDeriv_translate_bound {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (M k : ℕ) (n : Fin d → ℤ) (p : PhaseSpace d) :
    ‖iteratedFDeriv ℝ k (fun p : PhaseSpace d => f (p.1 - lambdaOfInt hq n)) p‖ ≤
      k.factorial *
        (2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f /
          (1 + ‖p.1 - lambdaOfInt hq n‖) ^ M) := by
  let a : PhaseSpace d → RealCoord d := fun p => p.1 - lambdaOfInt hq n
  have ha_cont : ContDiff ℝ k a := by
    simpa [a] using ((contDiff_fst : ContDiff ℝ k Prod.fst).sub contDiff_const)
  have hC :
      ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i f (a p)‖ ≤
        2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f /
          (1 + ‖a p‖) ^ M := by
    intro i hi
    have hbase := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, k))
      (k := M) (n := i) le_rfl hi f (a p)
    have hpos : 0 < (1 + ‖a p‖) ^ M := by positivity
    rw [le_div_iff₀ hpos]
    simpa [a, mul_comm, mul_left_comm, mul_assoc] using hbase
  let fstL : PhaseSpace d →L[ℝ] RealCoord d := ContinuousLinearMap.fst ℝ (RealCoord d) (RealCoord d)
  have hfst_norm : ‖fstL‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ (RealCoord d) (RealCoord d)
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i a p‖ ≤ 1 ^ i := by
    intro i hi1 hik
    calc
      ‖iteratedFDeriv ℝ i a p‖ = ‖iteratedFDeriv ℝ i Prod.fst p‖ := by
        change ‖iteratedFDeriv ℝ i (Prod.fst - fun _ : PhaseSpace d => lambdaOfInt hq n) p‖ = _
        rw [iteratedFDeriv_sub (contDiff_fst : ContDiff ℝ i Prod.fst) contDiff_const]
        have hne : i ≠ 0 := by omega
        simp [iteratedFDeriv_const_of_ne hne]
      _ ≤ (max ‖fstL‖ 1) ^ i := by
        simpa [fstL] using norm_iteratedFDeriv_clm_le fstL hi1 p
      _ = 1 ^ i := by
        congr
        exact max_eq_right hfst_norm
      _ = _ := by simp
  simpa [a] using norm_iteratedFDeriv_comp_le (g := f) (f := a) (n := k)
    (f.smooth k) ha_cont (by exact le_rfl) p hC hD

/-- Closed-ball version of `norm_iteratedFDeriv_translate_bound`, with the decay weight moved from
the translated evaluation point to the lattice vector. This is the local estimate needed for the
eventual ballwise smoothness proof of the Zak series. -/
private lemma norm_iteratedFDeriv_translate_closedBall_weighted {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (M k : ℕ) (n : Fin d → ℤ) (c : PhaseSpace d) {R : ℝ}
    {p : PhaseSpace d} (hp : p ∈ Metric.closedBall c R) :
    ‖iteratedFDeriv ℝ k (fun p : PhaseSpace d => f (p.1 - lambdaOfInt hq n)) p‖ *
        (1 + ‖lambdaOfInt hq n‖) ^ M ≤
      k.factorial * (2 ^ M * (Finset.Iic (M, k)).sup
        (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) * (1 + ‖c‖ + R) ^ M := by
  have hbase := norm_iteratedFDeriv_translate_bound hq f M k n p
  have hp_norm : ‖p.1‖ ≤ ‖c‖ + R := fst_norm_le_of_mem_closedBall hp
  have hmul :
      (1 + ‖lambdaOfInt hq n‖) ^ M ≤
        (1 + ‖p.1‖) ^ M * (1 + ‖p.1 - lambdaOfInt hq n‖) ^ M := by
    simpa [mul_pow] using
      pow_le_pow_left₀ (by positivity)
        (one_add_norm_le_mul_one_add_norm_sub p.1 (lambdaOfInt hq n)) M
  have hR : 0 ≤ R := by
    exact le_trans dist_nonneg (by simpa [Metric.mem_closedBall] using hp)
  have hp_pow : (1 + ‖p.1‖) ^ M ≤ (1 + ‖c‖ + R) ^ M := by
    have hstep : 1 + ‖p.1‖ ≤ 1 + ‖c‖ + R := by
      linarith [hp_norm, hR, norm_nonneg c]
    exact pow_le_pow_left₀ (by positivity) hstep M
  have hden_pos : 0 < (1 + ‖p.1 - lambdaOfInt hq n‖) ^ M := by positivity
  calc
    ‖iteratedFDeriv ℝ k (fun p : PhaseSpace d => f (p.1 - lambdaOfInt hq n)) p‖ *
        (1 + ‖lambdaOfInt hq n‖) ^ M
      ≤ (k.factorial *
          (2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f /
            (1 + ‖p.1 - lambdaOfInt hq n‖) ^ M)) * (1 + ‖lambdaOfInt hq n‖) ^ M := by
        exact mul_le_mul_of_nonneg_right hbase (by positivity)
    _ ≤ (k.factorial *
          (2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f /
            (1 + ‖p.1 - lambdaOfInt hq n‖) ^ M)) *
            ((1 + ‖p.1‖) ^ M * (1 + ‖p.1 - lambdaOfInt hq n‖) ^ M) := by
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = k.factorial *
        (2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) *
          (1 + ‖p.1‖) ^ M := by
        field_simp [hden_pos.ne']
    _ ≤ k.factorial *
        (2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) *
          (1 + ‖c‖ + R) ^ M := by
        have hconst_nonneg :
            0 ≤ (k.factorial : ℝ) *
              (2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) := by
          positivity
        exact mul_le_mul_of_nonneg_left hp_pow hconst_nonneg

/-- Continuous linear version of the coordinate dot product in the second argument. -/
private noncomputable def dotProductCLM {d : ℕ} (x : RealCoord d) : RealCoord d →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

private theorem dotProductCLM_apply {d : ℕ} (x y : RealCoord d) :
    dotProductCLM x y = dotProduct x y := by
  simp [dotProductCLM, dotProduct]

/-- Coarse operator-norm bound for `dotProductCLM` in the project's `Pi`-norm. -/
private theorem norm_dotProductCLM_le {d : ℕ} (x : RealCoord d) :
    ‖dotProductCLM x‖ ≤ (Fintype.card (Fin d) : ℝ) * ‖x‖ := by
  calc
    ‖dotProductCLM x‖ ≤ ∑ i, ‖x i • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)‖ := by
      simpa [dotProductCLM] using
        norm_sum_le
          (Finset.univ)
          (fun i => x i • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ))
    _ ≤ ∑ i, ‖x i‖ := by
      refine Finset.sum_le_sum ?_
      intro i hi
      calc
        ‖x i • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)‖ =
            ‖x i‖ * ‖(ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)‖ := by
          rw [norm_smul]
        _ ≤ ‖x i‖ := by
          have hproj : ‖(ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound
              (f := (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)) ?_ ?_
            · norm_num
            · intro y
              simpa using (norm_le_pi_norm y i)
          nlinarith [hproj, norm_nonneg (x i)]
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖x‖ := by
      simpa [nsmul_eq_mul] using (Pi.sum_norm_apply_le_norm x)

/-- The real-linear phase functional `p ↦ ⟪lambdaOfInt hq n, p.2⟫`. -/
private noncomputable def phaseLinearCLM {d q : ℕ} (hq : 0 < q) (n : Fin d → ℤ) :
    PhaseSpace d →L[ℝ] ℝ :=
  (dotProductCLM (lambdaOfInt hq n)).comp
    (ContinuousLinearMap.snd ℝ (RealCoord d) (RealCoord d))

private theorem phaseLinearCLM_apply {d q : ℕ} (hq : 0 < q) (n : Fin d → ℤ) (p : PhaseSpace d) :
    phaseLinearCLM hq n p = dotProduct (lambdaOfInt hq n) p.2 := by
  simp [phaseLinearCLM, dotProductCLM_apply]

/-- Iterated real derivatives of the basic scalar oscillation `exp(2π i s)`. -/
private theorem iteratedDeriv_phaseScalar (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => Complex.exp ((((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))) =
      fun s => ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ k) *
        Complex.exp ((((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) := by
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  suffices h :
      iteratedDeriv k (fun s : ℝ => Complex.exp (c * (s : ℂ))) =
        fun s : ℝ => c ^ k * Complex.exp (c * (s : ℂ)) by
    simpa [c, mul_assoc, mul_comm, mul_left_comm] using h
  induction k with
  | zero =>
      funext s
      simp [iteratedDeriv]
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      have hs : HasDerivAt (fun t : ℝ => c ^ k * Complex.exp (c * (t : ℂ)))
          (c ^ k * (Complex.exp (c * (s : ℂ)) * c)) s := by
        simpa [Complex.ofRealCLM_apply, mul_assoc, mul_comm, mul_left_comm] using
          (HasDerivAt.const_mul (c ^ k)
            (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c).cexp))
      simpa [pow_succ', mul_assoc, mul_comm, mul_left_comm] using hs.deriv

/-- Uniform one-dimensional derivative bound for the scalar oscillation `exp(2π i s)`. -/
private theorem norm_iteratedFDeriv_phaseScalar_le (k : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ k (fun s : ℝ => Complex.exp ((((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))) s‖ ≤
      (2 * Real.pi) ^ k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [iteratedDeriv_phaseScalar]
  set z : ℂ := Complex.exp ((((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
  have hz : ‖z‖ = 1 := by
    simpa [z, mul_comm] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * s)
  have hEq : ‖((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ k) * z‖ = (2 * Real.pi) ^ k := by
    calc
      ‖((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ k) * z‖ =
          ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.I)‖ ^ k * ‖z‖ := by
        rw [norm_mul, norm_pow]
      _ = ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.I)‖ ^ k := by
        simp [hz]
      _ = (2 * Real.pi) ^ k := by
        congr 1
        rw [Complex.norm_mul, Complex.norm_I, mul_one]
        have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
        simp [Real.norm_eq_abs, hpi]
  exact le_of_eq hEq

/-- Global derivative bound for the exponential phase factor. The dependence on the lattice index is
polynomial in `‖lambdaOfInt hq n‖`, which is the correct input for the later local-on-balls
argument. -/
private theorem norm_iteratedFDeriv_phase_bound {d q : ℕ} (hq : 0 < q)
    (k : ℕ) (n : Fin d → ℤ) (p : PhaseSpace d) :
    ‖iteratedFDeriv ℝ k
      (fun p : PhaseSpace d =>
        Complex.exp ((((2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I))) p‖
      ≤ k.factorial * (2 * Real.pi) ^ k *
          (((max 1 (Fintype.card (Fin d) : ℝ)) * (1 + ‖lambdaOfInt hq n‖)) ^ k) := by
  let g : ℝ → ℂ := fun s => Complex.exp ((((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
  let L : PhaseSpace d →L[ℝ] ℝ := phaseLinearCLM hq n
  have hg : ContDiff ℝ k g := by
    simpa [g] using
      ((Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (contDiff_id : ContDiff ℝ k fun s : ℝ => s))).mul
          contDiff_const)) : ContDiff ℝ k g)
  have hL : ContDiff ℝ k L := by
    simpa [L] using L.contDiff
  have hC : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i g (L p)‖ ≤ (2 * Real.pi) ^ k := by
    intro i hi
    have hbase := norm_iteratedFDeriv_phaseScalar_le i (L p)
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
      nlinarith [Real.pi_gt_three]
    have hmono : (2 * Real.pi) ^ i ≤ (2 * Real.pi) ^ k := by
      exact pow_le_pow_right₀ hpi hi
    exact hbase.trans hmono
  have hLnorm : ‖L‖ ≤ (Fintype.card (Fin d) : ℝ) * ‖lambdaOfInt hq n‖ := by
    calc
      ‖L‖ ≤ ‖dotProductCLM (lambdaOfInt hq n)‖ *
          ‖ContinuousLinearMap.snd ℝ (RealCoord d) (RealCoord d)‖ := by
        simpa [L] using
          ContinuousLinearMap.opNorm_comp_le
            (dotProductCLM (lambdaOfInt hq n))
            (ContinuousLinearMap.snd ℝ (RealCoord d) (RealCoord d))
      _ ≤ ‖dotProductCLM (lambdaOfInt hq n)‖ := by
        have hsnd : ‖ContinuousLinearMap.snd ℝ (RealCoord d) (RealCoord d)‖ ≤ 1 :=
          ContinuousLinearMap.norm_snd_le ℝ (RealCoord d) (RealCoord d)
        nlinarith [hsnd, norm_nonneg (dotProductCLM (lambdaOfInt hq n))]
      _ ≤ (Fintype.card (Fin d) : ℝ) * ‖lambdaOfInt hq n‖ := norm_dotProductCLM_le _
  have hD0 : max ‖L‖ 1 ≤ (max 1 (Fintype.card (Fin d) : ℝ)) * (1 + ‖lambdaOfInt hq n‖) := by
    refine max_le ?_ ?_
    · calc
        ‖L‖ ≤ (Fintype.card (Fin d) : ℝ) * ‖lambdaOfInt hq n‖ := hLnorm
        _ ≤ (max 1 (Fintype.card (Fin d) : ℝ)) * ‖lambdaOfInt hq n‖ := by
          gcongr
          exact le_max_right _ _
        _ ≤ (max 1 (Fintype.card (Fin d) : ℝ)) * (1 + ‖lambdaOfInt hq n‖) := by
          have hnorm : ‖lambdaOfInt hq n‖ ≤ 1 + ‖lambdaOfInt hq n‖ := by
            nlinarith [norm_nonneg (lambdaOfInt hq n)]
          gcongr
    · have hmax : (1 : ℝ) ≤ max 1 (Fintype.card (Fin d) : ℝ) := le_max_left _ _
      nlinarith [hmax, norm_nonneg (lambdaOfInt hq n)]
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i L p‖ ≤
      (((max 1 (Fintype.card (Fin d) : ℝ)) * (1 + ‖lambdaOfInt hq n‖)) ^ i) := by
    intro i hi1 hik
    calc
      ‖iteratedFDeriv ℝ i L p‖ ≤ (max ‖L‖ 1) ^ i := norm_iteratedFDeriv_clm_le L hi1 p
      _ ≤ (((max 1 (Fintype.card (Fin d) : ℝ)) * (1 + ‖lambdaOfInt hq n‖)) ^ i) := by
        exact pow_le_pow_left₀ (by positivity) hD0 i
  have hcomp : (g ∘ L) =
      fun p : PhaseSpace d =>
        Complex.exp
          ((((2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2 : ℝ) : ℂ) * Complex.I)) := by
    funext p'
    simp [g, L, phaseLinearCLM_apply, mul_assoc, mul_comm]
  rw [← hcomp]
  simpa using
    (norm_iteratedFDeriv_comp_le (g := g) (f := L) (n := k) hg hL (by exact le_rfl) p hC hD)

/-- Ballwise derivative bound for a single Zak summand, with the lattice dependence packaged into
the summable weight `(1 + ‖lambdaOfInt hq n‖)^(-(d+1))`. -/
private theorem exists_zakRawSummand_iteratedFDeriv_closedBall_weighted_bound {d q : ℕ}
    (hq : 0 < q) (f : SchwartzMap (RealCoord d) ℂ) (c : PhaseSpace d) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ,
      ∀ n : Fin d → ℤ, ∀ p ∈ Metric.closedBall c R,
        ‖iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p‖ *
            (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) ≤ C := by
  let T : ℕ → ℝ := fun i =>
    i.factorial *
      (2 ^ (d + (k - i) + 1) * (Finset.Iic (d + (k - i) + 1, i)).sup
        (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) *
        (1 + ‖c‖ + R) ^ (d + (k - i) + 1)
  let P : ℕ → ℝ := fun j =>
    j.factorial * (2 * Real.pi) ^ j * (max 1 (Fintype.card (Fin d) : ℝ)) ^ j
  let C : ℝ := Finset.sum (Finset.range (k + 1)) fun i => (k.choose i : ℝ) * T i * P (k - i)
  refine ⟨C, ?_⟩
  intro n p hp
  let lam : RealCoord d := lambdaOfInt hq n
  let A : PhaseSpace d → ℂ := fun p : PhaseSpace d => f (p.1 - lam)
  let B : PhaseSpace d → ℂ := fun p : PhaseSpace d =>
    Complex.exp ((((2 * Real.pi * dotProduct lam p.2 : ℝ) : ℂ) * Complex.I))
  have hAcont : ContDiff ℝ ((⊤ : ℕ∞)) A := by
    have hx : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => p.1 - lam) := by
      simpa [A, lam] using (contDiff_fst.sub contDiff_const)
    simpa [A] using
      (ContDiff.comp (g := f.toFun) (f := fun p : PhaseSpace d => p.1 - lam) f.smooth' hx)
  have hBcont : ContDiff ℝ ((⊤ : ℕ∞)) B := by
    have hω : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => dotProduct lam p.2) := by
      exact (dotProduct_const_contDiff (x := lam)).comp contDiff_snd
    have hωc : ContDiff ℝ ((⊤ : ℕ∞))
        (fun p : PhaseSpace d => (((2 * Real.pi * dotProduct lam p.2 : ℝ) : ℂ) * Complex.I)) := by
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hω)).mul contDiff_const)
    exact Complex.contDiff_exp.comp hωc
  have hAcontk : ContDiff ℝ (((k : ℕ∞) : WithTop ℕ∞)) A := by
    refine hAcont.of_le ?_
    exact_mod_cast (show (k : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
  have hBcontk : ContDiff ℝ (((k : ℕ∞) : WithTop ℕ∞)) B := by
    refine hBcont.of_le ?_
    exact_mod_cast (show (k : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
  have hmul :=
    norm_iteratedFDeriv_mul_le
      (N := ((k : ℕ∞) : WithTop ℕ∞)) (hf := hAcontk) (hg := hBcontk)
      (x := p) (n := k) (hn := le_rfl)
  have hmulW := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (1 + ‖lam‖) ^ (d + 1))
  have hfun : zakRawSummand (d := d) (q := q) hq f n = fun p : PhaseSpace d => A p * B p := by
    funext p'
    simp [zakRawSummand, A, B, lam]
  calc
    ‖iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p‖ * (1 + ‖lam‖) ^ (d + 1)
      = ‖iteratedFDeriv ℝ k (fun p : PhaseSpace d => A p * B p) p‖ * (1 + ‖lam‖) ^ (d + 1) := by
          rw [hfun]
    _ ≤
        (Finset.sum (Finset.range (k + 1))
          (fun i => (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (k - i) B p‖)) *
          (1 + ‖lam‖) ^ (d + 1) := hmulW
    _ = Finset.sum (Finset.range (k + 1))
          (fun i => ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (k - i) B p‖) *
            (1 + ‖lam‖) ^ (d + 1)) := by
          rw [Finset.sum_mul]
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun i => (k.choose i : ℝ) * T i * P (k - i)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hA :
              ‖iteratedFDeriv ℝ i A p‖ * (1 + ‖lam‖) ^ (d + (k - i) + 1) ≤ T i := by
            simpa [A, lam, T] using
              (norm_iteratedFDeriv_translate_closedBall_weighted (hq := hq) (f := f)
                (M := d + (k - i) + 1) (k := i) (n := n) (c := c) (p := p) hp)
          have hB :
              ‖iteratedFDeriv ℝ (k - i) B p‖ ≤ P (k - i) * (1 + ‖lam‖) ^ (k - i) := by
            calc
              ‖iteratedFDeriv ℝ (k - i) B p‖ ≤
                  (k - i).factorial * (2 * Real.pi) ^ (k - i) *
                    (((max 1 (Fintype.card (Fin d) : ℝ)) * (1 + ‖lam‖)) ^ (k - i)) := by
                      simpa [B, lam] using
                        norm_iteratedFDeriv_phase_bound (hq := hq) (k := k - i) n p
              _ = P (k - i) * (1 + ‖lam‖) ^ (k - i) := by
                    simp [P, mul_assoc, mul_left_comm, mul_comm, mul_pow]
          have hA' :
              ‖iteratedFDeriv ℝ i A p‖ * (1 + ‖lam‖) ^ (d + 1) * (1 + ‖lam‖) ^ (k - i) ≤ T i := by
            simpa [pow_add, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
              using hA
          have hterm :
              (‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (k - i) B p‖) *
                  (1 + ‖lam‖) ^ (d + 1) ≤ T i * P (k - i) := by
            calc
              (‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (k - i) B p‖) *
                  (1 + ‖lam‖) ^ (d + 1)
                = ‖iteratedFDeriv ℝ i A p‖ * (1 + ‖lam‖) ^ (d + 1) *
                    ‖iteratedFDeriv ℝ (k - i) B p‖ := by ring
              _ ≤ ‖iteratedFDeriv ℝ i A p‖ * (1 + ‖lam‖) ^ (d + 1) *
                    (P (k - i) * (1 + ‖lam‖) ^ (k - i)) := by
                      gcongr
              _ = (‖iteratedFDeriv ℝ i A p‖ * (1 + ‖lam‖) ^ (d + 1) *
                    (1 + ‖lam‖) ^ (k - i)) * P (k - i) := by ring
              _ ≤ T i * P (k - i) := by
                  exact mul_le_mul_of_nonneg_right hA' (by positivity)
          have hchoose : 0 ≤ (k.choose i : ℝ) := by positivity
          calc
            ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (k - i) B p‖) *
                (1 + ‖lam‖) ^ (d + 1)
              = (k.choose i : ℝ) *
                  ((‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (k - i) B p‖) *
                    (1 + ‖lam‖) ^ (d + 1)) := by ring
            _ ≤ (k.choose i : ℝ) * (T i * P (k - i)) := by
                exact mul_le_mul_of_nonneg_left hterm hchoose
            _ = (k.choose i : ℝ) * T i * P (k - i) := by ring
    _ = C := by simp [C]

private theorem lambdaOfInt_norm_ge_one_of_ne_zero {d q : ℕ} (hq : 0 < q)
    (n : Fin d → ℤ) (hn : n ≠ 0) :
    1 ≤ ‖lambdaOfInt hq n‖ := by
  have hlam_ne : lambdaOfInt hq n ≠ 0 := by
    intro h0
    apply hn
    exact injective_lambdaOfInt hq (by simpa [lambdaOfInt_zero] using h0)
  rcases not_forall.mp (by
      intro hzero
      apply hlam_ne
      ext i
      exact hzero i) with ⟨i, hi⟩
  have hcoord : 1 ≤ ‖lambdaOfInt hq n i‖ := by
    by_cases hlast : (i : ℕ) + 1 = d
    · have hlam : lambdaOfInt hq n i = (q : ℝ) * (n i : ℝ) := by
        simp [lambdaOfInt, hlast]
      have hni0 : n i ≠ 0 := by
        intro h0
        apply hi
        simp [hlam, h0]
      rw [hlam, Real.norm_eq_abs]
      have hqi : (1 : ℝ) ≤ q := by
        exact_mod_cast Nat.succ_le_of_lt hq
      have hni : (1 : ℝ) ≤ |((n i : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hni0
      have : 1 ≤ q * |((n i : ℤ) : ℝ)| := by
        nlinarith
      simpa [abs_mul] using this
    · have hlam : lambdaOfInt hq n i = (n i : ℝ) := by
        simp [lambdaOfInt, hlast]
      have hni0 : n i ≠ 0 := by
        intro h0
        apply hi
        simp [hlam, h0]
      rw [hlam, Real.norm_eq_abs]
      have hni : (1 : ℝ) ≤ |((n i : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hni0
      simpa using hni
  exact hcoord.trans (norm_le_pi_norm (lambdaOfInt hq n) i)

private theorem summable_lambdaWeightAux {d q : ℕ} (hq : 0 < q) :
    Summable (fun n : Fin d → ℤ => if n = 0 then (1 : ℝ) else
      ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)) := by
  let g : (Fin d → ℤ) → ℝ := fun n => ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)
  have hg : Summable g := summable_norm_zpow_lambdaOfInt hq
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

private theorem one_add_norm_lambdaWeight_le_aux {d q : ℕ} (hq : 0 < q) (n : Fin d → ℤ) :
    (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) ≤
      if n = 0 then (1 : ℝ) else ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ) := by
  by_cases hn : n = 0
  · simp [hn, lambdaOfInt_zero]
  · rw [if_neg hn, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hnorm1 : 1 ≤ ‖lambdaOfInt hq n‖ := lambdaOfInt_norm_ge_one_of_ne_zero hq n hn
    have hbase : ‖lambdaOfInt hq n‖ ≤ 1 + ‖lambdaOfInt hq n‖ := by
      nlinarith [norm_nonneg (lambdaOfInt hq n)]
    have hpow : ‖lambdaOfInt hq n‖ ^ (d + 1) ≤ (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) := by
      exact pow_le_pow_left₀ (norm_nonneg (lambdaOfInt hq n)) hbase _
    have hpos : 0 < ‖lambdaOfInt hq n‖ ^ (d + 1) := by
      exact pow_pos (lt_of_lt_of_le zero_lt_one hnorm1) _
    simpa [one_div] using one_div_le_one_div_of_le hpos hpow

private theorem summable_zakRawSummand_at {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    Summable (fun n : Fin d → ℤ => zakRawSummand (d := d) (q := q) hq f n p) := by
  obtain ⟨C, hC⟩ := exists_zakRawSummand_iteratedFDeriv_closedBall_weighted_bound hq f p 0 0
  let w : (Fin d → ℤ) → ℝ := fun n =>
    if n = 0 then (1 : ℝ) else ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)
  have hw : Summable w := summable_lambdaWeightAux hq
  have hbound : ∀ n, ‖zakRawSummand (d := d) (q := q) hq f n p‖ ≤ max C 0 * w n := by
    intro n
    have h0 := hC n p (by simp)
    have hweight : (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) ≤ w n :=
      one_add_norm_lambdaWeight_le_aux hq n
    have h1 :
        ‖zakRawSummand (d := d) (q := q) hq f n p‖ ≤
          C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, zpow_natCast] at hweight ⊢
      have h0' :
          ‖zakRawSummand (d := d) (q := q) hq f n p‖ * (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) ≤ C := by
        simpa [norm_iteratedFDeriv_zero] using h0
      exact (le_div_iff₀ (show 0 < (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) by positivity)).2 h0'
    have h1' :
        ‖zakRawSummand (d := d) (q := q) hq f n p‖ ≤
          max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      calc
        ‖zakRawSummand (d := d) (q := q) hq f n p‖
          ≤ C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := h1
        _ ≤ max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
            exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    exact h1'.trans <| mul_le_mul_of_nonneg_left hweight (by positivity)
  exact Summable.of_norm_bounded (hw.mul_left (max C 0)) hbound

private theorem exists_zakRawSummand_fderiv_majorant_on_ball {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (c : PhaseSpace d) (R : ℝ) :
    ∃ u : (Fin d → ℤ) → ℝ, Summable u ∧
      ∀ n p, p ∈ Metric.ball c R →
        ‖fderiv ℝ (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤ u n := by
  obtain ⟨C, hC⟩ := exists_zakRawSummand_iteratedFDeriv_closedBall_weighted_bound hq f c R 1
  let w : (Fin d → ℤ) → ℝ := fun n =>
    if n = 0 then (1 : ℝ) else ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)
  refine ⟨fun n => max C 0 * w n, (summable_lambdaWeightAux hq).mul_left (max C 0), ?_⟩
  intro n p hp
  have hclosed : p ∈ Metric.closedBall c R := by
    exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hp))
  have hbound := hC n p hclosed
  have hweight : (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) ≤ w n :=
    one_add_norm_lambdaWeight_le_aux hq n
  have hmul :
      ‖iteratedFDeriv ℝ 1 (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤ max C 0 * w n := by
    have h1 :
        ‖iteratedFDeriv ℝ 1 (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤
          C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, zpow_natCast] at hweight ⊢
      exact (le_div_iff₀ (show 0 < (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) by positivity)).2 hbound
    have h1' :
        ‖iteratedFDeriv ℝ 1 (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤
          max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      calc
        ‖iteratedFDeriv ℝ 1 (zakRawSummand (d := d) (q := q) hq f n) p‖
          ≤ C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := h1
        _ ≤ max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
            exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    exact h1'.trans <| mul_le_mul_of_nonneg_left hweight (by positivity)
  simpa [norm_iteratedFDeriv_one] using hmul

private theorem zakRawSeries_hasFDerivAt {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    HasFDerivAt (zakRawSeries (d := d) (q := q) hq f)
      (∑' n, fderiv ℝ (zakRawSummand (d := d) (q := q) hq f n) p) p := by
  obtain ⟨u, hu, hbound⟩ := exists_zakRawSummand_fderiv_majorant_on_ball hq f p 1
  have hp : p ∈ Metric.ball p 1 := by
    exact Metric.mem_ball_self zero_lt_one
  refine hasFDerivAt_tsum_of_isPreconnected
    hu Metric.isOpen_ball Metric.isPreconnected_ball ?_ ?_ hp
    (summable_zakRawSummand_at hq f p) hp
  · intro n x hx
    exact ((zakRawSummand_contDiff hq f n).differentiable (by simp) x).hasFDerivAt
  · intro n x hx
    exact hbound n x hx

private theorem zakRawSeries_differentiable {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    Differentiable ℝ (zakRawSeries (d := d) (q := q) hq f) := by
  intro p
  exact (zakRawSeries_hasFDerivAt hq f p).differentiableAt

private theorem summable_zakRawSummand_iteratedFDeriv_at {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (k : ℕ) (p : PhaseSpace d) :
    Summable (fun n : Fin d → ℤ =>
      iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p) := by
  obtain ⟨C, hC⟩ := exists_zakRawSummand_iteratedFDeriv_closedBall_weighted_bound hq f p 0 k
  let w : (Fin d → ℤ) → ℝ := fun n =>
    if n = 0 then (1 : ℝ) else ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)
  have hw : Summable w := summable_lambdaWeightAux hq
  have hbound :
      ∀ n,
        ‖iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤ max C 0 * w n := by
    intro n
    have h0 := hC n p (by simp)
    have hweight : (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) ≤ w n :=
      one_add_norm_lambdaWeight_le_aux hq n
    have h1 :
        ‖iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤
          C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, zpow_natCast] at hweight ⊢
      exact (le_div_iff₀ (show 0 < (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) by positivity)).2 h0
    have h1' :
        ‖iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤
          max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      calc
        ‖iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) p‖
          ≤ C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := h1
        _ ≤ max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
            exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    exact h1'.trans <| mul_le_mul_of_nonneg_left hweight (by positivity)
  exact Summable.of_norm_bounded (hw.mul_left (max C 0)) hbound

private theorem exists_zakRawSummand_iteratedFDeriv_fderiv_majorant_on_ball {d q : ℕ}
    (hq : 0 < q) (f : SchwartzMap (RealCoord d) ℂ) (c : PhaseSpace d) (R : ℝ) (k : ℕ) :
    ∃ u : (Fin d → ℤ) → ℝ, Summable u ∧
      ∀ n p, p ∈ Metric.ball c R →
        ‖fderiv ℝ (iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n)) p‖ ≤ u n := by
  obtain ⟨C, hC⟩ := exists_zakRawSummand_iteratedFDeriv_closedBall_weighted_bound hq f c R (k + 1)
  let w : (Fin d → ℤ) → ℝ := fun n =>
    if n = 0 then (1 : ℝ) else ‖lambdaOfInt hq n‖ ^ (-(d + 1 : ℕ) : ℤ)
  refine ⟨fun n => max C 0 * w n, (summable_lambdaWeightAux hq).mul_left (max C 0), ?_⟩
  intro n p hp
  have hclosed : p ∈ Metric.closedBall c R := by
    exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hp))
  have hbound := hC n p hclosed
  have hweight : (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) ≤ w n :=
    one_add_norm_lambdaWeight_le_aux hq n
  have hmul :
      ‖iteratedFDeriv ℝ (k + 1) (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤ max C 0 * w n := by
    have h1 :
        ‖iteratedFDeriv ℝ (k + 1) (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤
          C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, zpow_natCast] at hweight ⊢
      exact (le_div_iff₀ (show 0 < (1 + ‖lambdaOfInt hq n‖) ^ (d + 1) by positivity)).2 hbound
    have h1' :
        ‖iteratedFDeriv ℝ (k + 1) (zakRawSummand (d := d) (q := q) hq f n) p‖ ≤
          max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
      calc
        ‖iteratedFDeriv ℝ (k + 1) (zakRawSummand (d := d) (q := q) hq f n) p‖
          ≤ C * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := h1
        _ ≤ max C 0 * (1 + ‖lambdaOfInt hq n‖) ^ (-(d + 1 : ℕ) : ℤ) := by
            exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    exact h1'.trans <| mul_le_mul_of_nonneg_left hweight (by positivity)
  simpa [norm_fderiv_iteratedFDeriv] using hmul

private theorem zakRawSeries_iterated_hasFDerivAt {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (k : ℕ) (p : PhaseSpace d) :
    HasFDerivAt
      (fun x => ∑' n : Fin d → ℤ,
        iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) x)
      (∑' n : Fin d → ℤ,
        fderiv ℝ (iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n)) p) p := by
  obtain ⟨u, hu, hbound⟩ := exists_zakRawSummand_iteratedFDeriv_fderiv_majorant_on_ball hq f p 1 k
  have hp : p ∈ Metric.ball p 1 := by
    exact Metric.mem_ball_self zero_lt_one
  refine hasFDerivAt_tsum_of_isPreconnected
    hu Metric.isOpen_ball Metric.isPreconnected_ball ?_ ?_ hp
    (summable_zakRawSummand_iteratedFDeriv_at hq f k p) hp
  · intro n x hx
    have hdiff :
        Differentiable ℝ
          (fun y => iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) y) := by
      exact (zakRawSummand_contDiff hq f n).differentiable_iteratedFDeriv <|
        mod_cast ENat.coe_lt_top k
    exact (hdiff x).hasFDerivAt
  · intro n x hx
    exact hbound n x hx

private theorem zakRawSeries_iteratedFDeriv_eq_tsum {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ∀ k,
      iteratedFDeriv ℝ k (zakRawSeries (d := d) (q := q) hq f) =
        fun x => ∑' n : Fin d → ℤ,
          iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) x := by
  intro k
  induction k with
  | zero =>
      funext y
      ext v
      rw [iteratedFDeriv_zero_eq_comp]
      change
        ((continuousMultilinearCurryFin0 ℝ (PhaseSpace d) ℂ).symm
          (∑' n : Fin d → ℤ, zakRawSummand (d := d) (q := q) hq f n y)) v =
          (∑' n : Fin d → ℤ, iteratedFDeriv ℝ 0 (zakRawSummand (d := d) (q := q) hq f n) y) v
      have hmap :
          (continuousMultilinearCurryFin0 ℝ (PhaseSpace d) ℂ).symm
              (∑' n : Fin d → ℤ, zakRawSummand (d := d) (q := q) hq f n y) =
            ∑' n : Fin d → ℤ,
              (continuousMultilinearCurryFin0 ℝ (PhaseSpace d) ℂ).symm
                (zakRawSummand (d := d) (q := q) hq f n y) := by
        exact
          (continuousMultilinearCurryFin0 ℝ (PhaseSpace d) ℂ).symm.toContinuousLinearEquiv.map_tsum
      simpa [iteratedFDeriv_zero_eq_comp] using congrArg (fun g => g v) hmap
  | succ k IH =>
      funext y
      ext v
      rw [iteratedFDeriv_succ_eq_comp_left, IH]
      change
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => PhaseSpace d) ℂ).symm
          (fderiv ℝ
            (fun x => ∑' n : Fin d → ℤ,
              iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n) x) y)) v =
          (∑' n : Fin d → ℤ,
            iteratedFDeriv ℝ (k + 1) (zakRawSummand (d := d) (q := q) hq f n) y) v
      rw [(zakRawSeries_iterated_hasFDerivAt hq f k y).fderiv]
      have hy : y ∈ Metric.ball y 1 := by
        exact Metric.mem_ball_self zero_lt_one
      obtain ⟨u, hu, hubound⟩ :=
        exists_zakRawSummand_iteratedFDeriv_fderiv_majorant_on_ball hq f y 1 k
      have hsummable :
          Summable
            (fun n : Fin d → ℤ =>
              fderiv ℝ (iteratedFDeriv ℝ k (zakRawSummand (d := d) (q := q) hq f n)) y) := by
        refine Summable.of_norm_bounded hu ?_
        intro n
        exact hubound n y hy
      have hmap :
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => PhaseSpace d) ℂ).symm
              (∑' n : Fin d → ℤ,
                fderiv ℝ (iteratedFDeriv ℝ k
                  (zakRawSummand (d := d) (q := q) hq f n)) y) =
            ∑' n : Fin d → ℤ,
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => PhaseSpace d) ℂ).symm
                (fderiv ℝ (iteratedFDeriv ℝ k
                  (zakRawSummand (d := d) (q := q) hq f n)) y) := by
        let e :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => PhaseSpace d) ℂ).symm
        exact e.toContinuousLinearEquiv.map_tsum
      simpa [iteratedFDeriv_succ_eq_comp_left] using congrArg (fun g => g v) hmap

private theorem zakRawSeries_contDiff_infty {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (zakRawSeries (d := d) (q := q) hq f) := by
  refine contDiff_of_differentiable_iteratedFDeriv ?_
  intro k hk x
  simpa [zakRawSeries_iteratedFDeriv_eq_tsum (d := d) (q := q) hq f k] using
    (zakRawSeries_iterated_hasFDerivAt (d := d) (q := q) hq f k x).differentiableAt

private theorem zakRaw_contDiff_infty {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (zakRaw (d := d) (q := q) hq f) := by
  rw [zakRaw_eq_sqrt_mul_zakRawSeries hq f]
  exact contDiff_const.mul (zakRawSeries_contDiff_infty hq f)

theorem zakRaw_contDiff {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (zakRaw (d := d) (q := q) hq f) := by
  exact zakRaw_contDiff_infty hq f

/-! ### Public theorem block C: periodicity and quasi-periodicity -/

/-- Additivity of `lambdaOfInt` in its integer argument. -/
private theorem lambdaOfInt_add {d q : ℕ} (hq : 0 < q) (n k : Fin d → ℤ) :
    lambdaOfInt hq (n + k) = lambdaOfInt hq n + lambdaOfInt hq k := by
  funext i
  change (if (i : ℕ) + 1 = d then (q : ℝ) * (((n + k) i : ℤ) : ℝ) else (((n + k) i : ℤ) : ℝ)) =
      (if (i : ℕ) + 1 = d then (q : ℝ) * ((n i : ℤ) : ℝ) else ((n i : ℤ) : ℝ)) +
        (if (i : ℕ) + 1 = d then (q : ℝ) * ((k i : ℤ) : ℝ) else ((k i : ℤ) : ℝ))
  simp only [Pi.add_apply, Int.cast_add]
  split_ifs <;> ring

/-- Additivity of `dotProduct` in its first argument. -/
private theorem dotProduct_add_left {d : ℕ} (x y z : RealCoord d) :
    dotProduct (x + y) z = dotProduct x z + dotProduct y z := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.add_apply, add_mul]

theorem zakRaw_shift_time {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) (x ω : RealCoord d) :
    zakRaw hq f (x + lambdaOfInt hq n, ω) =
      Complex.exp (2 * Real.pi * Complex.I *
        (dotProduct (lambdaOfInt hq n) ω : ℂ)) * zakRaw hq f (x, ω) := by
  unfold zakRaw
  set C : ℂ := Complex.exp (2 * Real.pi * Complex.I *
    (dotProduct (lambdaOfInt hq n) ω : ℂ)) with hC
  have hmul : C * ((Real.sqrt q : ℂ) *
      ∑' k : Fin d → ℤ,
        f (x - lambdaOfInt hq k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq k) ω : ℂ))) =
      (Real.sqrt q : ℂ) *
        ∑' k : Fin d → ℤ,
          C * (f (x - lambdaOfInt hq k) *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq k) ω : ℂ))) := by
    rw [tsum_mul_left]
    ring
  rw [hmul]
  congr 1
  rw [← Equiv.tsum_eq (Equiv.addRight n)]
  refine tsum_congr (fun k => ?_)
  have hlam : lambdaOfInt hq ((Equiv.addRight n) k) = lambdaOfInt hq k + lambdaOfInt hq n := by
    change lambdaOfInt hq (k + n) = _
    exact lambdaOfInt_add hq k n
  have hfarg : x + lambdaOfInt hq n - lambdaOfInt hq ((Equiv.addRight n) k) =
      x - lambdaOfInt hq k := by
    rw [hlam]
    abel
  have hphase :
      (dotProduct (lambdaOfInt hq ((Equiv.addRight n) k)) ω : ℂ) =
        (dotProduct (lambdaOfInt hq k) ω : ℂ) +
          (dotProduct (lambdaOfInt hq n) ω : ℂ) := by
    rw [hlam, dotProduct_add_left]
    push_cast
    ring
  rw [hfarg, hphase]
  rw [show (2 * Real.pi * Complex.I *
        ((dotProduct (lambdaOfInt hq k) ω : ℂ) +
          (dotProduct (lambdaOfInt hq n) ω : ℂ))) =
        (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq k) ω : ℂ)) +
          (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ)) by
      ring]
  rw [Complex.exp_add]
  ring

/-- Additivity of `dotProduct` in its second argument. -/
private theorem dotProduct_add_right {d : ℕ} (x y z : RealCoord d) :
    dotProduct x (y + z) = dotProduct x y + dotProduct x z := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.add_apply, mul_add]

/-- Negation in the first argument of `dotProduct`. -/
private theorem dotProduct_neg_left {d : ℕ} (x y : RealCoord d) :
    dotProduct (-x) y = -dotProduct x y := by
  unfold dotProduct
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.neg_apply, neg_mul]

/-- Symmetry of `dotProduct`. -/
private theorem dotProduct_comm {d : ℕ} (x y : RealCoord d) :
    dotProduct x y = dotProduct y x := by
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem zakRaw_shift_freq {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (m : Fin d → ℤ) (x ω : RealCoord d) :
    zakRaw hq f (x, ω + muOfInt hq m) = zakRaw hq f (x, ω) := by
  unfold zakRaw
  congr 1
  refine tsum_congr (fun n => ?_)
  have hsplit : (dotProduct (lambdaOfInt hq n) (ω + muOfInt hq m) : ℂ) =
      (dotProduct (lambdaOfInt hq n) ω : ℂ) +
        (dotProduct (lambdaOfInt hq n) (muOfInt hq m) : ℂ) := by
    unfold dotProduct
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Pi.add_apply, mul_add]
  rw [hsplit]
  rw [show (2 * Real.pi * Complex.I *
        ((dotProduct (lambdaOfInt hq n) ω : ℂ) +
          (dotProduct (lambdaOfInt hq n) (muOfInt hq m) : ℂ))) =
        (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ)) +
          (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq n) (muOfInt hq m) : ℂ)) by
      ring]
  rw [Complex.exp_add, exp_twoPiI_dot_lambda_mu hq n m, mul_one]

/-! ### Public theorem block D: intertwining with time-frequency shifts -/

/-- Raw Zak transform under an arbitrary real time-frequency shift. -/
theorem zakRaw_timeFreqShift_real {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (a b x ω : RealCoord d) :
    zakRaw hq (timeFreqShiftSchwartz a b f) (x, ω) =
      modulationPhase b x * zakRaw hq f (x - a, ω - b) := by
  have hev : ∀ t : RealCoord d,
      (timeFreqShiftSchwartz a b f) t = modulationPhase b t * f (t - a) := by
    intro t
    simp [timeFreqShiftSchwartz]
  unfold zakRaw
  simp only [hev]
  rw [show modulationPhase b x * ((Real.sqrt q : ℂ) *
      ∑' n : Fin d → ℤ,
        f ((x - a, ω - b).1 - lambdaOfInt hq n) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq n) (x - a, ω - b).2 : ℂ))) =
      (Real.sqrt q : ℂ) *
        ∑' n : Fin d → ℤ,
          modulationPhase b x *
            (f ((x - a, ω - b).1 - lambdaOfInt hq n) *
              Complex.exp (2 * Real.pi * Complex.I *
                (dotProduct (lambdaOfInt hq n) (x - a, ω - b).2 : ℂ))) by
    rw [tsum_mul_left]
    ring]
  congr 1
  refine tsum_congr ?_
  intro n
  have hx : x - lambdaOfInt hq n - a = x - a - lambdaOfInt hq n := by
    ext i
    simp [Pi.sub_apply]
    abel_nf
  have hdot_sub : dotProduct (lambdaOfInt hq n) (ω - b) =
      dotProduct (lambdaOfInt hq n) ω - dotProduct (lambdaOfInt hq n) b := by
    unfold dotProduct
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Pi.sub_apply]
    ring
  have hfreq :
      Complex.exp (-2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) b : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) (ω - b) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hdot_sub]
    push_cast
    ring
  have hphase :
      modulationPhase b (x - lambdaOfInt hq n) *
          Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ)) =
        modulationPhase b x *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq n) (ω - b) : ℂ)) := by
    rw [modulationPhase_sub (lambdaOfInt hq n) b x]
    calc
      (Complex.exp (-2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) b : ℂ)) *
            modulationPhase b x) *
          Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ))
        = modulationPhase b x *
            (Complex.exp (-2 * Real.pi * Complex.I *
                (dotProduct (lambdaOfInt hq n) b : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                (dotProduct (lambdaOfInt hq n) ω : ℂ))) := by
            ring
      _ = modulationPhase b x *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) (ω - b) : ℂ)) := by
            rw [hfreq]
  calc
    (modulationPhase b (x - lambdaOfInt hq n) * f (x - lambdaOfInt hq n - a)) *
        Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ))
      = f (x - a - lambdaOfInt hq n) *
          (modulationPhase b (x - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) ω : ℂ))) := by
          rw [hx]
          ring
    _ = f (x - a - lambdaOfInt hq n) *
          (modulationPhase b x *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) (ω - b) : ℂ))) := by
          rw [hphase]
    _ = modulationPhase b x *
          (f (x - a - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) (ω - b) : ℂ))) := by
          ring

theorem zakRaw_timeFreqShift {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (n m : Fin d → ℤ) (x ω : RealCoord d) :
    zakRaw hq (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) f) (x, ω)
      = Complex.exp (2 * Real.pi * Complex.I *
          ((dotProduct (muOfInt hq m) x - dotProduct (lambdaOfInt hq n) ω) : ℂ))
        * zakRaw hq f (x, ω) := by
  have hev : ∀ t : RealCoord d,
      (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) f) t =
        Complex.exp (2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) t : ℂ)) *
          f (t - lambdaOfInt hq n) := by
    intro t
    change (modulateSchwartz (muOfInt hq m) (translateSchwartz (lambdaOfInt hq n) f)) t = _
    rw [modulateSchwartz_apply, translateSchwartz_apply]
    change Complex.exp (((2 * Real.pi * dotProduct (muOfInt hq m) t : ℝ) : ℂ) * Complex.I) *
          f (t - lambdaOfInt hq n) =
      Complex.exp (2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) t : ℂ)) *
        f (t - lambdaOfInt hq n)
    congr 1
    apply congrArg Complex.exp
    change (((2 * Real.pi * dotProduct (muOfInt hq m) t : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) t : ℂ)
    simp [mul_assoc, mul_comm]
  unfold zakRaw
  simp only [hev]
  set C : ℂ := Complex.exp (2 * Real.pi * Complex.I *
    ((dotProduct (muOfInt hq m) x - dotProduct (lambdaOfInt hq n) ω) : ℂ)) with hC
  rw [show C * ((Real.sqrt q : ℂ) *
      ∑' k : Fin d → ℤ,
        f ((x, ω).1 - lambdaOfInt hq k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq k) (x, ω).2 : ℂ))) =
      (Real.sqrt q : ℂ) *
        ∑' k : Fin d → ℤ, C * (f ((x, ω).1 - lambdaOfInt hq k) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq k) (x, ω).2 : ℂ))) by
    rw [tsum_mul_left]
    ring]
  congr 1
  rw [← Equiv.tsum_eq (Equiv.subRight n)]
  refine tsum_congr (fun k => ?_)
  change Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (muOfInt hq m) ((x, ω).1 - lambdaOfInt hq ((Equiv.subRight n) k)) : ℂ)) *
        f ((x, ω).1 - lambdaOfInt hq ((Equiv.subRight n) k) - lambdaOfInt hq n) *
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq ((Equiv.subRight n) k)) (x, ω).2 : ℂ)) =
      C * (f ((x, ω).1 - lambdaOfInt hq k) *
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq k) (x, ω).2 : ℂ)))
  have hsub : lambdaOfInt hq ((Equiv.subRight n) k) =
      lambdaOfInt hq k - lambdaOfInt hq n := by
    change lambdaOfInt hq (k - n) = _
    have h := lambdaOfInt_add hq (k - n) n
    have hkn : lambdaOfInt hq (k - n + n) = lambdaOfInt hq k := by
      congr 1
      abel
    rw [hkn] at h
    have : lambdaOfInt hq (k - n) = lambdaOfInt hq k - lambdaOfInt hq n := by
      rw [h]
      abel
    exact this
  rw [hsub]
  have hfarg : (x, ω).1 - (lambdaOfInt hq k - lambdaOfInt hq n) - lambdaOfInt hq n =
      (x, ω).1 - lambdaOfInt hq k := by
    change x - (lambdaOfInt hq k - lambdaOfInt hq n) - lambdaOfInt hq n = x - lambdaOfInt hq k
    abel
  rw [hfarg]
  have hphase1 :
      (dotProduct (muOfInt hq m) ((x, ω).1 - (lambdaOfInt hq k - lambdaOfInt hq n)) : ℂ) =
        (dotProduct (muOfInt hq m) x : ℂ) -
          (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ) +
          (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ) := by
    change ((dotProduct (muOfInt hq m) (x - (lambdaOfInt hq k - lambdaOfInt hq n)) : ℝ) : ℂ) = _
    have hrw : dotProduct (muOfInt hq m) (x - (lambdaOfInt hq k - lambdaOfInt hq n)) =
        dotProduct (muOfInt hq m) x - dotProduct (muOfInt hq m) (lambdaOfInt hq k) +
          dotProduct (muOfInt hq m) (lambdaOfInt hq n) := by
      have h1 : x - (lambdaOfInt hq k - lambdaOfInt hq n) =
          x + (-lambdaOfInt hq k) + lambdaOfInt hq n := by
        abel
      rw [h1, dotProduct_add_right, dotProduct_add_right,
        show (-lambdaOfInt hq k : RealCoord d) = -(lambdaOfInt hq k) from rfl]
      rw [show dotProduct (muOfInt hq m) (-(lambdaOfInt hq k)) =
        -dotProduct (muOfInt hq m) (lambdaOfInt hq k) from by
          rw [dotProduct_comm, dotProduct_neg_left, dotProduct_comm]]
      ring
    rw [hrw]
    push_cast
    ring
  rw [hphase1]
  have hphase2 :
      (dotProduct (lambdaOfInt hq k - lambdaOfInt hq n) (x, ω).2 : ℂ) =
        (dotProduct (lambdaOfInt hq k) ω : ℂ) -
          (dotProduct (lambdaOfInt hq n) ω : ℂ) := by
    change ((dotProduct (lambdaOfInt hq k - lambdaOfInt hq n) ω : ℝ) : ℂ) = _
    have hrw : dotProduct (lambdaOfInt hq k - lambdaOfInt hq n) ω =
        dotProduct (lambdaOfInt hq k) ω - dotProduct (lambdaOfInt hq n) ω := by
      rw [show lambdaOfInt hq k - lambdaOfInt hq n =
          lambdaOfInt hq k + (-lambdaOfInt hq n) from by abel,
        dotProduct_add_left,
        show (-lambdaOfInt hq n : RealCoord d) = -(lambdaOfInt hq n) from rfl,
        dotProduct_neg_left]
      ring
    rw [hrw]
    push_cast
    ring
  rw [hphase2]
  have hmulamn : Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ)) = 1 := by
    rw [show (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ) =
        (dotProduct (lambdaOfInt hq n) (muOfInt hq m) : ℂ) from by
      rw [dotProduct_comm]]
    exact exp_twoPiI_dot_lambda_mu hq n m
  have hmulamk : Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ)) = 1 := by
    rw [show (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ) =
        (dotProduct (lambdaOfInt hq k) (muOfInt hq m) : ℂ) from by
      rw [dotProduct_comm]]
    exact exp_twoPiI_dot_lambda_mu hq k m
  have h1 : Complex.exp (2 * Real.pi * Complex.I *
      ((dotProduct (muOfInt hq m) x : ℂ) -
        (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ) +
        (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) x : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ)))⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ)) := by
    rw [show (2 * Real.pi * Complex.I *
        ((dotProduct (muOfInt hq m) x : ℂ) -
          (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ) +
          (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ))) =
        (2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) x : ℂ)) +
          (-(2 * Real.pi * Complex.I *
            (dotProduct (muOfInt hq m) (lambdaOfInt hq k) : ℂ))) +
          (2 * Real.pi * Complex.I *
            (dotProduct (muOfInt hq m) (lambdaOfInt hq n) : ℂ)) by
      ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg]
  rw [h1, hmulamk, hmulamn]
  have h2 : Complex.exp (2 * Real.pi * Complex.I *
      ((dotProduct (lambdaOfInt hq k) ω : ℂ) - (dotProduct (lambdaOfInt hq n) ω : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq k) ω : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) ω : ℂ)))⁻¹ := by
    rw [show (2 * Real.pi * Complex.I *
        ((dotProduct (lambdaOfInt hq k) ω : ℂ) - (dotProduct (lambdaOfInt hq n) ω : ℂ))) =
        (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq k) ω : ℂ)) +
          (-(2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ))) by
      ring,
      Complex.exp_add, Complex.exp_neg]
  rw [h2]
  rw [hC]
  have hCexp : Complex.exp (2 * Real.pi * Complex.I *
        ((dotProduct (muOfInt hq m) x : ℂ) - (dotProduct (lambdaOfInt hq n) ω : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) x : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) ω : ℂ)))⁻¹ := by
    rw [show (2 * Real.pi * Complex.I *
        ((dotProduct (muOfInt hq m) x : ℂ) - (dotProduct (lambdaOfInt hq n) ω : ℂ))) =
        (2 * Real.pi * Complex.I * (dotProduct (muOfInt hq m) x : ℂ)) +
          (-(2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ))) by
      ring,
      Complex.exp_add, Complex.exp_neg]
  rw [hCexp]
  ring

/-! ### Definition block E: raw norm-square -/

/-- The raw Zak norm-square. This is the genuinely periodic quantity attached
to `zakRaw`; unlike `zakRaw` itself, it is invariant under the phase-lattice
shifts. -/
noncomputable def zakNormSqRaw {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseSpace d → ℝ :=
  fun p => ‖zakRaw hq f p‖ ^ 2

theorem zakNormSqRaw_continuous {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    Continuous (zakNormSqRaw (d := d) (q := q) hq f) := by
  simpa [zakNormSqRaw] using ((zakRaw_contDiff hq f).continuous.norm.pow 2)

theorem zakNormSqRaw_shift_time {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) (x ω : RealCoord d) :
    zakNormSqRaw hq f (x + lambdaOfInt hq n, ω) = zakNormSqRaw hq f (x, ω) := by
  unfold zakNormSqRaw
  rw [zakRaw_shift_time hq f n x ω, norm_mul]
  have hnorm :
      ‖Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ))‖ = 1 := by
    have hphase :
        2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) ω : ℂ) =
          (((2 * Real.pi * dotProduct (lambdaOfInt hq n) ω : ℝ) : ℂ) * Complex.I) := by
      norm_num
      ring
    rw [hphase, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm]
  simp

theorem zakNormSqRaw_shift_freq {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (m : Fin d → ℤ) (x ω : RealCoord d) :
    zakNormSqRaw hq f (x, ω + muOfInt hq m) = zakNormSqRaw hq f (x, ω) := by
  unfold zakNormSqRaw
  rw [zakRaw_shift_freq hq f m x ω]

/-! ### Definition block F: representative-based torus Zak -/

/-- Fixed torus-side representative of the Zak transform.

This evaluates `zakRaw` on the canonical fundamental-domain representative
`phaseRep hq z`. It is **not** a genuine descent of the complex-valued Zak
transform to the torus; different lifts of the same torus point can differ by
the nontrivial Zak phase. This object exists only as a fixed representative
for `L²` and energy bookkeeping. -/
noncomputable def zakTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseTorus d → ℂ :=
  fun z => zakRaw hq f (phaseRep hq z)

theorem zakTorus_comp_phaseToTorus_of_mem_fundamental {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) {p : PhaseSpace d}
    (hp : p.1 ∈ Q hq ∧ p.2 ∈ Qdual hq) :
    zakTorus hq f (phaseToTorus hq p) = zakRaw hq f p := by
  simp [zakTorus, phaseRep_phaseToTorus_eq_self_of_mem_fundamental hq hp]

theorem zakNormSqRaw_phaseRep_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    zakNormSqRaw hq f p = zakNormSqRaw hq f (phaseRep hq (phaseToTorus hq p)) := by
  rcases exists_phaseRep_phaseToTorus_shifts hq p with ⟨n, m, hp⟩
  conv_lhs => rw [hp]
  rw [zakNormSqRaw_shift_freq hq f m
    ((phaseRep hq (phaseToTorus hq p)).1 + lambdaOfInt hq n)
    ((phaseRep hq (phaseToTorus hq p)).2)]
  rw [zakNormSqRaw_shift_time hq f n
    ((phaseRep hq (phaseToTorus hq p)).1)
    ((phaseRep hq (phaseToTorus hq p)).2)]

theorem zakTorus_normSq_comp_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    ‖zakTorus hq f (phaseToTorus hq p)‖ ^ 2 = zakNormSqRaw hq f p := by
  rw [zakNormSqRaw_phaseRep_phaseToTorus hq f p]
  simp [zakTorus, zakNormSqRaw]

/-- Pointwise rewrapping formula for `zakRaw`.

An arbitrary phase point is an integer Zak-lattice shift of the chosen fundamental representative
of its torus class.  This lemma records the corresponding scalar twist on `zakRaw`. -/
theorem exists_zakRaw_eq_twist_zakTorus_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    ∃ n m : Fin d → ℤ,
      p = ((phaseRep hq (phaseToTorus hq p)).1 + lambdaOfInt hq n,
        (phaseRep hq (phaseToTorus hq p)).2 + muOfInt hq m) ∧
      zakRaw hq f p =
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) (phaseRep hq (phaseToTorus hq p)).2 : ℂ)) *
          zakTorus hq f (phaseToTorus hq p) := by
  rcases exists_phaseRep_phaseToTorus_shifts hq p with ⟨n, m, hp⟩
  refine ⟨n, m, hp, ?_⟩
  conv_lhs => rw [hp]
  rw [zakRaw_shift_freq hq f m
    ((phaseRep hq (phaseToTorus hq p)).1 + lambdaOfInt hq n)
    ((phaseRep hq (phaseToTorus hq p)).2)]
  rw [zakRaw_shift_time hq f n
    ((phaseRep hq (phaseToTorus hq p)).1)
    ((phaseRep hq (phaseToTorus hq p)).2)]
  rfl

/-- Pointwise rewrapping formula for `zakRaw`, with the canonical floor-valued rewrap shifts. -/
theorem zakRaw_eq_rewrap_phase_zakTorus_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    zakRaw hq f p =
      Complex.exp (2 * Real.pi * Complex.I *
        (dotProduct (lambdaOfInt hq (phaseRepTimeShift hq p))
          (phaseRep hq (phaseToTorus hq p)).2 : ℂ)) *
        zakTorus hq f (phaseToTorus hq p) := by
  let n := phaseRepTimeShift hq p
  let m := phaseRepFreqShift hq p
  have hp := phaseRep_phaseToTorus_eq_add hq p
  conv_lhs => rw [hp]
  rw [zakRaw_shift_freq hq f m
    ((phaseRep hq (phaseToTorus hq p)).1 + lambdaOfInt hq n)
    ((phaseRep hq (phaseToTorus hq p)).2)]
  rw [zakRaw_shift_time hq f n
    ((phaseRep hq (phaseToTorus hq p)).1)
    ((phaseRep hq (phaseToTorus hq p)).2)]
  rfl

/-- Compatibility alias: the Euclidean Zak-side object that downstream smooth
arguments should use is just `zakRaw` itself. -/
noncomputable def zakLift {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) : PhaseSpace d → ℂ :=
  zakRaw hq f

@[simp] theorem zakLift_apply {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    zakLift hq f p = zakRaw hq f p := rfl

theorem zakLift_contDiff {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (zakLift hq f) := by
  simpa [zakLift] using zakRaw_contDiff hq f

end Common
end SchwartzGaborFrames
