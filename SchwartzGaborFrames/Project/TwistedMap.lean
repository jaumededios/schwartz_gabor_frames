/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.TwistedPeriodicity
import SchwartzGaborFrames.Project.LambdaQ
import SchwartzGaborFrames.Project.FrameCriterionPositivity

/-!
# Project/TwistedMap

The explicit twisted map `F : PhaseSlice q → ComplexCoord q` built from a
hypothetical Schwartz frame window.
-/

namespace SchwartzGaborFrames
namespace Project

open Common

/-! ### Definition block A: embeddings and the twisted map -/

/-- `positionEmbed hq hqd` embeds the first `q` real coordinates into
the ambient `d` coordinates, zero-padding and then applying the inverse
Zak rescaling on the time side.
-/
noncomputable def positionEmbed {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) :
    RealCoord q → RealCoord d :=
  fun x => freqRescale (d := d) hq (embedFirst hqd x)

noncomputable def positionEmbedCLM {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) :
    RealCoord q →L[ℝ] RealCoord d :=
  { toLinearMap := (freqRescale (d := d) hq).comp (embedFirst hqd)
    cont := ((freqRescale (d := d) hq).comp (embedFirst hqd)).continuous_of_finiteDimensional }

/-- `frequencyEmbed hq hqd` is the first-`q` zero-padded embedding
followed by the inverse Zak rescaling on the frequency side, i.e.
`timeRescale hq ∘ embedFirst hqd`.
-/
noncomputable def frequencyEmbed {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) :
    RealCoord q → RealCoord d :=
  fun x => timeRescale (d := d) hq (embedFirst hqd x)

noncomputable def frequencyEmbedCLM {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) :
    RealCoord q →L[ℝ] RealCoord d :=
  { toLinearMap := (timeRescale (d := d) hq).comp (embedFirst hqd)
    cont := ((timeRescale (d := d) hq).comp (embedFirst hqd)).continuous_of_finiteDimensional }

/-- The Euclidean slice embedding used in the twisted-map construction. This is the right
object to compose with `zakRaw`, since both source and target are normed vector spaces. -/
noncomputable def twistedArgumentCLM {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) :
    PhaseSlice q →L[ℝ] PhaseSpace d :=
  (positionEmbedCLM (d := d) (q := q) hq hqd).prodMap
    (frequencyEmbedCLM (d := d) (q := q) hq hqd)

@[simp] theorem twistedArgumentCLM_apply {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (p : PhaseSlice q) :
    twistedArgumentCLM (d := d) (q := q) hq hqd p =
      (positionEmbed hq hqd p.1, frequencyEmbed hq hqd p.2) := rfl

noncomputable def twistedComponent {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (g : SchwartzMap (RealCoord d) ℂ) (r : Fin q) (p : PhaseSlice q) : ℂ :=
  zakRaw hq (shiftedWindowSchwartz g r) (twistedArgumentCLM hq hqd p)

noncomputable def twistedMap {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (g : SchwartzMap (RealCoord d) ℂ) (p : PhaseSlice q) : ComplexCoord q :=
  fun r => twistedComponent hq hqd g r p

private noncomputable def padInt {d q : ℕ} (_hqd : q ≤ d) (n : Fin q → ℤ) : Fin d → ℤ :=
  fun i => if h : (i : ℕ) < q then n ⟨i, h⟩ else 0

private theorem positionEmbed_intVec_eq_lambdaOfInt {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (n : Fin q → ℤ) :
    positionEmbed hq hqd (intVec n) = lambdaOfInt hq (padInt hqd n) := by
  funext i
  by_cases hi : (i : ℕ) < q
  · simp [positionEmbed, freqRescale, lambdaOfInt, padInt, intVec,
      embedFirst_apply_lt, hi]
  · have hige : q ≤ (i : ℕ) := le_of_not_gt hi
    simp [positionEmbed, freqRescale, lambdaOfInt, padInt, embedFirst_apply_ge, hi, hige]

private theorem frequencyEmbed_intVec_eq_muOfInt {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (m : Fin q → ℤ) :
    frequencyEmbed hq hqd (intVec m) = muOfInt hq (padInt hqd m) := by
  funext i
  by_cases hi : (i : ℕ) < q
  · simp [frequencyEmbed, timeRescale, muOfInt, padInt, intVec,
      embedFirst_apply_lt, hi]
  · have hige : q ≤ (i : ℕ) := le_of_not_gt hi
    simp [frequencyEmbed, timeRescale, muOfInt, padInt, embedFirst_apply_ge, hi, hige]

private theorem positionEmbed_add_intVec {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (u : RealCoord q) (n : Fin q → ℤ) :
    positionEmbed hq hqd (u + intVec n) =
      positionEmbed hq hqd u + lambdaOfInt hq (padInt hqd n) := by
  change positionEmbedCLM (d := d) (q := q) hq hqd (u + intVec n) =
    positionEmbed hq hqd u + lambdaOfInt hq (padInt hqd n)
  rw [(positionEmbedCLM (d := d) (q := q) hq hqd).map_add]
  change positionEmbed hq hqd u + positionEmbed hq hqd (intVec n) =
    positionEmbed hq hqd u + lambdaOfInt hq (padInt hqd n)
  rw [positionEmbed_intVec_eq_lambdaOfInt]

private theorem frequencyEmbed_add_intVec {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (v : RealCoord q) (m : Fin q → ℤ) :
    frequencyEmbed hq hqd (v + intVec m) =
      frequencyEmbed hq hqd v + muOfInt hq (padInt hqd m) := by
  change frequencyEmbedCLM (d := d) (q := q) hq hqd (v + intVec m) =
    frequencyEmbed hq hqd v + muOfInt hq (padInt hqd m)
  rw [(frequencyEmbedCLM (d := d) (q := q) hq hqd).map_add]
  change frequencyEmbed hq hqd v + frequencyEmbed hq hqd (intVec m) =
    frequencyEmbed hq hqd v + muOfInt hq (padInt hqd m)
  rw [frequencyEmbed_intVec_eq_muOfInt]

private theorem dotProduct_lambda_pad_frequencyEmbed {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (n : Fin q → ℤ) (v : RealCoord q) :
    Common.dotProduct (lambdaOfInt hq (padInt hqd n)) (frequencyEmbed hq hqd v) =
      Common.dotProduct (intVec n) v := by
  change (∑ i : Fin d, lambdaOfInt hq (padInt hqd n) i * frequencyEmbed hq hqd v i) =
    ∑ i : Fin q, intVec n i * v i
  let fd : ℕ → ℝ := fun i =>
    if hi : i < d then
      lambdaOfInt hq (padInt hqd n) ⟨i, hi⟩ * frequencyEmbed hq hqd v ⟨i, hi⟩
    else 0
  let fq : ℕ → ℝ := fun i =>
    if hi : i < q then intVec n ⟨i, hi⟩ * v ⟨i, hi⟩ else 0
  have hleft :
      (∑ i : Fin d, lambdaOfInt hq (padInt hqd n) i * frequencyEmbed hq hqd v i) =
        Finset.sum (Finset.range d) fd := by
    simpa [fd] using Fin.sum_univ_eq_sum_range fd d
  have hright :
      (∑ i : Fin q, intVec n i * v i) =
        Finset.sum (Finset.range q) fq := by
    simpa [fq] using Fin.sum_univ_eq_sum_range fq q
  rw [hleft, hright]
  rw [← Finset.sum_range_add_sum_Ico _ hqd]
  have hzero : Finset.sum (Finset.Ico q d) fd = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hige : q ≤ i := (Finset.mem_Ico.mp hi).1
    have hid : i < d := (Finset.mem_Ico.mp hi).2
    have hpad : padInt hqd n ⟨i, hid⟩ = 0 := by
      simp [padInt, hige]
    simp [hid, lambdaOfInt, hpad]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hiq : i < q := Finset.mem_range.mp hi
  have hid : i < d := lt_of_lt_of_le hiq hqd
  let fi : Fin d := ⟨i, hid⟩
  by_cases hlast : i + 1 = d
  · have hqeq : q = d := by omega
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (show d ≠ 0 by omega)
    simp [fq, hid, hlast, hqeq, lambdaOfInt, frequencyEmbed, timeRescale, padInt,
      intVec, embedFirst_apply_lt]
    field_simp [hd0]
  · simp [fq, hid, hiq, hlast, lambdaOfInt, frequencyEmbed, timeRescale, padInt, intVec,
      embedFirst_apply_lt]

/-! ### Public theorem block B: smoothness -/

/-- Smoothness of the twisted map, proved directly from the raw Zak transform on Euclidean
phase space. -/
theorem twistedMap_contDiff {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (twistedMap hq hqd g) := by
  rw [contDiff_pi]
  intro r
  simpa [twistedMap, twistedComponent, twistedArgumentCLM_apply, Function.comp] using
    (zakRaw_contDiff hq (shiftedWindowSchwartz g r)).comp
      (twistedArgumentCLM (d := d) (q := q) hq hqd).contDiff

/-! ### Public theorem block C: twisted periodicity -/

theorem twistedMap_isTwistedPeriodic {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    IsTwistedPeriodic (twistedMap hq hqd g) := by
  intro n m p
  ext r
  let n' : Fin d → ℤ := padInt hqd n
  let m' : Fin d → ℤ := padInt hqd m
  have hpos :
      positionEmbed hq hqd (p.1 + intVec n) =
        positionEmbed hq hqd p.1 + lambdaOfInt hq n' := by
    simpa [n'] using positionEmbed_add_intVec hq hqd p.1 n
  have hfreq :
      frequencyEmbed hq hqd (p.2 + intVec m) =
        frequencyEmbed hq hqd p.2 + muOfInt hq m' := by
    simpa [m'] using frequencyEmbed_add_intVec hq hqd p.2 m
  have hphase :
      Complex.exp (2 * Real.pi * Complex.I *
        (Common.dotProduct (lambdaOfInt hq n') (frequencyEmbed hq hqd p.2) : ℂ)) =
          twistPhase n p.2 := by
    unfold twistPhase
    rw [dotProduct_lambda_pad_frequencyEmbed hq hqd]
  unfold twistedMap twistedComponent
  rw [twistedArgumentCLM_apply, phaseShift, hpos, hfreq]
  rw [zakRaw_shift_freq hq (shiftedWindowSchwartz g r) m'
    (positionEmbed hq hqd p.1 + lambdaOfInt hq n') (frequencyEmbed hq hqd p.2)]
  rw [zakRaw_shift_time hq (shiftedWindowSchwartz g r) n'
    (positionEmbed hq hqd p.1) (frequencyEmbed hq hqd p.2)]
  rw [hphase]
  simp [Pi.smul_apply]

theorem twistedMap_nonvanishing_of_frameBounds {d q : ℕ} (hq : 0 < q)
    (hqd : q ≤ d) {g : SchwartzMap (RealCoord d) ℂ}
    (hFrame : IsFrame (lambdaQFamilySchwartz hq g)) (p : PhaseSlice q) :
    twistedMap hq hqd g p ≠ 0 := by
  have hpos :
      0 < shiftedWindowEnergyRaw hq g (twistedArgumentCLM hq hqd p) :=
    shiftedWindowEnergyRaw_pos_everywhere_of_lambdaQ_frameBounds hq hqd hFrame
      (twistedArgumentCLM hq hqd p)
  intro hz
  have hterm :
      ∀ r : Fin q,
        zakNormSqRaw hq (shiftedWindowSchwartz g r) (twistedArgumentCLM hq hqd p) = 0 := by
    intro r
    have hr0 := congrFun hz r
    change twistedComponent hq hqd g r p = 0 at hr0
    unfold zakNormSqRaw
    change ‖twistedComponent hq hqd g r p‖ ^ 2 = 0
    rw [hr0]
    simp
  have hzero :
      shiftedWindowEnergyRaw hq g (twistedArgumentCLM hq hqd p) = 0 := by
    calc
      shiftedWindowEnergyRaw hq g (twistedArgumentCLM hq hqd p)
          = ∑ r : Fin q,
              zakNormSqRaw hq (shiftedWindowSchwartz g r) (twistedArgumentCLM hq hqd p) := by
              rfl
      _ = ∑ r : Fin q, 0 := by
            refine Finset.sum_congr rfl ?_
            intro r _
            exact hterm r
      _ = 0 := by simp
  exact hpos.ne' hzero

theorem exists_smooth_twistedPeriodic_nonvanishing_of_frame
    {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {g : SchwartzMap (RealCoord d) ℂ}
    (hFrame : IsFrame (lambdaQFamilySchwartz hq g)) :
    ∃ F : PhaseSlice q → ComplexCoord q,
      ContDiff ℝ ((⊤ : ℕ∞)) F ∧ IsTwistedPeriodic F ∧ ∀ p, F p ≠ 0 :=
  ⟨twistedMap hq hqd g,
    twistedMap_contDiff hq hqd g,
    twistedMap_isTwistedPeriodic hq hqd g,
    fun p => twistedMap_nonvanishing_of_frameBounds hq hqd hFrame p⟩

/-! ### Public theorem block E: normalized twisted map -/

noncomputable def complexCoordNormSq {q : ℕ} (z : ComplexCoord q) : ℝ :=
  ∑ r, Complex.normSq (z r)

noncomputable def complexCoordNorm {q : ℕ} (z : ComplexCoord q) : ℝ :=
  Real.sqrt (complexCoordNormSq z)

private theorem twistedMap_normSq_eq_shiftedWindowEnergyRaw {d q : ℕ} (hq : 0 < q)
    (hqd : q ≤ d) (g : SchwartzMap (RealCoord d) ℂ) (p : PhaseSlice q) :
    complexCoordNormSq (twistedMap hq hqd g p) =
      ∑ r : Fin q, zakNormSqRaw hq (shiftedWindowSchwartz g r) (twistedArgumentCLM hq hqd p) := by
  unfold complexCoordNormSq twistedMap twistedComponent zakNormSqRaw
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Complex.normSq_eq_norm_sq]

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

private theorem complexCoordNormSq_nonneg {q : ℕ} (z : ComplexCoord q) :
    0 ≤ complexCoordNormSq z := by
  unfold complexCoordNormSq
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private theorem complexCoordNormSq_smul {q : ℕ} (c : ℂ) (z : ComplexCoord q) :
    complexCoordNormSq (c • z) = Complex.normSq c * complexCoordNormSq z := by
  unfold complexCoordNormSq
  simp [Complex.normSq_mul, Finset.mul_sum]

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

noncomputable def twistedMapNormalized {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {g : SchwartzMap (RealCoord d) ℂ}
    (_hFrame : IsFrame (lambdaQFamilySchwartz hq g)) :
    PhaseSlice q → ComplexCoord q :=
  fun p => ((complexCoordNorm (twistedMap hq hqd g p))⁻¹) • twistedMap hq hqd g p

theorem twistedMapNormalized_norm {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {g : SchwartzMap (RealCoord d) ℂ}
    (hFrame : IsFrame (lambdaQFamilySchwartz hq g)) (p : PhaseSlice q) :
    complexCoordNorm (twistedMapNormalized hq hqd hFrame p) = 1 := by
  unfold twistedMapNormalized
  have hne : twistedMap hq hqd g p ≠ 0 :=
    twistedMap_nonvanishing_of_frameBounds hq hqd hFrame p
  have hnonneg : 0 ≤ (complexCoordNorm (twistedMap hq hqd g p))⁻¹ := by
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact (complexCoordNorm_smul_real _ hnonneg _).trans <| by
    simpa using inv_mul_cancel₀ (complexCoordNorm_ne_zero.mpr hne)

theorem twistedMapNormalized_contDiff {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {g : SchwartzMap (RealCoord d) ℂ}
    (hFrame : IsFrame (lambdaQFamilySchwartz hq g)) :
    ContDiff ℝ ((⊤ : ℕ∞)) (twistedMapNormalized hq hqd hFrame) := by
  unfold twistedMapNormalized
  have hnorm :
      ContDiff ℝ ((⊤ : ℕ∞)) (fun p => complexCoordNorm (twistedMap hq hqd g p)) :=
    complexCoordNorm_contDiff (twistedMap_contDiff hq hqd g)
      (fun p => twistedMap_nonvanishing_of_frameBounds hq hqd hFrame p)
  have hinv :
      ContDiff ℝ ((⊤ : ℕ∞)) (fun p => (complexCoordNorm (twistedMap hq hqd g p))⁻¹) :=
    by
      simpa using hnorm.inv (fun p => complexCoordNorm_ne_zero.mpr
        (twistedMap_nonvanishing_of_frameBounds hq hqd hFrame p))
  simpa using hinv.smul (twistedMap_contDiff hq hqd g)

theorem twistedMapNormalized_isTwistedPeriodic {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d)
    {g : SchwartzMap (RealCoord d) ℂ}
    (hFrame : IsFrame (lambdaQFamilySchwartz hq g)) :
    IsTwistedPeriodic (twistedMapNormalized hq hqd hFrame) := by
  unfold twistedMapNormalized
  intro n m p
  have hperiod := twistedMap_isTwistedPeriodic hq hqd g n m p
  simp only
  rw [hperiod]
  have hnorm :
      complexCoordNorm (twistPhase n p.2 • twistedMap hq hqd g p) =
        complexCoordNorm (twistedMap hq hqd g p) :=
    complexCoordNorm_smul_unit _ (norm_twistPhase _ _) _
  rw [hnorm]
  simpa [smul_smul] using smul_comm ((complexCoordNorm (twistedMap hq hqd g p))⁻¹)
    (twistPhase n p.2) (twistedMap hq hqd g p)

end Project
end SchwartzGaborFrames
