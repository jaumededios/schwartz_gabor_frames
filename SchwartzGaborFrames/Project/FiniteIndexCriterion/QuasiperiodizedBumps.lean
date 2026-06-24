/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.FiniteIndexPhaseLattices
import SchwartzGaborFrames.Common.TimeFrequencyShifts
import SchwartzGaborFrames.Common.TwistedPeriodicity

/-!
# Project/FiniteIndexCriterion/QuasiperiodizedBumps

Local finite-sum infrastructure for the positive standard construction.

The full M1 bump construction will use locally finite quasiperiodic sums over the standard phase
lattice. This file starts with the finite-sum model, which isolates the phase, translation, and
smoothness algebra without yet proving the support/local-finiteness theorem.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex

noncomputable section

/-- The Zak twist factor agrees with the ordinary modulation phase whose frequency is the integer
time-shift vector. -/
theorem twistPhase_eq_modulationPhase {d : ℕ} (n : Fin d → ℤ) (v : RealCoord d) :
    twistPhase n v = modulationPhase (intVec n) v := by
  unfold twistPhase modulationPhase
  congr 1
  push_cast
  ring_nf

/-- Smoothness of the scalar Zak twist factor as a function of the frequency variable. -/
theorem twistPhase_contDiff_realCoord {d : ℕ} (n : Fin d → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun v : RealCoord d => twistPhase n v) := by
  simpa [twistPhase_eq_modulationPhase] using modulationPhase_contDiff (intVec n)

/-- Smoothness of the scalar Zak twist factor as a function on phase space. -/
theorem twistPhase_contDiff_phaseSpace {d : ℕ} (n : Fin d → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => twistPhase n p.2) := by
  exact (twistPhase_contDiff_realCoord n).comp contDiff_snd

theorem twistPhase_ne_zero {d : ℕ} (n : Fin d → ℤ) (v : RealCoord d) :
    twistPhase n v ≠ 0 := by
  unfold twistPhase
  exact Complex.exp_ne_zero _

/-- Finite truncation of the standard quasiperiodization sum. -/
def quasiPeriodizeFinite {d : ℕ}
    (s : Finset (StandardPhaseIndex d)) (ρ : PhaseSpace d → ℂ) :
    PhaseSpace d → ℂ :=
  fun p => ∑ a ∈ s, twistPhase a.1 p.2 * ρ (p - standardPhasePoint a)

/-- Formal infinite standard quasiperiodization sum.

The useful evaluation theorem below reduces this `tsum` to a finite sum whenever the translated
bump has finite support at the point under consideration. -/
def quasiPeriodize {d : ℕ} (ρ : PhaseSpace d → ℂ) :
    PhaseSpace d → ℂ :=
  fun p => ∑' a : StandardPhaseIndex d, twistPhase a.1 p.2 * ρ (p - standardPhasePoint a)

/-- If all nonzero terms at a point are contained in a finite set, the infinite periodization
evaluates to the corresponding finite truncation. -/
theorem quasiPeriodize_eq_quasiPeriodizeFinite_of_support_subset {d : ℕ}
    (s : Finset (StandardPhaseIndex d)) (ρ : PhaseSpace d → ℂ) (p : PhaseSpace d)
    (hzero : ∀ a : StandardPhaseIndex d, a ∉ s → ρ (p - standardPhasePoint a) = 0) :
    quasiPeriodize ρ p = quasiPeriodizeFinite s ρ p := by
  unfold quasiPeriodize quasiPeriodizeFinite
  exact tsum_eq_sum (s := s) fun a ha => by simp [hzero a ha]

/-- A finite quasiperiodization truncation of a smooth scalar bump is smooth. -/
theorem quasiPeriodizeFinite_contDiff {d : ℕ}
    (s : Finset (StandardPhaseIndex d)) {ρ : PhaseSpace d → ℂ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞)) ρ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (quasiPeriodizeFinite s ρ) := by
  unfold quasiPeriodizeFinite
  refine ContDiff.sum ?_
  intro a _
  exact (twistPhase_contDiff_phaseSpace a.1).mul
    (hρ.comp ((contDiff_id : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => p)).sub
      contDiff_const))

/-! ### Quasiperiodicity algebra -/

/-- Translate standard phase indices by a fixed standard phase index. -/
def standardPhaseIndexAdd {d : ℕ} (b : StandardPhaseIndex d) :
    StandardPhaseIndex d ≃ StandardPhaseIndex d where
  toFun a := (a.1 + b.1, a.2 + b.2)
  invFun a := (a.1 - b.1, a.2 - b.2)
  left_inv := by
    intro a
    ext i <;> simp
  right_inv := by
    intro a
    ext i <;> simp

/-- The standard phase point map is additive in its integer index. -/
theorem standardPhasePoint_add {d : ℕ} (a b : StandardPhaseIndex d) :
    standardPhasePoint (a.1 + b.1, a.2 + b.2) =
      standardPhasePoint a + standardPhasePoint b := by
  ext i <;> simp [standardPhasePoint, intVec]

/-- The standard phase point map commutes with integer scaling of its index. -/
theorem standardPhasePoint_zsmul {d : ℕ} (z : ℤ) (a : StandardPhaseIndex d) :
    standardPhasePoint (z • a.1, z • a.2) = z • standardPhasePoint a := by
  ext i <;> simp [standardPhasePoint, intVec]

/-- Membership in the standard phase lattice is the same as having a concrete standard integer
phase index. -/
theorem standardPhaseLattice_mem_iff_exists_standardPhasePoint {d : ℕ}
    (x : PhaseSpace d) :
    x ∈ standardPhaseLattice (d := d) ↔
      ∃ a : StandardPhaseIndex d, standardPhasePoint a = x := by
  constructor
  · intro hx
    change x ∈ Submodule.span ℤ (Set.range (standardPhasePoint (d := d))) at hx
    exact Submodule.span_induction
      (p := fun x (_ : x ∈ Submodule.span ℤ (Set.range (standardPhasePoint (d := d)))) =>
        ∃ a : StandardPhaseIndex d, standardPhasePoint a = x)
      (fun _ hy => hy)
      ⟨0, by ext i <;> simp [standardPhasePoint, intVec]⟩
      (fun _ _ _ _ hx hy => by
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, rfl⟩
        exact ⟨(a.1 + b.1, a.2 + b.2), standardPhasePoint_add a b⟩)
      (fun z _ _ hx => by
        rcases hx with ⟨a, rfl⟩
        exact ⟨(z • a.1, z • a.2), standardPhasePoint_zsmul z a⟩)
      hx
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

/-- A nonzero integer has real absolute value at least `1`. -/
theorem one_le_abs_int_cast_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

/-- A nonzero integer coordinate vector has a nonzero coordinate. -/
theorem exists_apply_ne_zero_of_fun_ne_zero {d : ℕ} {n : Fin d → ℤ}
    (hn : n ≠ 0) : ∃ i, n i ≠ 0 := by
  by_contra h
  apply hn
  funext i
  exact not_not.mp (not_exists.mp h i)

/-- Every nonzero standard phase lattice point has norm at least `1`. -/
theorem standardPhasePoint_norm_ge_one_of_ne_zero {d : ℕ} (a : StandardPhaseIndex d)
    (ha : a ≠ 0) :
    1 ≤ ‖standardPhasePoint a‖ := by
  have hsplit : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h
    apply ha
    have htime : a.1 = 0 := by
      by_contra htime
      exact h (Or.inl htime)
    have hfreq : a.2 = 0 := by
      by_contra hfreq
      exact h (Or.inr hfreq)
    ext i <;> simp [htime, hfreq]
  rcases hsplit with htime | hfreq
  · rcases exists_apply_ne_zero_of_fun_ne_zero htime with ⟨i, hi⟩
    have hcoord : 1 ≤ |((a.1 i : ℤ) : ℝ)| := one_le_abs_int_cast_of_ne_zero hi
    have hcoord_le : |((a.1 i : ℤ) : ℝ)| ≤ ‖standardPhasePoint a‖ := by
      have hpi : |((a.1 i : ℤ) : ℝ)| ≤ ‖(standardPhasePoint a).1‖ := by
        simpa [standardPhasePoint, intVec, Real.norm_eq_abs] using
          (norm_le_pi_norm (standardPhasePoint a).1 i)
      exact hpi.trans (norm_fst_le (standardPhasePoint a))
    exact hcoord.trans hcoord_le
  · rcases exists_apply_ne_zero_of_fun_ne_zero hfreq with ⟨i, hi⟩
    have hcoord : 1 ≤ |((a.2 i : ℤ) : ℝ)| := one_le_abs_int_cast_of_ne_zero hi
    have hcoord_le : |((a.2 i : ℤ) : ℝ)| ≤ ‖standardPhasePoint a‖ := by
      have hpi : |((a.2 i : ℤ) : ℝ)| ≤ ‖(standardPhasePoint a).2‖ := by
        simpa [standardPhasePoint, intVec, Real.norm_eq_abs] using
          (norm_le_pi_norm (standardPhasePoint a).2 i)
      exact hpi.trans (norm_snd_le (standardPhasePoint a))
    exact hcoord.trans hcoord_le

/-- The standard phase point map sends only the zero standard index to zero. -/
theorem standardPhasePoint_eq_zero_iff {d : ℕ} (a : StandardPhaseIndex d) :
    standardPhasePoint a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext i
    · have htime : (((a.1 i : ℤ) : ℝ) = 0) := by
        simpa [standardPhasePoint, intVec] using congrArg (fun x : PhaseSpace d => x.1 i) h
      exact_mod_cast htime
    · have hfreq : (((a.2 i : ℤ) : ℝ) = 0) := by
        simpa [standardPhasePoint, intVec] using congrArg (fun x : PhaseSpace d => x.2 i) h
      exact_mod_cast hfreq
  · intro h
    rw [h]
    ext i <;> simp [standardPhasePoint, intVec]

/-- Integer phase shifts are addition by the corresponding standard phase point. -/
theorem phaseShift_eq_add_standardPhasePoint {d : ℕ} (n m : Fin d → ℤ)
    (p : PhaseSpace d) :
    phaseShift n m p = p + standardPhasePoint ((n, m) : StandardPhaseIndex d) := by
  ext i <;> simp [phaseShift, standardPhasePoint, intVec]

/-- A Zak-quasiperiodic scalar has standard-shift-invariant norm. -/
theorem IsZakQuasiperiodic.norm_phaseShift {d : ℕ} {F : PhaseSpace d → ℂ}
    (hF : IsZakQuasiperiodic F) (n m : Fin d → ℤ) (p : PhaseSpace d) :
    ‖F (phaseShift n m p)‖ = ‖F p‖ := by
  simpa [IsZakQuasiperiodic] using IsTwistedPeriodic.norm (E := ℂ) hF n m p

/-- A Zak-quasiperiodic scalar has norm invariant under subtracting any concrete standard phase
lattice point. -/
theorem IsZakQuasiperiodic.norm_sub_standardPhasePoint {d : ℕ} {F : PhaseSpace d → ℂ}
    (hF : IsZakQuasiperiodic F) (a : StandardPhaseIndex d) (p : PhaseSpace d) :
    ‖F (p - standardPhasePoint a)‖ = ‖F p‖ := by
  have hshift : p - standardPhasePoint a = phaseShift (-a.1) (-a.2) p := by
    rw [phaseShift_eq_add_standardPhasePoint]
    ext i <;> simp [standardPhasePoint, intVec, sub_eq_add_neg]
  rw [hshift, IsZakQuasiperiodic.norm_phaseShift hF]

/-- The formal standard quasiperiodization sum satisfies the scalar Zak quasiperiodicity law. -/
theorem quasiPeriodize_quasiperiodic {d : ℕ} (ρ : PhaseSpace d → ℂ) :
    IsZakQuasiperiodic (quasiPeriodize ρ) := by
  intro n m p
  let b : StandardPhaseIndex d := (n, m)
  unfold quasiPeriodize
  rw [← (standardPhaseIndexAdd b).tsum_eq
    (fun a : StandardPhaseIndex d => twistPhase a.1 (phaseShift n m p).2 *
      ρ (phaseShift n m p - standardPhasePoint a))]
  rw [← tsum_mul_left]
  refine tsum_congr ?_
  intro a
  have harg : phaseShift n m p - standardPhasePoint (standardPhaseIndexAdd b a) =
      p - standardPhasePoint a := by
    rw [phaseShift_eq_add_standardPhasePoint n m p]
    change p + standardPhasePoint b - standardPhasePoint (a.1 + b.1, a.2 + b.2) =
      p - standardPhasePoint a
    rw [standardPhasePoint_add a b]
    ext i <;> simp [sub_eq_add_neg, add_assoc, add_comm]
  have htwist : twistPhase (standardPhaseIndexAdd b a).1 (phaseShift n m p).2 =
      twistPhase a.1 p.2 * twistPhase n p.2 := by
    change twistPhase (a.1 + b.1) (p.2 + intVec m) =
      twistPhase a.1 p.2 * twistPhase n p.2
    rw [twistPhase_shift_freq]
    rw [twistPhase_add_time]
  rw [harg, htwist]
  ring

/-! ### Finite endpoint for translated compact supports -/

/-- Integer coordinate vectors bounded in every coordinate form a finite set. -/
theorem finite_int_vectors_bounded {d : ℕ} (M : ℤ) :
    {n : Fin d → ℤ | ∀ i, n i ∈ Set.Icc (-M) M}.Finite := by
  exact Set.Finite.pi' fun _ => Set.finite_Icc (-M) M

/-- Standard phase indices bounded in every time and frequency coordinate form a finite set. -/
theorem finite_standardPhaseIndex_coord_bounded {d : ℕ} (M : ℤ) :
    {a : StandardPhaseIndex d |
      (∀ i, a.1 i ∈ Set.Icc (-M) M) ∧
        (∀ i, a.2 i ∈ Set.Icc (-M) M)}.Finite := by
  exact ((finite_int_vectors_bounded (d := d) M).prod
    (finite_int_vectors_bounded (d := d) M)).subset fun _ ha => ha

/-- A coordinate of a phase-space time vector is bounded by the whole phase-space norm. -/
theorem phaseSpace_time_abs_apply_le_norm {d : ℕ} (p : PhaseSpace d) (i : Fin d) :
    |p.1 i| ≤ ‖p‖ := by
  have hcoord : |p.1 i| ≤ ‖p.1‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm p.1 i)
  exact hcoord.trans (norm_fst_le p)

/-- A coordinate of a phase-space frequency vector is bounded by the whole phase-space norm. -/
theorem phaseSpace_freq_abs_apply_le_norm {d : ℕ} (p : PhaseSpace d) (i : Fin d) :
    |p.2 i| ≤ ‖p‖ := by
  have hcoord : |p.2 i| ≤ ‖p.2‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm p.2 i)
  exact hcoord.trans (norm_snd_le p)

/-- An integer whose real absolute value is bounded by `B` lies in the integer box cut out by
`⌈B⌉`. -/
theorem int_mem_Icc_neg_ceil_of_abs_cast_le (z : ℤ) {B : ℝ}
    (hz : |(z : ℝ)| ≤ B) :
    z ∈ Set.Icc (-(⌈B⌉ : ℤ)) ⌈B⌉ := by
  constructor
  · have hB : B ≤ (⌈B⌉ : ℤ) := Int.le_ceil B
    have hzlow : -B ≤ (z : ℝ) := (abs_le.mp hz).1
    have hreal : (-(⌈B⌉ : ℤ) : ℝ) ≤ (z : ℝ) :=
      (neg_le_neg hB).trans hzlow
    exact_mod_cast hreal
  · have hB : B ≤ (⌈B⌉ : ℤ) := Int.le_ceil B
    have hzup : (z : ℝ) ≤ B := (abs_le.mp hz).2
    exact_mod_cast hzup.trans hB

/-- Standard phase indices whose standard phase points have bounded norm form a finite set. -/
theorem finite_standardPhaseIndex_norm_bounded {d : ℕ} (B : ℝ) :
    {a : StandardPhaseIndex d | ‖standardPhasePoint a‖ ≤ B}.Finite := by
  refine (finite_standardPhaseIndex_coord_bounded (d := d) (⌈B⌉ : ℤ)).subset ?_
  intro a ha
  constructor
  · intro i
    have hcoord : |((a.1 i : ℤ) : ℝ)| ≤ B := by
      calc
        |((a.1 i : ℤ) : ℝ)| = |(standardPhasePoint a).1 i| := by
          simp [standardPhasePoint, intVec]
        _ ≤ ‖standardPhasePoint a‖ :=
          phaseSpace_time_abs_apply_le_norm (standardPhasePoint a) i
        _ ≤ B := ha
    exact int_mem_Icc_neg_ceil_of_abs_cast_le (a.1 i) hcoord
  · intro i
    have hcoord : |((a.2 i : ℤ) : ℝ)| ≤ B := by
      calc
        |((a.2 i : ℤ) : ℝ)| = |(standardPhasePoint a).2 i| := by
          simp [standardPhasePoint, intVec]
        _ ≤ ‖standardPhasePoint a‖ :=
          phaseSpace_freq_abs_apply_le_norm (standardPhasePoint a) i
        _ ≤ B := ha
    exact int_mem_Icc_neg_ceil_of_abs_cast_le (a.2 i) hcoord

/-- Standard lattice indices whose translated support can meet a source set. -/
def standardPhaseIndicesMeeting {d : ℕ} (C K : Set (PhaseSpace d)) :
    Set (StandardPhaseIndex d) :=
  {a | ∃ p ∈ C, p - standardPhasePoint a ∈ K}

/-- If a support-meeting set of standard phase indices is coordinate-bounded, then it is finite. -/
theorem standardPhaseIndicesMeeting_finite_of_coord_bound {d : ℕ}
    (C K : Set (PhaseSpace d)) (M : ℤ)
    (hbound :
      ∀ a ∈ standardPhaseIndicesMeeting (d := d) C K,
        (∀ i, a.1 i ∈ Set.Icc (-M) M) ∧
          (∀ i, a.2 i ∈ Set.Icc (-M) M)) :
    (standardPhaseIndicesMeeting (d := d) C K).Finite :=
  (finite_standardPhaseIndex_coord_bounded (d := d) M).subset hbound

/-- For compact source and support sets, only finitely many standard phase translates can meet. -/
theorem standardPhaseIndicesMeeting_finite_of_isCompact {d : ℕ}
    (C K : Set (PhaseSpace d)) (hC : IsCompact C) (hK : IsCompact K) :
    (standardPhaseIndicesMeeting (d := d) C K).Finite := by
  rcases hC.isBounded.exists_norm_le with ⟨RC, hRC⟩
  rcases hK.isBounded.exists_norm_le with ⟨RK, hRK⟩
  let B : ℝ := |RC| + |RK| + 1
  let M : ℤ := ⌈B⌉
  refine standardPhaseIndicesMeeting_finite_of_coord_bound (d := d) C K M ?_
  intro a ha
  rcases ha with ⟨p, hpC, hpK⟩
  let q : PhaseSpace d := p - standardPhasePoint a
  have hqK : q ∈ K := hpK
  have hqnorm : ‖q‖ ≤ RK := hRK q hqK
  have hpnorm : ‖p‖ ≤ RC := hRC p hpC
  constructor
  · intro i
    have hcoord : (a.1 i : ℝ) = p.1 i - q.1 i := by
      have hsp : standardPhasePoint a = p - q := by
        simp [q]
      have h := congrArg (fun x : PhaseSpace d => x.1 i) hsp
      simpa [standardPhasePoint, intVec] using h
    have habs : |(a.1 i : ℝ)| ≤ B := by
      calc
        |(a.1 i : ℝ)| = |p.1 i - q.1 i| := by rw [hcoord]
        _ ≤ |p.1 i| + |q.1 i| := abs_sub _ _
        _ ≤ ‖p‖ + ‖q‖ := add_le_add
          (phaseSpace_time_abs_apply_le_norm p i)
          (phaseSpace_time_abs_apply_le_norm q i)
        _ ≤ RC + RK := add_le_add hpnorm hqnorm
        _ ≤ B := by
          have hRCabs : RC ≤ |RC| := le_abs_self RC
          have hRKabs : RK ≤ |RK| := le_abs_self RK
          linarith [hRCabs, hRKabs]
    exact int_mem_Icc_neg_ceil_of_abs_cast_le (a.1 i) habs
  · intro i
    have hcoord : (a.2 i : ℝ) = p.2 i - q.2 i := by
      have hsp : standardPhasePoint a = p - q := by
        simp [q]
      have h := congrArg (fun x : PhaseSpace d => x.2 i) hsp
      simpa [standardPhasePoint, intVec] using h
    have habs : |(a.2 i : ℝ)| ≤ B := by
      calc
        |(a.2 i : ℝ)| = |p.2 i - q.2 i| := by rw [hcoord]
        _ ≤ |p.2 i| + |q.2 i| := abs_sub _ _
        _ ≤ ‖p‖ + ‖q‖ := add_le_add
          (phaseSpace_freq_abs_apply_le_norm p i)
          (phaseSpace_freq_abs_apply_le_norm q i)
        _ ≤ RC + RK := add_le_add hpnorm hqnorm
        _ ≤ B := by
          have hRCabs : RC ≤ |RC| := le_abs_self RC
          have hRKabs : RK ≤ |RK| := le_abs_self RK
          linarith [hRCabs, hRKabs]
    exact int_mem_Icc_neg_ceil_of_abs_cast_le (a.2 i) habs

/-! ### Locally finite evaluation and smoothness -/

/-- On a compact source set, a compactly-supported bump quasiperiodizes to one finite
truncation. -/
theorem quasiPeriodize_local_finite_eval_of_hasCompactSupport {d : ℕ}
    {ρ : PhaseSpace d → ℂ} (C : Set (PhaseSpace d)) (hC : IsCompact C)
    (hρ : HasCompactSupport ρ) :
    ∃ s : Finset (StandardPhaseIndex d),
      ∀ p ∈ C, quasiPeriodize ρ p = quasiPeriodizeFinite s ρ p := by
  let A := standardPhaseIndicesMeeting (d := d) C (tsupport ρ)
  have hAfin : A.Finite :=
    standardPhaseIndicesMeeting_finite_of_isCompact C (tsupport ρ) hC hρ
  refine ⟨hAfin.toFinset, ?_⟩
  intro p hpC
  refine quasiPeriodize_eq_quasiPeriodizeFinite_of_support_subset hAfin.toFinset ρ p ?_
  intro a ha
  by_contra hne
  have hy_support : p - standardPhasePoint a ∈ Function.support ρ := by
    simpa [Function.mem_support] using hne
  have hy_tsupport : p - standardPhasePoint a ∈ tsupport ρ :=
    subset_tsupport ρ hy_support
  have haA : a ∈ A := ⟨p, hpC, hy_tsupport⟩
  exact ha (hAfin.mem_toFinset.mpr haA)

/-- Quasiperiodizing a smooth compactly-supported scalar bump gives a smooth function. -/
theorem quasiPeriodize_contDiff {d : ℕ} {ρ : PhaseSpace d → ℂ}
    (hρ_support : HasCompactSupport ρ) (hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ρ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (quasiPeriodize ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases quasiPeriodize_local_finite_eval_of_hasCompactSupport
      (Metric.closedBall p 1) (isCompact_closedBall p 1) hρ_support with
    ⟨s, hs⟩
  have hfinite : ContDiffAt ℝ ((⊤ : ℕ∞)) (quasiPeriodizeFinite s ρ) p :=
    (quasiPeriodizeFinite_contDiff s hρ_smooth).contDiffAt
  have hball : ∀ᶠ q in nhds p, q ∈ Metric.ball p 1 :=
    Metric.ball_mem_nhds p zero_lt_one
  have hclosed : ∀ᶠ q in nhds p, q ∈ Metric.closedBall p 1 :=
    hball.mono fun q hq => by
      exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hq))
  have heq : quasiPeriodize ρ =ᶠ[nhds p] quasiPeriodizeFinite s ρ :=
    hclosed.mono fun q hq => hs q hq
  exact hfinite.congr_of_eventuallyEq heq

/-! ### Translated bump atoms -/

/-- A compact phase-space set is covered by finitely many balls of any fixed positive radius. -/
theorem compact_covered_by_finitely_many_balls {d : ℕ}
    (C : Set (PhaseSpace d)) (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ centers : Finset (PhaseSpace d), C ⊆ ⋃ c ∈ centers, Metric.ball c ε := by
  have hcover : C ⊆ ⋃ c : PhaseSpace d, Metric.ball c ε := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩
  rcases hC.elim_finite_subcover (fun c : PhaseSpace d => Metric.ball c ε)
      (fun _ => Metric.isOpen_ball) hcover with ⟨centers, hcenters⟩
  exact ⟨centers, hcenters⟩

/-- A real compactly-supported phase bump remains compactly supported after coercion to `ℂ`. -/
theorem hasCompactSupport_ofReal_phaseBump {d : ℕ} {ρ : PhaseSpace d → ℝ}
    (hρ : HasCompactSupport ρ) :
    HasCompactSupport (fun p : PhaseSpace d => (ρ p : ℂ)) := by
  rcases exists_compact_iff_hasCompactSupport.2 hρ with ⟨K, hK, hKzero⟩
  refine exists_compact_iff_hasCompactSupport.1 ⟨K, hK, ?_⟩
  intro p hpK
  exact_mod_cast hKzero p hpK

/-- A complex-valued smooth compact bump supported inside a prescribed neighborhood and equal to
`1` at the prescribed center. The zero-off-neighborhood conclusion is the form used by the support
separation arguments. -/
theorem exists_complex_smooth_phase_bump_zero_off {d : ℕ}
    {U : Set (PhaseSpace d)} {c : PhaseSpace d} (hU : U ∈ nhds c) :
    ∃ ρ : PhaseSpace d → ℂ,
      (∀ p, p ∉ U → ρ p = 0) ∧ HasCompactSupport ρ ∧
        ContDiff ℝ ((⊤ : ℕ∞)) ρ ∧ ρ c = 1 := by
  rcases exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hU with
    ⟨ρ, hρ_tsupport, hρ_compact, hρ_smooth, _hρ_range, hρc⟩
  refine ⟨fun p : PhaseSpace d => (ρ p : ℂ), ?_, ?_, ?_, ?_⟩
  · intro p hpU
    have hp_tsupport : p ∉ tsupport ρ := fun hp => hpU (hρ_tsupport hp)
    have hzero : ρ p = 0 := image_eq_zero_of_notMem_tsupport hp_tsupport
    change (ρ p : ℂ) = 0
    rw [hzero]
    norm_num
  · exact hasCompactSupport_ofReal_phaseBump hρ_compact
  · simpa using Complex.ofRealCLM.contDiff.comp hρ_smooth
  · change (ρ c : ℂ) = 1
    rw [hρc]
    norm_num

/-- A complex-valued smooth compact bump equal to `1` on a prescribed closed inner ball and zero
outside a prescribed outer ball around zero. -/
theorem exists_complex_bump_closed_inner_zero_outer {d : ℕ} {rin rout : ℝ}
    (hrin : 0 < rin) (hlt : rin < rout) :
    ∃ ρ : PhaseSpace d → ℂ,
      (∀ p, p ∈ Metric.closedBall (0 : PhaseSpace d) rin → ρ p = 1) ∧
        (∀ p, p ∉ Metric.ball (0 : PhaseSpace d) rout → ρ p = 0) ∧
          HasCompactSupport ρ ∧ ContDiff ℝ ((⊤ : ℕ∞)) ρ := by
  let b : ContDiffBump (0 : PhaseSpace d) :=
    { rIn := rin, rOut := rout, rIn_pos := hrin, rIn_lt_rOut := hlt }
  refine ⟨fun p : PhaseSpace d => (b p : ℂ), ?_, ?_, ?_, ?_⟩
  · intro p hp
    change (b p : ℂ) = 1
    rw [b.one_of_mem_closedBall hp]
    norm_num
  · intro p hp
    change (b p : ℂ) = 0
    rw [b.zero_of_le_dist]
    · norm_num
    · exact le_of_not_gt hp
  · exact hasCompactSupport_ofReal_phaseBump b.hasCompactSupport
  · simpa using Complex.ofRealCLM.contDiff.comp b.contDiff

/-- Translate a phase-space bump so that its center moves by `c`. -/
def translatedPhaseBump {d : ℕ} (ρ : PhaseSpace d → ℂ) (c : PhaseSpace d) :
    PhaseSpace d → ℂ :=
  fun p => ρ (p - c)

theorem translatedPhaseBump_hasCompactSupport {d : ℕ} {ρ : PhaseSpace d → ℂ}
    (c : PhaseSpace d) (hρ : HasCompactSupport ρ) :
    HasCompactSupport (translatedPhaseBump ρ c) := by
  simpa [translatedPhaseBump] using hρ.comp_homeomorph (Homeomorph.subRight c)

theorem translatedPhaseBump_contDiff {d : ℕ} {ρ : PhaseSpace d → ℂ}
    (c : PhaseSpace d) (hρ : ContDiff ℝ ((⊤ : ℕ∞)) ρ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (translatedPhaseBump ρ c) := by
  unfold translatedPhaseBump
  exact hρ.comp ((contDiff_id : ContDiff ℝ ((⊤ : ℕ∞)) (fun p : PhaseSpace d => p)).sub
    contDiff_const)

@[simp] theorem translatedPhaseBump_apply_center {d : ℕ} (ρ : PhaseSpace d → ℂ)
    (c : PhaseSpace d) :
    translatedPhaseBump ρ c c = ρ 0 := by
  simp [translatedPhaseBump]

/-- Quasiperiodize a translated compact bump. These are the scalar test functions used in the
standard positive construction. -/
def quasiperiodizedTranslatedBump {d : ℕ}
    (ρ : PhaseSpace d → ℂ) (c : PhaseSpace d) : PhaseSpace d → ℂ :=
  quasiPeriodize (translatedPhaseBump ρ c)

theorem quasiperiodizedTranslatedBump_contDiff {d : ℕ} {ρ : PhaseSpace d → ℂ}
    (c : PhaseSpace d) (hρ_support : HasCompactSupport ρ)
    (hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞)) ρ) :
    ContDiff ℝ ((⊤ : ℕ∞)) (quasiperiodizedTranslatedBump ρ c) :=
  quasiPeriodize_contDiff (translatedPhaseBump_hasCompactSupport c hρ_support)
    (translatedPhaseBump_contDiff c hρ_smooth)

theorem quasiperiodizedTranslatedBump_quasiperiodic {d : ℕ}
    (ρ : PhaseSpace d → ℂ) (c : PhaseSpace d) :
    IsZakQuasiperiodic (quasiperiodizedTranslatedBump ρ c) :=
  quasiPeriodize_quasiperiodic (translatedPhaseBump ρ c)

theorem quasiperiodizedTranslatedBump_eq_one_of_separated {d : ℕ}
    {ρ : PhaseSpace d → ℂ} {rin rout : ℝ} {c p : PhaseSpace d}
    (hone : ∀ q, q ∈ Metric.closedBall (0 : PhaseSpace d) rin → ρ q = 1)
    (hzero : ∀ q, q ∉ Metric.ball (0 : PhaseSpace d) rout → ρ q = 0)
    (hinner : p - c ∈ Metric.closedBall (0 : PhaseSpace d) rin)
    (hsep :
      ∀ a : StandardPhaseIndex d,
        a ≠ 0 → p - c - standardPhasePoint a ∉ Metric.ball (0 : PhaseSpace d) rout) :
    quasiperiodizedTranslatedBump ρ c p = 1 := by
  rw [quasiperiodizedTranslatedBump, quasiPeriodize_eq_quasiPeriodizeFinite_of_support_subset
    {0} (translatedPhaseBump ρ c) p]
  · simp [quasiPeriodizeFinite, translatedPhaseBump]
    have harg : p - standardPhasePoint (0 : StandardPhaseIndex d) - c = p - c := by
      ext i <;> simp [standardPhasePoint, intVec, sub_eq_add_neg]
    have htwist : twistPhase (0 : Fin d → ℤ) p.2 = 1 := by
      unfold twistPhase Common.dotProduct intVec
      simp
    rw [harg, hone (p - c) hinner, htwist]
    norm_num
  · intro a ha
    have ha_ne : a ≠ 0 := by
      simpa using ha
    unfold translatedPhaseBump
    rw [hzero]
    intro hball
    exact hsep a ha_ne (by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hball)

theorem quasiperiodizedTranslatedBump_eq_zero_of_separated {d : ℕ}
    {ρ : PhaseSpace d → ℂ} {rout : ℝ} {c p : PhaseSpace d}
    (hzero : ∀ q, q ∉ Metric.ball (0 : PhaseSpace d) rout → ρ q = 0)
    (hsep :
      ∀ a : StandardPhaseIndex d,
        p - c - standardPhasePoint a ∉ Metric.ball (0 : PhaseSpace d) rout) :
    quasiperiodizedTranslatedBump ρ c p = 0 := by
  rw [quasiperiodizedTranslatedBump, quasiPeriodize_eq_quasiPeriodizeFinite_of_support_subset
    ∅ (translatedPhaseBump ρ c) p]
  · simp [quasiPeriodizeFinite]
  · intro a _ha
    unfold translatedPhaseBump
    rw [hzero]
    intro hball
    exact hsep a (by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hball)

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
