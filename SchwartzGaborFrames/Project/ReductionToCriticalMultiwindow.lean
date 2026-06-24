/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.TimeFrequencyShifts
import SchwartzGaborFrames.Common.Frames
import SchwartzGaborFrames.Project.LambdaQ

/-!
# Project/ReductionToCriticalMultiwindow

Reduction of the one-window `Λ_q` Gabor family to a critical-density
`q`-window family.
-/

namespace SchwartzGaborFrames
namespace Project

open Common

/-! ### Definition block A: shifted windows -/

/-- Translation vector for the `r`-th shifted window: `r` units along the
last coordinate direction. -/
noncomputable def shiftedWindowVector {d : ℕ} (r : ℕ) : RealCoord d :=
  lastCoordinateShift (d := d) (r : ℝ)

noncomputable def shiftedWindowSchwartz {d q : ℕ}
    (g : SchwartzMap (RealCoord d) ℂ) (r : Fin q) : SchwartzMap (RealCoord d) ℂ :=
  translateSchwartz (shiftedWindowVector (r : ℕ)) g

noncomputable def shiftedWindowSignal {d q : ℕ}
    (g : SignalSpace d) (r : Fin q) : SignalSpace d :=
  translateL2 (shiftedWindowVector (r : ℕ)) g

/-! ### Definition block B: indexed Gabor families -/

noncomputable def lambdaQFamily {d q : ℕ} (hq : 0 < q) (g : SignalSpace d) :
    lambdaQIndex d → SignalSpace d :=
  gaborFamily g (fun a => lambdaQPoint hq a)

abbrev criticalIndex (d q : ℕ) : Type :=
  Fin q × (Fin d → ℤ) × (Fin d → ℤ)

noncomputable def criticalFamily {d q : ℕ} (hq : 0 < q) (g : SignalSpace d) :
    criticalIndex d q → SignalSpace d :=
  fun ⟨r, n, m⟩ => timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m)
    (shiftedWindowSignal g r)

/-- Convenience abbrev: `lambdaQFamilySchwartz hq g` is the one-window
`Λ_q` Gabor family built from a Schwartz window. -/
noncomputable abbrev lambdaQFamilySchwartz {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) : lambdaQIndex d → SignalSpace d :=
  lambdaQFamily hq (g.toLp 2 MeasureTheory.volume)

/-- Convenience abbrev: `criticalFamilySchwartz`. -/
noncomputable abbrev criticalFamilySchwartz {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) : criticalIndex d q → SignalSpace d :=
  criticalFamily hq (g.toLp 2 MeasureTheory.volume)

/-! ### Public theorem block C: reindexing equivalence -/

/-- The Euclidean-division equivalence `ℤ ≃ Fin q × ℤ` sending `k` to
`(k % q, k / q)`. -/
noncomputable def intZModFinQuotEquiv (q : ℕ) (hq : 0 < q) : ℤ ≃ Fin q × ℤ where
  toFun k :=
    (⟨(k % (q : ℤ)).toNat, by
      have h1 : 0 ≤ k % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
      have h2 : k % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
      rw [Int.toNat_lt h1]
      exact_mod_cast h2⟩,
    k / (q : ℤ))
  invFun p := (q : ℤ) * p.2 + (p.1.val : ℤ)
  left_inv := by
    intro k
    have h1 : 0 ≤ k % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    change (q : ℤ) * (k / (q : ℤ)) + ((⟨(k % (q : ℤ)).toNat, _⟩ : Fin q).val : ℤ) = k
    simp only [Int.toNat_of_nonneg h1]
    have := Int.mul_ediv_add_emod k (q : ℤ)
    linarith
  right_inv := by
    rintro ⟨r, k⟩
    have hqpos : (0 : ℤ) < (q : ℤ) := by
      exact_mod_cast hq
    have hr_lt : (r.val : ℤ) < (q : ℤ) := by
      exact_mod_cast r.isLt
    have hr_nn : (0 : ℤ) ≤ (r.val : ℤ) := Int.natCast_nonneg _
    have hmod : ((q : ℤ) * k + (r.val : ℤ)) % (q : ℤ) = (r.val : ℤ) := by
      rw [Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt hr_nn hr_lt
    have hdiv : ((q : ℤ) * k + (r.val : ℤ)) / (q : ℤ) = k := by
      rw [Int.mul_add_ediv_left _ _ hqpos.ne', Int.ediv_eq_zero_of_lt hr_nn hr_lt]
      ring
    ext
    · change ((((q : ℤ) * k + (r.val : ℤ)) % (q : ℤ)).toNat : ℕ) = r.val
      rw [hmod]
      exact Int.toNat_natCast _
    · change ((q : ℤ) * k + (r.val : ℤ)) / (q : ℤ) = k
      exact hdiv

/-- Reindexing: split the last time coordinate via Euclidean division by `q`,
leaving other coordinates unchanged.

Requires `hd : 0 < d` so that the last coordinate is a valid `Fin d` index. -/
noncomputable def lambdaQIndexEquivCriticalIndex {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    lambdaQIndex d ≃ criticalIndex d q where
  toFun := fun ⟨n, m⟩ =>
    let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    let rk := intZModFinQuotEquiv q hq (n i_last)
    (rk.1, Function.update n i_last rk.2, m)
  invFun := fun ⟨r, n', m⟩ =>
    let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    let old_last := (intZModFinQuotEquiv q hq).symm (r, n' i_last)
    (Function.update n' i_last old_last, m)
  left_inv := by
    rintro ⟨n, m⟩
    set i_last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ with hi_last
    simp only [Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    have hupd :
        (Function.update n i_last (intZModFinQuotEquiv q hq (n i_last)).2) i_last
          = (intZModFinQuotEquiv q hq (n i_last)).2 := by
      simp
    funext j
    by_cases hj : j = i_last
    · subst hj
      rw [Function.update_self, hupd]
      exact (intZModFinQuotEquiv q hq).symm_apply_apply (n i_last)
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  right_inv := by
    rintro ⟨r, n', m⟩
    set i_last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ with hi_last
    simp only [Prod.mk.injEq]
    set old_last := (intZModFinQuotEquiv q hq).symm (r, n' i_last) with hold_last
    have hupd_last : (Function.update n' i_last old_last) i_last = old_last := by
      simp
    have hrecover : intZModFinQuotEquiv q hq old_last = (r, n' i_last) := by
      rw [hold_last]
      exact (intZModFinQuotEquiv q hq).apply_symm_apply (r, n' i_last)
    refine ⟨?_, ?_, trivial⟩
    · rw [hupd_last, hrecover]
    · funext j
      by_cases hj : j = i_last
      · subst hj
        rw [Function.update_self, hupd_last, hrecover]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-! ### Public theorem block D: family reindexing -/

theorem lambdaQFamily_reindex_eq_criticalFamily {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SignalSpace d) (i : criticalIndex d q) :
    lambdaQFamily hq g ((lambdaQIndexEquivCriticalIndex hq hd).symm i) =
      criticalFamily hq g i := by
  rcases i with ⟨r, n, m⟩
  set i_last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ with hi_last
  set old_last : ℤ := (intZModFinQuotEquiv q hq).symm (r, n i_last) with hold_last
  have hlast_int : old_last = (q : ℤ) * n i_last + (r : ℤ) := by
    rw [hold_last]
    rfl
  have hlast :
      (old_last : ℝ) = (q : ℝ) * (n i_last : ℝ) + (r : ℝ) := by
    rw [hlast_int]
    push_cast
    ring
  have hvec :
      intVec (Function.update n i_last old_last) =
        lambdaOfInt hq n + shiftedWindowVector (d := d) (r : ℕ) := by
    funext j
    by_cases hj : j = i_last
    · subst hj
      have : ((i_last : ℕ) + 1 = d) := by
        rw [hi_last]
        exact Nat.sub_add_cancel (Nat.succ_le_of_lt hd)
      simp
        [intVec, lambdaOfInt, shiftedWindowVector, lastCoordinateShift, Function.update, this,
          hlast]
    · have hnot_last : ¬ ((j : ℕ) + 1 = d) := by
        intro hjlast
        have hjval : (j : ℕ) = d - 1 := by
          have hjlt : (j : ℕ) < d := j.isLt
          omega
        apply hj
        ext
        rw [hi_last]
        exact hjval
      simp
        [intVec, lambdaOfInt, shiftedWindowVector, lastCoordinateShift, Function.update, hj,
          hnot_last]
  change timeFreqShiftL2 (intVec (Function.update n i_last old_last)) (muOfInt hq m) g =
    timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) (shiftedWindowSignal g r)
  rw [hvec]
  simpa [shiftedWindowSignal, shiftedWindowVector] using
    (timeFreqShift_last_coordinate_decomposition
      (x := lambdaOfInt hq n)
      (ω := muOfInt hq m)
      (r := (r : ℝ))
      (f := g))

/-! ### Public theorem block E: frame equivalence -/

theorem lambdaQ_hasFrameBounds_iff_critical_hasFrameBounds {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d) (g : SignalSpace d) (A B : ℝ) :
    HasFrameBounds (lambdaQFamily hq g) A B ↔
      HasFrameBounds (criticalFamily hq g) A B := by
  have heq :
      criticalFamily hq g = lambdaQFamily hq g ∘ (lambdaQIndexEquivCriticalIndex hq hd).symm := by
    funext i
    exact (lambdaQFamily_reindex_eq_criticalFamily hq hd g i).symm
  rw [heq]
  exact (HasFrameBounds.reindex (lambdaQIndexEquivCriticalIndex hq hd)).symm

theorem lambdaQ_isFrame_iff_critical_isFrame {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SignalSpace d) :
    IsFrame (lambdaQFamily hq g) ↔ IsFrame (criticalFamily hq g) := by
  unfold IsFrame
  exact exists_congr fun A => exists_congr fun B =>
    lambdaQ_hasFrameBounds_iff_critical_hasFrameBounds hq hd g A B

/-! ### Private helper block A: quotient-and-remainder formulas -/

private theorem int_emod_ediv_eq {q : ℕ} (_hq : 0 < q) (k : ℤ) :
    k = (q : ℤ) * (k / q) + k % q := by
  have := Int.mul_ediv_add_emod k (q : ℤ)
  linarith

private theorem int_emod_lt {q : ℕ} (hq : 0 < q) (k : ℤ) :
    0 ≤ k % q ∧ k % q < q := by
  refine ⟨Int.emod_nonneg _ (by exact_mod_cast hq.ne'), ?_⟩
  exact Int.emod_lt_of_pos _ (by exact_mod_cast hq)

end Project
end SchwartzGaborFrames
