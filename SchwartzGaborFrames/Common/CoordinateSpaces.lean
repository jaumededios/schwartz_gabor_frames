/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.ImportedMathlib

/-!
# Common/CoordinateSpaces

Fix the Lean-facing ambient spaces and the low-level coordinate manipulations once, in one place.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex

/-! ### Definition block A: ambient spaces -/

/-- Real `d`-dimensional coordinate space as `Fin d → ℝ`. Never use
`EuclideanSpace` — it causes more `PiLp`-coercion pain than it saves. -/
abbrev RealCoord (d : ℕ) : Type := Fin d → ℝ

/-- Complex `d`-dimensional coordinate space. -/
abbrev ComplexCoord (d : ℕ) : Type := Fin d → ℂ

/-- The Euclidean dot product on `RealCoord d`, defined directly as a sum. -/
noncomputable def dotProduct {d : ℕ} (x y : RealCoord d) : ℝ :=
  ∑ i, x i * y i

/-- Phase space: `RealCoord d × RealCoord d`. -/
abbrev PhaseSpace (d : ℕ) : Type := RealCoord d × RealCoord d

/-- Topological phase slice: `RealCoord q × RealCoord q`. -/
abbrev PhaseSlice (q : ℕ) : Type := RealCoord q × RealCoord q

/-! ### Definition block B: integer vectors and integer shifts -/

/-- Cast an integer-valued coordinate vector to a real-valued one. -/
noncomputable def intVec {d : ℕ} (n : Fin d → ℤ) : RealCoord d :=
  fun i => (n i : ℝ)

/-- Translate by an integer vector. -/
noncomputable def shift {d : ℕ} (n : Fin d → ℤ) (x : RealCoord d) :
    RealCoord d :=
  x + intVec n

/-- Translate a phase-slice point by a pair of integer vectors. -/
noncomputable def phaseShift {q : ℕ} (n m : Fin q → ℤ)
    (p : PhaseSlice q) : PhaseSlice q :=
  (p.1 + intVec n, p.2 + intVec m)

theorem intVec_zero {d : ℕ} : intVec (0 : Fin d → ℤ) = 0 := by
  funext i
  simp [intVec]

theorem intVec_add {d : ℕ} (n n' : Fin d → ℤ) :
    intVec (n + n') = intVec n + intVec n' := by
  funext i
  simp [intVec]

theorem intVec_injective {d : ℕ} :
    Function.Injective (intVec (d := d)) := by
  intro n m h
  funext i
  have hi : (n i : ℝ) = (m i : ℝ) := congrFun h i
  exact_mod_cast hi

theorem shift_zero {d : ℕ} (x : RealCoord d) : shift 0 x = x := by
  simp [shift, intVec_zero]

theorem shift_add {d : ℕ} (n n' : Fin d → ℤ) (x : RealCoord d) :
    shift (n + n') x = shift n (shift n' x) := by
  ext i
  simp [shift, intVec_add, add_left_comm, add_comm]

/-- Composition form of `shift_add`: shifting by `n` after shifting by `n'`
equals shifting by `n + n'`. -/
theorem shift_comp {d : ℕ} (n n' : Fin d → ℤ) (x : RealCoord d) :
    shift n (shift n' x) = shift (n + n') x := by
  rw [shift_add]

theorem phaseShift_zero {q : ℕ} (p : PhaseSlice q) :
    phaseShift 0 0 p = p := by
  ext <;> simp [phaseShift, intVec_zero]

theorem phaseShift_add {q : ℕ} (n n' m m' : Fin q → ℤ) (p : PhaseSlice q) :
    phaseShift (n + n') (m + m') p =
      phaseShift n m (phaseShift n' m' p) := by
  ext <;> simp [phaseShift, intVec_add, add_assoc, add_left_comm, add_comm]

/-- Composition form of `phaseShift_add`. -/
theorem phaseShift_comp {q : ℕ} (n n' m m' : Fin q → ℤ) (p : PhaseSlice q) :
    phaseShift n m (phaseShift n' m' p) =
      phaseShift (n + n') (m + m') p := by
  rw [phaseShift_add]

/-! ### Definition block C: distinguished coordinate maps -/

/-- The last standard basis vector. Requires `0 < d` so that
`⟨d - 1, _⟩ : Fin d` is a valid index. -/
noncomputable def lastBasisVector {d : ℕ} (hd : 0 < d) : RealCoord d :=
  fun i => if i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ then 1 else 0

/-- Shift by a scalar amount in the last coordinate. This avoids a separate
`0 < d` hypothesis; for `d = 0` it is the zero vector. -/
noncomputable def lastCoordinateShift {d : ℕ} (r : ℝ) : RealCoord d :=
  fun i => if (i : ℕ) + 1 = d then r else 0

/-- `embedFirst hqd` embeds `RealCoord q` into `RealCoord d` as the first
`q` coordinates, zero-padding the rest. Requires `q ≤ d`. -/
noncomputable def embedFirst {d q : ℕ} (_hqd : q ≤ d) :
    RealCoord q →ₗ[ℝ] RealCoord d where
  toFun x := fun i => if h : (i : ℕ) < q then x ⟨i, h⟩ else 0
  map_add' x y := by funext i; by_cases h : (i : ℕ) < q <;> simp [h]
  map_smul' c x := by funext i; by_cases h : (i : ℕ) < q <;> simp [h]

/-- `phaseSliceEmbed hqd` embeds `PhaseSlice q` into `PhaseSpace d`. -/
noncomputable def phaseSliceEmbed {d q : ℕ} (hqd : q ≤ d) :
    PhaseSlice q →ₗ[ℝ] PhaseSpace d :=
  (embedFirst hqd).prodMap (embedFirst hqd)

theorem embedFirst_injective {d q : ℕ} (hqd : q ≤ d) :
    Function.Injective (embedFirst (d := d) hqd) := by
  intro x y hxy
  funext i
  let j : Fin d := ⟨i.1, lt_of_lt_of_le i.2 hqd⟩
  have h : embedFirst hqd x j = embedFirst hqd y j := congrFun hxy j
  have hx : embedFirst hqd x j = x i := by
    simp [embedFirst, j]
  have hy : embedFirst hqd y j = y i := by
    simp [embedFirst, j]
  exact hx.symm.trans (h.trans hy)

theorem phaseSliceEmbed_injective {d q : ℕ} (hqd : q ≤ d) :
    Function.Injective (phaseSliceEmbed (d := d) hqd) := by
  intro p p' h
  have h1 : (phaseSliceEmbed hqd p).1 = (phaseSliceEmbed hqd p').1 := congrArg Prod.fst h
  have h2 : (phaseSliceEmbed hqd p).2 = (phaseSliceEmbed hqd p').2 := congrArg Prod.snd h
  exact Prod.ext (embedFirst_injective hqd h1) (embedFirst_injective hqd h2)

/-- Formula for `embedFirst` on indices `i < q`: the value agrees with
the input coordinate at the corresponding `Fin q` index. -/
theorem embedFirst_apply_lt {d q : ℕ} (hqd : q ≤ d) (x : RealCoord q)
    (i : Fin d) (hi : i.val < q) :
    embedFirst hqd x i = x ⟨i.val, hi⟩ := by
  simp [embedFirst, hi]

/-- Formula for `embedFirst` on indices `i ≥ q`: the value is zero. -/
theorem embedFirst_apply_ge {d q : ℕ} (hqd : q ≤ d) (x : RealCoord q)
    (i : Fin d) (hi : q ≤ i.val) :
    embedFirst hqd x i = 0 := by
  simp [embedFirst, not_lt.mpr hi]

/--
`phaseSliceEmbed` intertwines `phaseShift` on the slice with shifts in the
ambient `PhaseSpace d` along the zero-padded integer vector
`embedFirst hqd ∘ intVec`. That is, the embedding of the phase-shifted
point equals the ambient shift of the embedded point.
-/
theorem phaseSliceEmbed_phaseShift {d q : ℕ} (hqd : q ≤ d)
    (n m : Fin q → ℤ) (p : PhaseSlice q) :
    phaseSliceEmbed hqd (phaseShift n m p) =
      ((phaseSliceEmbed hqd p).1 + embedFirst hqd (intVec n),
       (phaseSliceEmbed hqd p).2 + embedFirst hqd (intVec m)) := by
  ext i <;> simp [phaseSliceEmbed, phaseShift, map_add]

/-! ### Definition block D: last-coordinate rescaling -/

/-- Divide only the last coordinate by `q`. The condition `i.val + 1 = d`
identifies the last index without requiring `0 < d` (for `d = 0`, the map is
trivially the identity since there are no indices). Requires `0 < q`.

Matches the frozen Zak rescaling convention: the last time coordinate is divided by `q`. -/
noncomputable def timeRescale {d q : ℕ} (_hq : 0 < q) :
    RealCoord d →ₗ[ℝ] RealCoord d where
  toFun x := fun i => (if (i : ℕ) + 1 = d then ((q : ℝ))⁻¹ else 1) * x i
  map_add' x y := by
    funext i; show _ = _
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext i; show _ = _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Multiply only the last coordinate by `q`. Matches the frozen Zak rescaling convention: the
last frequency coordinate is multiplied by `q`. -/
noncomputable def freqRescale {d q : ℕ} (_hq : 0 < q) :
    RealCoord d →ₗ[ℝ] RealCoord d where
  toFun x := fun i => (if (i : ℕ) + 1 = d then (q : ℝ) else 1) * x i
  map_add' x y := by
    funext i; show _ = _
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext i; show _ = _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Componentwise rescaling on `PhaseSpace d`. -/
noncomputable def phaseRescale {d q : ℕ} (hq : 0 < q) :
    PhaseSpace d →ₗ[ℝ] PhaseSpace d :=
  (timeRescale (d := d) hq).prodMap (freqRescale (d := d) hq)

theorem timeRescale_contDiff {d q : ℕ} (hq : 0 < q) :
    ContDiff ℝ ⊤ (timeRescale (d := d) hq) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : (i : ℕ) + 1 = d
  · simpa [timeRescale, hi] using
      ((((q : ℝ))⁻¹ : ℝ) • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)).contDiff
  · simpa [timeRescale, hi] using
      ((ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)).contDiff

theorem freqRescale_contDiff {d q : ℕ} (hq : 0 < q) :
    ContDiff ℝ ⊤ (freqRescale (d := d) hq) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : (i : ℕ) + 1 = d
  · simpa [freqRescale, hi] using
      (((q : ℝ) : ℝ) • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)).contDiff
  · simpa [freqRescale, hi] using
      ((ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)).contDiff

theorem phaseRescale_contDiff {d q : ℕ} (hq : 0 < q) :
    ContDiff ℝ ⊤ (phaseRescale (d := d) hq) := by
  simpa [phaseRescale] using
    ((timeRescale_contDiff (d := d) hq).comp contDiff_fst).prodMk
      ((freqRescale_contDiff (d := d) hq).comp contDiff_snd)

/-- `timeRescale` and `freqRescale` are mutual inverses: composing
`timeRescale` after `freqRescale` is the identity. -/
theorem timeRescale_freqRescale_eq_id {d q : ℕ} (hq : 0 < q) :
    (timeRescale (d := d) hq).comp (freqRescale (d := d) hq) =
      LinearMap.id := by
  ext x i
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  by_cases hi : (i : ℕ) + 1 = d
  · simp [LinearMap.comp_apply, timeRescale, freqRescale, hi, hq0]
  · simp [LinearMap.comp_apply, timeRescale, freqRescale, hi]

/-- `freqRescale` and `timeRescale` are mutual inverses: composing
`freqRescale` after `timeRescale` is the identity. -/
theorem freqRescale_timeRescale_eq_id {d q : ℕ} (hq : 0 < q) :
    (freqRescale (d := d) hq).comp (timeRescale (d := d) hq) =
      LinearMap.id := by
  ext x i
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  by_cases hi : (i : ℕ) + 1 = d
  · simp [LinearMap.comp_apply, timeRescale, freqRescale, hi, hq0]
  · simp [LinearMap.comp_apply, timeRescale, freqRescale, hi]

/-- Last-coordinate formula for `timeRescale`: multiplication by `(q : ℝ)`. -/
theorem timeRescale_apply_last {d : ℕ} {q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (x : RealCoord d) :
    timeRescale (d := d) hq x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      ((q : ℝ))⁻¹ * x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  have hlast : ((⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) : ℕ) + 1 = d := by
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hd)
  simp [timeRescale, hlast]

/-- Last-coordinate formula for `freqRescale`: multiplication by `(q : ℝ)`. -/
theorem freqRescale_apply_last {d : ℕ} {q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (ω : RealCoord d) :
    freqRescale (d := d) hq ω ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      (q : ℝ) * ω ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := by
  have hlast : ((⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) : ℕ) + 1 = d := by
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hd)
  simp [freqRescale, hlast]

/-- Off-last-coordinate formula for `timeRescale`: unchanged. -/
theorem timeRescale_apply_of_ne_last {d q : ℕ} (hq : 0 < q) (x : RealCoord d)
    (i : Fin d) (hi : i.val + 1 < d) :
    timeRescale (d := d) hq x i = x i := by
  have hne : ¬ (i : ℕ) + 1 = d := by omega
  simp [timeRescale, hne]

/-- Off-last-coordinate formula for `freqRescale`: unchanged. -/
theorem freqRescale_apply_of_ne_last {d q : ℕ} (hq : 0 < q) (ω : RealCoord d)
    (i : Fin d) (hi : i.val + 1 < d) :
    freqRescale (d := d) hq ω i = ω i := by
  have hne : ¬ (i : ℕ) + 1 = d := by omega
  simp [freqRescale, hne]

end Common
end SchwartzGaborFrames
