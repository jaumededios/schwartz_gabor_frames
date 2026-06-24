/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.PhaseSpaceLattices

/-!
# Common/RectangularTorus

Transport from the rescaled Zak rectangle to `UnitAddTorus (Fin (2*d))`.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex MeasureTheory

noncomputable section

local instance : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

local instance :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  instIsProbabilityMeasureUnitAddCircleVolume

local instance :
    MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  instIsAddHaarMeasureUnitAddCircleVolume

/-! ### Definition block A: torus index types -/

abbrev PhaseTorusIndex (d : ℕ) : Type := Fin (2 * d)
abbrev PhaseTorus (d : ℕ) : Type := UnitAddTorus (PhaseTorusIndex d)
abbrev PhaseIntIndex (d : ℕ) : Type := (Fin d → ℤ) × (Fin d → ℤ)

def phaseFinEquiv {d : ℕ} : Fin d ⊕ Fin d ≃ PhaseTorusIndex d where
  toFun
    | Sum.inl i => ⟨i, by have := i.isLt; omega⟩
    | Sum.inr i => ⟨i + d, by have := i.isLt; omega⟩
  invFun i :=
    if h : (i : ℕ) < d then
      Sum.inl ⟨i, h⟩
    else
      Sum.inr ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
  left_inv := by
    intro i
    cases i with
    | inl i =>
        simp
    | inr i =>
        simp
  right_inv := by
    intro i
    by_cases h : (i : ℕ) < d
    · have hi : (⟨(i : ℕ), by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
        ext
        rfl
      simp [h, hi]
    · have hi : (⟨(i : ℕ) - d + d, by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
        ext
        change (i : ℕ) - d + d = i
        omega
      simpa [h] using hi

/-- The torus measure compatible with Mathlib's `UnitAddTorus` Fourier API. -/
def phaseTorusMeasure (d : ℕ) : MeasureTheory.Measure (PhaseTorus d) := by
  letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  exact (MeasureTheory.volume : MeasureTheory.Measure (PhaseTorus d))

instance phaseTorusMeasure.isFiniteMeasure (d : ℕ) :
    MeasureTheory.IsFiniteMeasure (phaseTorusMeasure d) := by
  letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  letI : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
    instIsProbabilityMeasureUnitAddCircleVolume
  dsimp [phaseTorusMeasure]
  change MeasureTheory.IsFiniteMeasure (MeasureTheory.volume : MeasureTheory.Measure (PhaseTorus d))
  infer_instance

instance phaseTorusMeasure.isOpenPosMeasure (d : ℕ) :
    (phaseTorusMeasure d).IsOpenPosMeasure := by
  letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  letI : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
    instIsProbabilityMeasureUnitAddCircleVolume
  letI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
    instIsAddHaarMeasureUnitAddCircleVolume
  dsimp [phaseTorusMeasure]
  change (MeasureTheory.volume : MeasureTheory.Measure (PhaseTorus d)).IsOpenPosMeasure
  infer_instance

/-- Index packing convention for the Gabor-shift character associated to
`(n, m) : (Fin d → ℤ) × (Fin d → ℤ)`.

The first `d` torus coordinates come from the time variable `x`, so they must
carry the modulation index `m`; the last `d` coordinates come from the
frequency variable `ω`, so they must carry the translation index with the
negative sign forced by the raw Zak intertwining law. Concretely,
`rectCharacter (n, m) (phaseToTorus hq (x, ω))` evaluates to
`exp (2π i (⟪muOfInt hq m, x⟫ - ⟪lambdaOfInt hq n, ω⟫))`.

This packing convention is the unique bridge between the manuscript's
Gabor-shift pair `(n, m)` and Mathlib's torus Fourier index. Any downstream
file that reimplements the packing would fragment the torus Fourier interface. -/
def phaseIntIndexEquiv {d : ℕ} :
    PhaseIntIndex d ≃ (PhaseTorusIndex d → ℤ) where
  toFun nm := fun i =>
    if h : (i : ℕ) < d then nm.2 ⟨i, h⟩
    else -nm.1 ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
  invFun f :=
    (fun i => -f ⟨i + d, by have := i.isLt; omega⟩,
     fun i => f ⟨i, by have := i.isLt; omega⟩)
  left_inv := by
    rintro ⟨n, m⟩
    ext i
    · have hi : ¬ ((i : ℕ) + d) < d := by omega
      simp [hi]
    · simp
  right_inv := by
    intro f
    funext i
    by_cases h : (i : ℕ) < d
    · simp [h]
    · let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
      have hj : (⟨(j : ℕ) + d, by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
        ext
        simp [j]
        omega
      simp [h, j, hj]

/-! ### Definition block B: torus quotient map -/

/-- Measurable packing equivalence between `PhaseSpace d = (Fin d → ℝ) × (Fin d → ℝ)` and
`Fin (2*d) → ℝ`, using the convention "time coordinates first, frequency coordinates second". -/
def phasePackEquiv {d : ℕ} : RealCoord (2 * d) ≃ᵐ PhaseSpace d :=
  show (PhaseTorusIndex d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) from
    ((MeasurableEquiv.piCongrLeft (fun _ : PhaseTorusIndex d => ℝ)
      (phaseFinEquiv : Fin d ⊕ Fin d ≃ PhaseTorusIndex d)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ))

/-- Packed-coordinate view of a phase point. -/
def phasePack {d : ℕ} : PhaseSpace d → RealCoord (2 * d) :=
  phasePackEquiv.symm

theorem phasePackEquiv_measurePreserving {d : ℕ} :
    MeasureTheory.MeasurePreserving (phasePackEquiv (d := d))
      MeasureTheory.volume MeasureTheory.volume := by
  simpa [phasePackEquiv] using
    (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)).comp
      ((MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : PhaseTorusIndex d => ℝ) (phaseFinEquiv : Fin d ⊕ Fin d ≃ _)).symm)

theorem phasePack_measurePreserving {d : ℕ} :
    MeasureTheory.MeasurePreserving (phasePack (d := d))
      MeasureTheory.volume MeasureTheory.volume := by
  simpa [phasePack] using (phasePackEquiv_measurePreserving (d := d)).symm

private theorem phaseFinEquiv_apply_inl {d : ℕ} (i : Fin d) :
    phaseFinEquiv (d := d) (Sum.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  rfl

private theorem phaseFinEquiv_apply_inr {d : ℕ} (i : Fin d) :
    phaseFinEquiv (d := d) (Sum.inr i) = ⟨i + d, by have := i.isLt; omega⟩ := by
  ext
  rfl

private theorem phasePackEquiv_fst {d : ℕ} (x : RealCoord (2 * d)) (i : Fin d) :
    (phasePackEquiv (d := d) x).1 i = x ⟨i, by have := i.isLt; omega⟩ := by
  change ((Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ))
      ((Equiv.piCongrLeft (fun _ : PhaseTorusIndex d => ℝ)
        (phaseFinEquiv : Fin d ⊕ Fin d ≃ PhaseTorusIndex d)).symm x)).1 i = _
  simp [phaseFinEquiv_apply_inl]

private theorem phasePackEquiv_snd {d : ℕ} (x : RealCoord (2 * d)) (i : Fin d) :
    (phasePackEquiv (d := d) x).2 i = x ⟨i + d, by have := i.isLt; omega⟩ := by
  change ((Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ))
      ((Equiv.piCongrLeft (fun _ : PhaseTorusIndex d => ℝ)
        (phaseFinEquiv : Fin d ⊕ Fin d ≃ PhaseTorusIndex d)).symm x)).2 i = _
  simp [phaseFinEquiv_apply_inr]

private def packedUpper {d q : ℕ} (_hq : 0 < q) : PhaseTorusIndex d → ℝ :=
  fun i =>
    if (i : ℕ) < d then
      if (i : ℕ) + 1 = d then (q : ℝ) else 1
    else if (i : ℕ) + 1 = 2 * d then ((q : ℝ))⁻¹ else 1

private def packedScale {d q : ℕ} (_hq : 0 < q) : PhaseTorusIndex d → ℝ :=
  fun i =>
    if (i : ℕ) < d then
      if (i : ℕ) + 1 = d then ((q : ℝ))⁻¹ else 1
    else if (i : ℕ) + 1 = 2 * d then (q : ℝ) else 1

private def packedRectangleIco {d q : ℕ} (hq : 0 < q) : Set (RealCoord (2 * d)) :=
  Set.pi Set.univ (fun i => Set.Ico (0 : ℝ) (packedUpper (d := d) hq i))

private def packedUnitCubeIco (d : ℕ) : Set (RealCoord (2 * d)) :=
  Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) (1 : ℝ))

private def packedUnitCubeIoc (d : ℕ) : Set (RealCoord (2 * d)) :=
  Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) (1 : ℝ))

private theorem preimage_phasePackEquiv_fundamentalRectangle {d q : ℕ} (hq : 0 < q) :
    (phasePackEquiv (d := d)) ⁻¹' (Q hq ×ˢ Qdual hq) = packedRectangleIco (d := d) hq := by
  ext x
  constructor
  · intro hx i hi
    by_cases h : (i : ℕ) < d
    · let j : Fin d := ⟨i, h⟩
      by_cases hj : (j : ℕ) + 1 = d
      · have hxj : (phasePackEquiv (d := d) x).1 j ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
          simpa [Q, j, hj] using hx.1 j
        simpa [packedRectangleIco, packedUpper, h, j, hj, phasePackEquiv_fst] using hxj
      · have hxj : (phasePackEquiv (d := d) x).1 j ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
          simpa [Q, j, hj] using hx.1 j
        simpa [packedRectangleIco, packedUpper, h, j, hj, phasePackEquiv_fst] using hxj
    · let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
      have hi2 : (i : ℕ) + 1 = 2 * d ↔ (j : ℕ) + 1 = d := by
        change (i : ℕ) + 1 = 2 * d ↔ (i : ℕ) - d + 1 = d
        omega
      have hk : (⟨(j : ℕ) + d, by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
        ext
        simp [j]
        omega
      by_cases hj : (j : ℕ) + 1 = d
      · have hxj : (phasePackEquiv (d := d) x).2 j ∈ Set.Ico (0 : ℝ) (((q : ℝ))⁻¹) := by
          simpa [Qdual, j, hj] using hx.2 j
        simpa [packedRectangleIco, packedUpper, h, j, hj, hi2, phasePackEquiv_snd, hk] using hxj
      · have hxj : (phasePackEquiv (d := d) x).2 j ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
          simpa [Qdual, j, hj] using hx.2 j
        simpa [packedRectangleIco, packedUpper, h, j, hj, hi2, phasePackEquiv_snd, hk] using hxj
  · intro hx
    constructor
    · intro j
      have hxj : x (phaseFinEquiv (d := d) (Sum.inl j)) ∈
          Set.Ico (0 : ℝ) (packedUpper (d := d) hq (phaseFinEquiv (d := d) (Sum.inl j))) :=
        hx (phaseFinEquiv (d := d) (Sum.inl j)) (by simp)
      by_cases hj : (j : ℕ) + 1 = d
      · simpa [packedRectangleIco, packedUpper, phaseFinEquiv_apply_inl, phasePackEquiv_fst, hj,
          Q] using hxj
      · simpa [packedRectangleIco, packedUpper, phaseFinEquiv_apply_inl, phasePackEquiv_fst, hj,
          Q] using hxj
    · intro j
      have hxj : x (phaseFinEquiv (d := d) (Sum.inr j)) ∈
          Set.Ico (0 : ℝ) (packedUpper (d := d) hq (phaseFinEquiv (d := d) (Sum.inr j))) :=
        hx (phaseFinEquiv (d := d) (Sum.inr j)) (by simp)
      by_cases hj : (j : ℕ) + 1 = d
      · have hk1 : ¬ ((⟨(j : ℕ) + d, by have := j.isLt; omega⟩ : PhaseTorusIndex d) : ℕ) < d := by
          change ¬ ((j : ℕ) + d < d)
          omega
        have hk2 :
            ((⟨(j : ℕ) + d, by have := j.isLt; omega⟩ : PhaseTorusIndex d) : ℕ) + 1 = 2 * d := by
          change (j : ℕ) + d + 1 = 2 * d
          omega
        simpa [phaseFinEquiv_apply_inr, phasePackEquiv_snd, packedUpper, hk1, hk2, hj, Qdual]
          using hxj
      · have hk1 : ¬ ((⟨(j : ℕ) + d, by have := j.isLt; omega⟩ : PhaseTorusIndex d) : ℕ) < d := by
          change ¬ ((j : ℕ) + d < d)
          omega
        have hk2 :
            ¬ (((⟨(j : ℕ) + d, by have := j.isLt; omega⟩ : PhaseTorusIndex d) : ℕ) + 1 =
              2 * d) := by
          change ¬ ((j : ℕ) + d + 1 = 2 * d)
          omega
        simpa [phaseFinEquiv_apply_inr, phasePackEquiv_snd, packedUpper, hk1, hk2, hj, Qdual]
          using hxj

private def packedRescale {d q : ℕ} (hq : 0 < q) :
    RealCoord (2 * d) →ₗ[ℝ] RealCoord (2 * d) :=
  Matrix.toLin' (Matrix.diagonal (packedScale (d := d) hq))

private theorem packedRescale_apply {d q : ℕ} (hq : 0 < q) (x : RealCoord (2 * d))
    (i : PhaseTorusIndex d) :
    packedRescale (d := d) hq x i = packedScale (d := d) hq i * x i := by
  simp [packedRescale, Matrix.diagonal_toLin']

private theorem inv_mul_mem_Ico_zero_one_iff {q : ℕ} (hq : 0 < q) {x : ℝ} :
    ((q : ℝ))⁻¹ * x ∈ Set.Ico (0 : ℝ) (1 : ℝ) ↔ x ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    constructor
    · have hmul : 0 ≤ (q : ℝ) * (((q : ℝ))⁻¹ * x) := by
        exact mul_nonneg (show (0 : ℝ) ≤ q by exact_mod_cast hq.le) hx0
      simpa [mul_assoc, hq0'] using hmul
    · have hx1' := mul_lt_mul_of_pos_left hx1 hq0
      have : (q : ℝ) * (((q : ℝ))⁻¹ * x) < (q : ℝ) := by simpa using hx1'
      simpa [mul_assoc, hq0'] using this
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    constructor
    · exact mul_nonneg (inv_nonneg.mpr (show (0 : ℝ) ≤ q by exact_mod_cast hq.le)) hx0
    · have hx1' := mul_lt_mul_of_pos_left hx1 (inv_pos.mpr hq0)
      simpa [mul_assoc, hq0'] using hx1'

private theorem mul_mem_Ico_zero_one_iff {q : ℕ} (hq : 0 < q) {x : ℝ} :
    (q : ℝ) * x ∈ Set.Ico (0 : ℝ) (1 : ℝ) ↔ x ∈ Set.Ico (0 : ℝ) (((q : ℝ))⁻¹) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    constructor
    · have hmul : 0 ≤ ((q : ℝ))⁻¹ * ((q : ℝ) * x) := by
        exact mul_nonneg (inv_nonneg.mpr (show (0 : ℝ) ≤ q by exact_mod_cast hq.le)) hx0
      simpa [mul_assoc, hq0'] using hmul
    · have hx1' := mul_lt_mul_of_pos_left hx1 (inv_pos.mpr hq0)
      simpa [mul_assoc, hq0'] using hx1'
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    constructor
    · exact mul_nonneg (show (0 : ℝ) ≤ q by exact_mod_cast hq.le) hx0
    · have hx1' := mul_lt_mul_of_pos_left hx1 hq0
      simpa [mul_assoc, hq0'] using hx1'

private theorem packedScale_prod_eq_one {d q : ℕ} (hq : 0 < q) :
    ∏ i : PhaseTorusIndex d, packedScale (d := d) hq i = 1 := by
  by_cases hd : d = 0
  · subst hd
    simp [packedScale]
  · have hd' : 0 < d := Nat.pos_of_ne_zero hd
    rw [← (phaseFinEquiv (d := d)).prod_comp, Fintype.prod_sum_type]
    have htime :
        ∏ i : Fin d, packedScale (d := d) hq (phaseFinEquiv (d := d) (Sum.inl i)) =
          ((q : ℝ))⁻¹ := by
      simpa [packedScale, phaseFinEquiv_apply_inl] using
        (prod_w_eq_scale (d := d) hd' (((q : ℝ))⁻¹))
    have hfreq :
        ∏ i : Fin d, packedScale (d := d) hq (phaseFinEquiv (d := d) (Sum.inr i)) = (q : ℝ) := by
      have hfreq' : ∏ i : Fin d, (if (i : ℕ) + 1 = d then (q : ℝ) else 1) = (q : ℝ) := by
        simpa using (prod_w_eq_scale (d := d) hd' (q : ℝ))
      have hfun :
          (fun i : Fin d => packedScale (d := d) hq (phaseFinEquiv (d := d) (Sum.inr i))) =
            fun i : Fin d => if (i : ℕ) + 1 = d then (q : ℝ) else 1 := by
        funext i
        by_cases hi : (i : ℕ) + 1 = d
        · simp [packedScale, phaseFinEquiv_apply_inr, hi]
          omega
        · simp [packedScale, phaseFinEquiv_apply_inr, hi]
          omega
      rw [hfun, hfreq']
    rw [htime, hfreq]
    field_simp [Nat.cast_ne_zero.mpr hq.ne']

private theorem packedRescale_measurePreserving {d q : ℕ} (hq : 0 < q) :
    MeasureTheory.MeasurePreserving
      (packedRescale (d := d) hq) MeasureTheory.volume MeasureTheory.volume := by
  have hdet_ne : Matrix.det (Matrix.diagonal (packedScale (d := d) hq)) ≠ 0 := by
    rw [Matrix.det_diagonal, packedScale_prod_eq_one (d := d) hq]
    norm_num
  have hmap := Real.smul_map_diagonal_volume_pi
    (ι := PhaseTorusIndex d) (D := packedScale (d := d) hq) hdet_ne
  have habs :
      ENNReal.ofReal (abs (Matrix.det (Matrix.diagonal (packedScale (d := d) hq)))) = 1 := by
    rw [Matrix.det_diagonal, packedScale_prod_eq_one (d := d) hq, abs_one, ENNReal.ofReal_one]
  refine ⟨(packedRescale (d := d) hq).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [habs, one_smul] at hmap
  simpa [packedRescale] using hmap

private theorem packedRescale_injective {d q : ℕ} (hq : 0 < q) :
    Function.Injective (packedRescale (d := d) hq) := by
  intro x y hxy
  ext i
  have hs0 : packedScale (d := d) hq i ≠ 0 := by
    by_cases h : (i : ℕ) < d
    · by_cases hi : (i : ℕ) + 1 = d
      · simp [packedScale, h, hi, Nat.cast_ne_zero.mpr hq.ne']
      · simp [packedScale, h, hi]
    · by_cases hi : (i : ℕ) + 1 = 2 * d
      · simp [packedScale, h, hi, Nat.cast_ne_zero.mpr hq.ne']
      · simp [packedScale, h, hi]
  have hxyi := congrArg (fun z => z i) hxy
  simpa [packedRescale_apply, hs0] using hxyi

private theorem packedRescale_measurableEmbedding {d q : ℕ} (hq : 0 < q) :
    MeasurableEmbedding (packedRescale (d := d) hq) := by
  have hker : (packedRescale (d := d) hq).ker = ⊥ :=
    LinearMap.ker_eq_bot.2 (packedRescale_injective (d := d) hq)
  exact
    (LinearMap.isClosedEmbedding_of_injective (𝕜 := ℝ) (E := RealCoord (2 * d))
      (F := RealCoord (2 * d)) (f := packedRescale (d := d) hq) hker).measurableEmbedding

private theorem preimage_packedRescale_unitCubeIco {d q : ℕ} (hq : 0 < q) :
    (packedRescale (d := d) hq) ⁻¹' packedUnitCubeIco d = packedRectangleIco (d := d) hq := by
  ext x
  constructor
  · intro hx i hi
    by_cases h : (i : ℕ) < d
    · by_cases hi' : (i : ℕ) + 1 = d
      · have hxi : packedRescale (d := d) hq x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := hx i hi
        have hxi' : ((q : ℝ))⁻¹ * x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
          simpa [packedRescale_apply, packedScale, h, hi'] using hxi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using (inv_mul_mem_Ico_zero_one_iff hq).mp hxi'
      · have hxi : packedRescale (d := d) hq x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := hx i hi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using hxi
    · by_cases hi' : (i : ℕ) + 1 = 2 * d
      · have hxi : packedRescale (d := d) hq x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := hx i hi
        have hxi' : (q : ℝ) * x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
          simpa [packedRescale_apply, packedScale, h, hi'] using hxi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using (mul_mem_Ico_zero_one_iff hq).mp hxi'
      · have hxi : packedRescale (d := d) hq x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := hx i hi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using hxi
  · intro hx i hi
    by_cases h : (i : ℕ) < d
    · by_cases hi' : (i : ℕ) + 1 = d
      · have hxi : x i ∈ Set.Ico (0 : ℝ) (packedUpper (d := d) hq i) := hx i hi
        have hxi' : x i ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
          simpa [packedUpper, h, hi'] using hxi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using (inv_mul_mem_Ico_zero_one_iff hq).mpr hxi'
      · have hxi : x i ∈ Set.Ico (0 : ℝ) (packedUpper (d := d) hq i) := hx i hi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using hxi
    · by_cases hi' : (i : ℕ) + 1 = 2 * d
      · have hxi : x i ∈ Set.Ico (0 : ℝ) (packedUpper (d := d) hq i) := hx i hi
        have hxi' : x i ∈ Set.Ico (0 : ℝ) (((q : ℝ))⁻¹) := by
          simpa [packedUpper, h, hi'] using hxi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using (mul_mem_Ico_zero_one_iff hq).mpr hxi'
      · have hxi : x i ∈ Set.Ico (0 : ℝ) (packedUpper (d := d) hq i) := hx i hi
        simpa [packedUnitCubeIco, packedRectangleIco, packedRescale_apply, packedScale, packedUpper,
          h, hi'] using hxi

private theorem packedUnitCubeIco_ae_eq_Ioc (d : ℕ) :
    packedUnitCubeIco d =ᵐ[MeasureTheory.volume] packedUnitCubeIoc d := by
  simpa [packedUnitCubeIco, packedUnitCubeIoc] using
    ((MeasureTheory.Measure.univ_pi_Ico_ae_eq_Icc
        (μ := fun _ : PhaseTorusIndex d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ))).trans
      (MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc
        (μ := fun _ : PhaseTorusIndex d => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ))).symm)

/-- `phaseToTorus hq p` applies the last-coordinate rescaling (time by `q⁻¹`, frequency by `q`),
then descends to the torus componentwise.

Under this rescaling, lattice shifts by `lambdaOfInt hq n ∈ L(d,q)` become
integer shifts on the torus (time last coord `q·n_last → q·n_last/q = n_last
∈ ℤ`), and shifts by `muOfInt hq m ∈ Lperp(d,q)` also become integer shifts
(freq last coord `m_last/q → q·m_last/q = m_last ∈ ℤ`). -/
def phaseToTorus {d q : ℕ} (_hq : 0 < q) :
    PhaseSpace d → PhaseTorus d :=
  fun p i =>
    if h : (i : ℕ) < d then
      -- time half: rescale last coord by `q⁻¹`, leave others
      ((if (i : ℕ) + 1 = d then ((q : ℝ))⁻¹ * p.1 ⟨i, h⟩ else p.1 ⟨i, h⟩) : UnitAddCircle)
    else
      -- frequency half: rescale last coord by `q`, leave others
      let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
      ((if (j : ℕ) + 1 = d then (q : ℝ) * p.2 j else p.2 j) : UnitAddCircle)

/-- Canonical representative in the Zak fundamental rectangle. This chooses the
`[0,1)` representative of each torus coordinate and then undoes the Zak
rescaling on the last time / frequency coordinates. It is intended for
representative-based `L²` constructions, not for smooth arguments. -/
def phaseRep {d q : ℕ} (_hq : 0 < q) : PhaseTorus d → PhaseSpace d :=
  fun z =>
    let rep : PhaseTorusIndex d → ℝ := fun i => ((AddCircle.equivIco (1 : ℝ) 0 (z i)).1 : ℝ)
    (fun i =>
      if hlast : (i : ℕ) + 1 = d then (q : ℝ) * rep ⟨i, by have := i.isLt; omega⟩
      else rep ⟨i, by have := i.isLt; omega⟩,
     fun j =>
      let k : PhaseTorusIndex d := ⟨j + d, by have := j.isLt; omega⟩
      if hlast : (j : ℕ) + 1 = d then ((q : ℝ))⁻¹ * rep k else rep k)

-- NOTE: The blueprint specifies `phaseToTorus_contDiff : ContDiff ℝ ⊤ (phaseToTorus hq)`.
-- However, `UnitAddTorus (Fin (2*d))` does not carry a `NormedSpace ℝ` instance in
-- Mathlib (it is only a topological group / measure space), so `ContDiff ℝ ⊤` cannot
-- be stated directly against this codomain. We therefore downgrade the public API
-- to `Continuous`; the smoothness of the linear `phaseRescale hq` is recovered through
-- its codomain `PhaseSpace d` before descent to the torus. If a later refactor exposes
-- a smooth-manifold structure on `UnitAddTorus`, this statement should be upgraded.
theorem phaseToTorus_continuous {d q : ℕ} (hq : 0 < q) :
    Continuous (phaseToTorus (d := d) hq) := by
  refine continuous_pi ?_
  intro i
  simp only [phaseToTorus]
  split_ifs <;> fun_prop

private theorem phaseToTorus_phasePackEquiv_eq_packedRescale {d q : ℕ} (hq : 0 < q)
    (x : RealCoord (2 * d)) :
    phaseToTorus hq (phasePackEquiv (d := d) x) =
      fun i => ((packedRescale (d := d) hq x i : ℝ) : UnitAddCircle) := by
  funext i
  by_cases h : (i : ℕ) < d
  · let j : Fin d := ⟨i, h⟩
    by_cases hi' : (i : ℕ) + 1 = d
    · simp [phaseToTorus, packedRescale_apply, packedScale, h, hi', phasePackEquiv_fst]
    · simp [phaseToTorus, packedRescale_apply, packedScale, h, hi', phasePackEquiv_fst]
  · let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
    have hk : (⟨(j : ℕ) + d, by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
      ext
      simp [j]
      omega
    by_cases hi' : (i : ℕ) + 1 = 2 * d
    · have hj : (j : ℕ) + 1 = d := by
        change (i : ℕ) - d + 1 = d
        omega
      simp [phaseToTorus, packedRescale_apply, packedScale, h, hi', j, hj, hk, phasePackEquiv_snd]
    · have hj : ¬ (j : ℕ) + 1 = d := by
        change ¬ ((i : ℕ) - d + 1 = d)
        omega
      simp [phaseToTorus, packedRescale_apply, packedScale, h, hi', j, hj, hk, phasePackEquiv_snd]

theorem phaseToTorus_phaseRep {d q : ℕ} (hq : 0 < q) (z : PhaseTorus d) :
    phaseToTorus hq (phaseRep hq z) = z := by
  funext i
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrep : ((((AddCircle.equivIco (1 : ℝ) 0) (z i)).1 : ℝ) : UnitAddCircle) = z i := by
    change (AddCircle.equivIco (1 : ℝ) 0).symm ((AddCircle.equivIco (1 : ℝ) 0) (z i)) = z i
    exact (AddCircle.equivIco (1 : ℝ) 0).left_inv (z i)
  by_cases h1 : (i : ℕ) < d
  · by_cases hlast : (i : ℕ) + 1 = d
    · have hmul :
          ((q : ℝ))⁻¹ * ((q : ℝ) * (((AddCircle.equivIco (1 : ℝ) 0 (z i)).1 : ℝ))) =
            (((AddCircle.equivIco (1 : ℝ) 0 (z i)).1 : ℝ)) := by
        field_simp [hq0]
      simpa [phaseToTorus, phaseRep, h1, hlast, hmul] using hrep
    · simpa [phaseToTorus, phaseRep, h1, hlast] using hrep
  · let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
    have hk : (⟨(j : ℕ) + d, by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
      ext
      simp [j]
      omega
    by_cases hlast : (j : ℕ) + 1 = d
    · have hmul :
          (q : ℝ) * (((q : ℝ))⁻¹ * (((AddCircle.equivIco (1 : ℝ) 0 (z i)).1 : ℝ))) =
            (((AddCircle.equivIco (1 : ℝ) 0 (z i)).1 : ℝ)) := by
        field_simp [hq0]
      simpa [phaseToTorus, phaseRep, h1, hlast, j, hk, hmul] using hrep
    · simpa [phaseToTorus, phaseRep, h1, hlast, j, hk] using hrep

/-- In the standard `q = 1` model, subtracting a Euclidean phase point after choosing the
fundamental representative descends to subtraction by the corresponding torus point. -/
theorem phaseToTorus_one_sub_phaseRep {d : ℕ} (x ω : RealCoord d) (z : PhaseTorus d) :
    phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        ((phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).1 - x,
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).2 - ω)
      = z - phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) (x, ω) := by
  ext i
  have hrep :
      ((((AddCircle.equivIco (1 : ℝ) 0) (z i)).1 : ℝ) : UnitAddCircle) = z i := by
    change (AddCircle.equivIco (1 : ℝ) 0).symm
        ((AddCircle.equivIco (1 : ℝ) 0) (z i)) = z i
    exact (AddCircle.equivIco (1 : ℝ) 0).left_inv (z i)
  by_cases h : (i : ℕ) < d
  · by_cases hi : (i : ℕ) + 1 = d
    · simpa [phaseToTorus, phaseRep, h, hi, Pi.sub_apply] using
        congrArg (fun u : UnitAddCircle => u - ((x ⟨i, h⟩ : ℝ) : UnitAddCircle)) hrep
    · simpa [phaseToTorus, phaseRep, h, hi, Pi.sub_apply] using
        congrArg (fun u : UnitAddCircle => u - ((x ⟨i, h⟩ : ℝ) : UnitAddCircle)) hrep
  · let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
    have hk : (⟨(j : ℕ) + d, by have := i.isLt; omega⟩ : PhaseTorusIndex d) = i := by
      ext
      simp [j]
      omega
    have hrepj :
        ((((AddCircle.equivIco (1 : ℝ) 0)
          (z ⟨(j : ℕ) + d, by have := i.isLt; omega⟩)).1 : ℝ) : UnitAddCircle) =
            z i := by
      simpa [hk] using hrep
    by_cases hj : (j : ℕ) + 1 = d
    · simpa [phaseToTorus, phaseRep, h, j, hj, hk, Pi.sub_apply] using
        congrArg (fun u : UnitAddCircle => u - ((ω j : ℝ) : UnitAddCircle)) hrepj
    · simpa [phaseToTorus, phaseRep, h, j, hj, hk, Pi.sub_apply] using
        congrArg (fun u : UnitAddCircle => u - ((ω j : ℝ) : UnitAddCircle)) hrepj

/-- Subtraction by a fixed phase-torus point preserves the normalized Haar measure. -/
theorem phaseTorus_sub_measurePreserving {d : ℕ} (c : PhaseTorus d) :
    MeasureTheory.MeasurePreserving (fun z : PhaseTorus d => z - c)
      (phaseTorusMeasure d) (phaseTorusMeasure d) := by
  refine ⟨?_, ?_⟩
  · exact (continuous_id.sub continuous_const).measurable
  · dsimp [phaseTorusMeasure]
    simpa [sub_eq_add_neg] using
      (MeasureTheory.map_add_right_eq_self
        (μ := (MeasureTheory.volume : MeasureTheory.Measure (PhaseTorus d))) (-c))

theorem phaseToTorus_surjective {d q : ℕ} (hq : 0 < q) :
    Function.Surjective (phaseToTorus (d := d) hq) := by
  intro z
  exact ⟨phaseRep hq z, phaseToTorus_phaseRep hq z⟩

theorem phaseRep_mem_fundamentalRectangle {d q : ℕ} (hq : 0 < q) (z : PhaseTorus d) :
    phaseRep hq z ∈ Q hq ×ˢ Qdual hq := by
  constructor
  · intro i
    let k : PhaseTorusIndex d := ⟨i, by have := i.isLt; omega⟩
    by_cases hlast : (i : ℕ) + 1 = d
    · have hrep :
          (((AddCircle.equivIco (1 : ℝ) 0 (z k)).1 : ℝ)) ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) :=
        (AddCircle.equivIco (1 : ℝ) 0 (z k)).2
      rcases hrep with ⟨h0, h1⟩
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hscaled :
          (q : ℝ) * (((AddCircle.equivIco (1 : ℝ) 0 (z k)).1 : ℝ)) ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
        constructor
        · exact mul_nonneg (show (0 : ℝ) ≤ q by exact_mod_cast hq.le) h0
        · have hlt := mul_lt_mul_of_pos_left h1 hq0
          simpa using hlt
      simpa [Q, phaseRep, k, hlast] using hscaled
    · have hrep :
          (((AddCircle.equivIco (1 : ℝ) 0 (z k)).1 : ℝ)) ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) :=
        (AddCircle.equivIco (1 : ℝ) 0 (z k)).2
      simpa [Q, phaseRep, k, hlast] using hrep
  · intro i
    let k : PhaseTorusIndex d := ⟨i + d, by have := i.isLt; omega⟩
    by_cases hlast : (i : ℕ) + 1 = d
    · have hrep :
          (((AddCircle.equivIco (1 : ℝ) 0 (z k)).1 : ℝ)) ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) :=
        (AddCircle.equivIco (1 : ℝ) 0 (z k)).2
      rcases hrep with ⟨h0, h1⟩
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hscaled :
          (q : ℝ)⁻¹ * (((AddCircle.equivIco (1 : ℝ) 0 (z k)).1 : ℝ)) ∈
            Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) := by
        constructor
        · have hqinv_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by
            exact inv_nonneg.mpr (show (0 : ℝ) ≤ q by exact_mod_cast hq.le)
          exact mul_nonneg hqinv_nonneg h0
        · have hlt := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hq0)
          simpa [div_eq_mul_inv, mul_assoc] using hlt
      simpa [Qdual, phaseRep, k, hlast] using hscaled
    · have hrep :
          (((AddCircle.equivIco (1 : ℝ) 0 (z k)).1 : ℝ)) ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) :=
        (AddCircle.equivIco (1 : ℝ) 0 (z k)).2
      simpa [Qdual, phaseRep, k, hlast] using hrep

theorem phaseRep_phaseToTorus_eq_self_of_mem_fundamental {d q : ℕ} (hq : 0 < q)
    {p : PhaseSpace d} (hp : p.1 ∈ Q hq ∧ p.2 ∈ Qdual hq) :
    phaseRep hq (phaseToTorus hq p) = p := by
  rcases hp with ⟨hx, hω⟩
  ext i
  · let k : PhaseTorusIndex d := ⟨i, by have := i.isLt; omega⟩
    by_cases hlast : (i : ℕ) + 1 = d
    · have hk : (((q : ℝ))⁻¹ * p.1 i) ∈ Set.Ico (0 : ℝ) 1 := by
        have hpq : p.1 i ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
          simpa [Q, hlast] using hx i
        rcases hpq with ⟨h0, h1⟩
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
        constructor
        · exact mul_nonneg (inv_nonneg.mpr (show (0 : ℝ) ≤ q by exact_mod_cast hq.le)) h0
        · have hscaled := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hq0)
          simpa [mul_assoc, hq0.ne', div_eq_mul_inv] using hscaled
      have hk' : (((q : ℝ))⁻¹ * p.1 i) ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by
        simpa using hk
      have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) =
            ((q : ℝ))⁻¹ * p.1 i := by
        have hcoe := congrArg Subtype.val
          (AddCircle.equivIco_coe_eq (𝕜 := ℝ) (p := (1 : ℝ)) (a := (0 : ℝ)) hk')
        simpa [k, phaseToTorus, hlast] using hcoe
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hmul : (q : ℝ) * (((q : ℝ))⁻¹ * p.1 i) = p.1 i := by
        field_simp [hq0]
      simp [phaseRep, k, hlast, hrep, hmul]
    · have hk : p.1 i ∈ Set.Ico (0 : ℝ) 1 := by
        simpa [Q, hlast] using hx i
      have hk' : p.1 i ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by
        simpa using hk
      have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) = p.1 i := by
        have hcoe := congrArg Subtype.val
          (AddCircle.equivIco_coe_eq (𝕜 := ℝ) (p := (1 : ℝ)) (a := (0 : ℝ)) hk')
        simpa [k, phaseToTorus, hlast] using hcoe
      simp [phaseRep, k, hlast, hrep]
  · let k : PhaseTorusIndex d := ⟨i + d, by have := i.isLt; omega⟩
    by_cases hlast : (i : ℕ) + 1 = d
    · have hk : (q : ℝ) * p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
        have hpq : p.2 i ∈ Set.Ico (0 : ℝ) ((q : ℝ))⁻¹ := by
          simpa [Qdual, hlast] using hω i
        rcases hpq with ⟨h0, h1⟩
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
        constructor
        · exact mul_nonneg (show (0 : ℝ) ≤ q by exact_mod_cast hq.le) h0
        · have hscaled := mul_lt_mul_of_pos_left h1 hq0
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hq0.ne'] using hscaled
      have hk' : (q : ℝ) * p.2 i ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by
        simpa using hk
      have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) =
            (q : ℝ) * p.2 i := by
        have hcoe := congrArg Subtype.val
          (AddCircle.equivIco_coe_eq (𝕜 := ℝ) (p := (1 : ℝ)) (a := (0 : ℝ)) hk')
        simpa [k, phaseToTorus, hlast] using hcoe
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hmul : ((q : ℝ))⁻¹ * ((q : ℝ) * p.2 i) = p.2 i := by
        field_simp [hq0]
      simp [phaseRep, k, hlast, hrep, hmul]
    · have hk : p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
        simpa [Qdual, hlast] using hω i
      have hk' : p.2 i ∈ Set.Ico (0 : ℝ) ((0 : ℝ) + 1) := by
        simpa using hk
      have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) = p.2 i := by
        have hcoe := congrArg Subtype.val
          (AddCircle.equivIco_coe_eq (𝕜 := ℝ) (p := (1 : ℝ)) (a := (0 : ℝ)) hk')
        simpa [k, phaseToTorus, hlast] using hcoe
      simp [phaseRep, k, hlast, hrep]

/-- Integer time shift that rewraps a phase point to the chosen Zak fundamental representative. -/
def phaseRepTimeShift {d q : ℕ} (_hq : 0 < q) (p : PhaseSpace d) :
    Fin d → ℤ :=
  fun i => if (i : ℕ) + 1 = d then Int.floor (((q : ℝ))⁻¹ * p.1 i) else Int.floor (p.1 i)

/-- Integer frequency shift that rewraps a phase point to the chosen Zak fundamental
representative. -/
def phaseRepFreqShift {d q : ℕ} (_hq : 0 < q) (p : PhaseSpace d) :
    Fin d → ℤ :=
  fun i => if (i : ℕ) + 1 = d then Int.floor ((q : ℝ) * p.2 i) else Int.floor (p.2 i)

theorem phaseRepTimeShift_measurable {d q : ℕ} (hq : 0 < q) :
    Measurable (phaseRepTimeShift (d := d) (q := q) hq) := by
  refine measurable_pi_lambda _ ?_
  intro i
  have hcoord : Measurable (fun p : PhaseSpace d => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  by_cases hi : (i : ℕ) + 1 = d
  · simpa [phaseRepTimeShift, hi] using Measurable.floor (measurable_const.mul hcoord)
  · simpa [phaseRepTimeShift, hi] using Measurable.floor hcoord

theorem phaseRepFreqShift_measurable {d q : ℕ} (hq : 0 < q) :
    Measurable (phaseRepFreqShift (d := d) (q := q) hq) := by
  refine measurable_pi_lambda _ ?_
  intro i
  have hcoord : Measurable (fun p : PhaseSpace d => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases hi : (i : ℕ) + 1 = d
  · simpa [phaseRepFreqShift, hi] using Measurable.floor (measurable_const.mul hcoord)
  · simpa [phaseRepFreqShift, hi] using Measurable.floor hcoord

theorem phaseRep_phaseToTorus_eq_add {d q : ℕ} (hq : 0 < q) (p : PhaseSpace d) :
    p = (
      (phaseRep hq (phaseToTorus hq p)).1 + lambdaOfInt hq (phaseRepTimeShift hq p),
      (phaseRep hq (phaseToTorus hq p)).2 + muOfInt hq (phaseRepFreqShift hq p)) := by
  ext i
  · let k : PhaseTorusIndex d := ⟨i, by have := i.isLt; omega⟩
    by_cases hlast : (i : ℕ) + 1 = d
    · have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) =
            Int.fract (((q : ℝ))⁻¹ * p.1 i) := by
        have hk :
            phaseToTorus hq p k = ((((q : ℝ))⁻¹ * p.1 i : ℝ) : UnitAddCircle) := by
          simp [phaseToTorus, k, hlast]
        rw [hk]
        convert AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x := ((q : ℝ))⁻¹ * p.1 i) using 1
        simp
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hfract :
          Int.fract (((q : ℝ))⁻¹ * p.1 i) * (q : ℝ) +
              ⌊((q : ℝ))⁻¹ * p.1 i⌋ • (q : ℝ) =
            p.1 i := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (Int.fract_div_mul_self_add_zsmul_eq
            (a := (q : ℝ)) (b := p.1 i) hq0)
      simpa [phaseRep, lambdaOfInt, phaseRepTimeShift, k, hlast, hrep, zsmul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc] using hfract.symm
    · have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) =
            Int.fract (p.1 i) := by
        have hk : phaseToTorus hq p k = ((p.1 i : ℝ) : UnitAddCircle) := by
          simp [phaseToTorus, k, hlast]
        rw [hk]
        convert AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x := p.1 i) using 1
        simp
      convert Int.fract_add_floor (p.1 i) using 1 <;>
        simp [phaseRep, lambdaOfInt, phaseRepTimeShift, k, hlast, hrep]
  · let k : PhaseTorusIndex d := ⟨i + d, by have := i.isLt; omega⟩
    by_cases hlast : (i : ℕ) + 1 = d
    · have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) =
            Int.fract ((q : ℝ) * p.2 i) := by
        have hk : phaseToTorus hq p k = (((q : ℝ) * p.2 i : ℝ) : UnitAddCircle) := by
          simp [phaseToTorus, k, hlast]
        rw [hk]
        convert AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x := (q : ℝ) * p.2 i) using 1
        simp
      have hq0 : (((q : ℝ))⁻¹ : ℝ) ≠ 0 := by
        exact inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
      have hfract :
          Int.fract ((q : ℝ) * p.2 i) * ((q : ℝ))⁻¹ +
              ⌊(q : ℝ) * p.2 i⌋ • (((q : ℝ))⁻¹ : ℝ) =
            p.2 i := by
        have := Int.fract_div_mul_self_add_zsmul_eq
          (a := ((q : ℝ))⁻¹) (b := p.2 i) hq0
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [phaseRep, muOfInt, phaseRepFreqShift, k, hlast, hrep, zsmul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc] using hfract.symm
    · have hrep :
          ((AddCircle.equivIco (1 : ℝ) 0 (phaseToTorus hq p k)).1 : ℝ) =
            Int.fract (p.2 i) := by
        have hk : phaseToTorus hq p k = ((p.2 i : ℝ) : UnitAddCircle) := by
          simp [phaseToTorus, k, hlast]
        rw [hk]
        convert AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x := p.2 i) using 1
        simp
      convert Int.fract_add_floor (p.2 i) using 1 <;>
        simp [phaseRep, muOfInt, phaseRepFreqShift, k, hlast, hrep]

theorem exists_phaseRep_phaseToTorus_shifts {d q : ℕ} (hq : 0 < q) (p : PhaseSpace d) :
    ∃ n m : Fin d → ℤ,
      p =
        ((phaseRep hq (phaseToTorus hq p)).1 + lambdaOfInt hq n,
          (phaseRep hq (phaseToTorus hq p)).2 + muOfInt hq m) := by
  exact ⟨phaseRepTimeShift hq p, phaseRepFreqShift hq p, phaseRep_phaseToTorus_eq_add hq p⟩

/-- Integral-transport form of `phaseToTorus`'s measure-preservation: for any
integrable `f : PhaseTorus d → ℝ`, the Haar integral on the torus equals the
Lebesgue integral of `f ∘ phaseToTorus hq` over the rectangle `Q hq × Qdual hq`.
This is the measure-preservation statement in the form actually needed by
downstream Parseval arguments; the scaling factor `|Q × Qdual| = 1` is
absorbed by the restriction to the rectangle and the normalized Haar measure
on the torus. -/
theorem phaseToTorus_measurePreserving {d q : ℕ} (hq : 0 < q)
    (f : PhaseTorus d → ℝ) (_hf : MeasureTheory.Integrable f (phaseTorusMeasure d)) :
    ∫ z : PhaseTorus d, f z ∂ phaseTorusMeasure d =
      ∫ p in (Q hq ×ˢ Qdual hq), f (phaseToTorus hq p) := by
  let g : RealCoord (2 * d) → ℝ := fun x => f (fun i => ((x i : ℝ) : UnitAddCircle))
  calc
    ∫ z : PhaseTorus d, f z ∂ phaseTorusMeasure d
      = ∫ x in packedUnitCubeIoc d, g x := by
          letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
          let hpre :=
            UnitAddTorus.integral_preimage (d := PhaseTorusIndex d) (f := f) (a := fun _ => (0 : ℝ))
          have hset :
              packedUnitCubeIoc d =
                {x : RealCoord (2 * d) | ∀ i : PhaseTorusIndex d, x i ∈ Set.Ioc (0 : ℝ) 1} := by
            ext x
            simp [packedUnitCubeIoc]
          rw [hset]
          simpa [phaseTorusMeasure, g, Set.mem_Ioc] using hpre
    _ = ∫ x in packedUnitCubeIco d, g x := by
          rw [MeasureTheory.setIntegral_congr_set (packedUnitCubeIco_ae_eq_Ioc (d := d)).symm]
    _ = ∫ x in (packedRescale (d := d) hq) ⁻¹' packedUnitCubeIco d,
          g (packedRescale (d := d) hq x) := by
          symm
          exact (packedRescale_measurePreserving (d := d) hq).setIntegral_preimage_emb
            (packedRescale_measurableEmbedding (d := d) hq) g (packedUnitCubeIco d)
    _ = ∫ x in packedRectangleIco (d := d) hq, g (packedRescale (d := d) hq x) := by
          rw [preimage_packedRescale_unitCubeIco (d := d) hq]
    _ = ∫ x in packedRectangleIco (d := d) hq, f (phaseToTorus hq (phasePackEquiv (d := d) x)) := by
          have hs : MeasurableSet (packedRectangleIco (d := d) hq) := by
            simpa [packedRectangleIco] using
              (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [MeasureTheory.self_mem_ae_restrict hs] with x hx
          rw [phaseToTorus_phasePackEquiv_eq_packedRescale (d := d) hq x]
    _ = ∫ x in (phasePackEquiv (d := d)) ⁻¹' (Q hq ×ˢ Qdual hq),
          f (phaseToTorus hq (phasePackEquiv (d := d) x)) := by
          rw [preimage_phasePackEquiv_fundamentalRectangle (d := d) hq]
    _ = ∫ p in (Q hq ×ˢ Qdual hq), f (phaseToTorus hq p) := by
          exact (phasePackEquiv_measurePreserving (d := d)).setIntegral_preimage_emb
            (phasePackEquiv (d := d)).measurableEmbedding
            (fun p => f (phaseToTorus hq p)) (Q hq ×ˢ Qdual hq)

theorem phaseToTorus_shift_time {d q : ℕ} (hq : 0 < q) (n : Fin d → ℤ)
    (p : PhaseSpace d) :
    phaseToTorus hq (p.1 + lambdaOfInt hq n, p.2) = phaseToTorus hq p := by
  funext i
  simp only [phaseToTorus, lambdaOfInt, Pi.add_apply]
  by_cases h1 : (i : ℕ) < d
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (i : ℕ) + 1 = d
    · simp only [h2, ↓reduceIte]
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hrw : ((q : ℝ))⁻¹ * (p.1 ⟨↑i, h1⟩ + (q : ℝ) * (n ⟨↑i, h1⟩ : ℝ))
          = ((q : ℝ))⁻¹ * p.1 ⟨↑i, h1⟩ + (((n ⟨↑i, h1⟩ : ℤ) : ℝ)) := by
        field_simp
      rw [hrw, AddCircle.coe_add]
      have hzero : ((((n ⟨↑i, h1⟩ : ℤ) : ℝ)) : UnitAddCircle) = 0 := by
        refine (AddCircle.coe_eq_zero_iff _).mpr ⟨n ⟨↑i, h1⟩, ?_⟩
        simp [zsmul_eq_mul]
      rw [hzero, add_zero]
    · simp only [h2, ↓reduceIte]
      have hrw : (p.1 ⟨↑i, h1⟩ + (n ⟨↑i, h1⟩ : ℝ))
          = p.1 ⟨↑i, h1⟩ + (((n ⟨↑i, h1⟩ : ℤ) : ℝ)) := by
        ring
      rw [hrw, AddCircle.coe_add]
      have hzero : ((((n ⟨↑i, h1⟩ : ℤ) : ℝ)) : UnitAddCircle) = 0 := by
        refine (AddCircle.coe_eq_zero_iff _).mpr ⟨n ⟨↑i, h1⟩, ?_⟩
        simp [zsmul_eq_mul]
      rw [hzero, add_zero]
  · simp only [h1, ↓reduceDIte]

theorem phaseToTorus_shift_freq {d q : ℕ} (hq : 0 < q) (m : Fin d → ℤ)
    (p : PhaseSpace d) :
    phaseToTorus hq (p.1, p.2 + muOfInt hq m) = phaseToTorus hq p := by
  funext i
  simp only [phaseToTorus, muOfInt, Pi.add_apply]
  by_cases h1 : (i : ℕ) < d
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (i : ℕ) - d + 1 = d
    · simp only [h2, ↓reduceIte]
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      set j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
      have hrw : (q : ℝ) * (p.2 j + ((q : ℝ))⁻¹ * (m j : ℝ))
          = (q : ℝ) * p.2 j + (((m j : ℤ) : ℝ)) := by
        field_simp
      rw [hrw, AddCircle.coe_add]
      have hzero : ((((m j : ℤ) : ℝ)) : UnitAddCircle) = 0 := by
        refine (AddCircle.coe_eq_zero_iff _).mpr ⟨m j, ?_⟩
        simp [zsmul_eq_mul]
      rw [hzero, add_zero]
    · simp only [h2, ↓reduceIte]
      set j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
      have hrw : (p.2 j + (m j : ℝ)) = p.2 j + (((m j : ℤ) : ℝ)) := by ring
      rw [hrw, AddCircle.coe_add]
      have hzero : ((((m j : ℤ) : ℝ)) : UnitAddCircle) = 0 := by
        refine (AddCircle.coe_eq_zero_iff _).mpr ⟨m j, ?_⟩
        simp [zsmul_eq_mul]
      rw [hzero, add_zero]

/-! ### Definition block C: rectangular characters and Fourier coefficients -/

/-- Rectangular torus character:
`rectCharacter (n, m) = UnitAddTorus.mFourier (phaseIntIndexEquiv (n,m))`. -/
def rectCharacter {d : ℕ} (nm : PhaseIntIndex d) :
    PhaseTorus d → ℂ :=
  fun z => UnitAddTorus.mFourier (phaseIntIndexEquiv nm) z

/-- Rectangular torus character as an `L²` function. -/
def rectCharacterLp {d : ℕ} (nm : PhaseIntIndex d) :
    MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d) := by
  letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  simpa [phaseTorusMeasure] using
    (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv nm))

/-- Rectangular torus Fourier coefficient. -/
def rectFourierCoeff {d : ℕ}
    (f : MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d))
    (nm : PhaseIntIndex d) : ℂ :=
  UnitAddTorus.mFourierCoeff ((f : PhaseTorus d → ℂ)) (phaseIntIndexEquiv nm)

theorem rectCharacter_eq_mFourier {d : ℕ} (nm : PhaseIntIndex d)
    (z : PhaseTorus d) :
    rectCharacter nm z =
      UnitAddTorus.mFourier (phaseIntIndexEquiv nm) z := by
  rfl

theorem rectCharacter_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (n m : Fin d → ℤ) (x ω : RealCoord d) :
    rectCharacter (d := d) (n, m) (phaseToTorus hq (x, ω)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((dotProduct (muOfInt hq m) x - dotProduct (lambdaOfInt hq n) ω) : ℝ) : ℂ)) := by
  change (∏ i : PhaseTorusIndex d,
      fourier (phaseIntIndexEquiv (n, m) i) ((phaseToTorus hq (x, ω)) i)) = _
  trans ∏ i : PhaseTorusIndex d,
      Complex.exp (2 * Real.pi * Complex.I *
        ((phaseIntIndexEquiv (n, m) i : ℤ) : ℂ) *
          (if h : (i : ℕ) < d then
            if (i : ℕ) + 1 = d then (((q : ℝ))⁻¹ * x ⟨i, h⟩ : ℝ)
            else x ⟨i, h⟩
          else
            let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
            if (j : ℕ) + 1 = d then ((q : ℝ) * ω j : ℝ) else ω j))
  · refine Finset.prod_congr rfl ?_
    intro i hi
    by_cases h : (i : ℕ) < d
    · by_cases hi' : (i : ℕ) + 1 = d
      · have hfourier :=
            fourier_coe_apply (T := (1 : ℝ)) (n := m ⟨i, h⟩) (x := ((q : ℝ))⁻¹ * x ⟨i, h⟩)
        simp [phaseToTorus, phaseIntIndexEquiv, h, hi', hfourier]
      · have hfourier := fourier_coe_apply (T := (1 : ℝ)) (n := m ⟨i, h⟩) (x := x ⟨i, h⟩)
        simp [phaseToTorus, phaseIntIndexEquiv, h, hi', hfourier]
    · let j : Fin d := ⟨(i : ℕ) - d, by have := i.isLt; omega⟩
      by_cases hi' : (j : ℕ) + 1 = d
      · simpa [phaseToTorus, phaseIntIndexEquiv, h, j, hi'] using
          (fourier_coe_apply (T := (1 : ℝ)) (n := -n j) (x := (q : ℝ) * ω j))
      · simpa [phaseToTorus, phaseIntIndexEquiv, h, j, hi'] using
          (fourier_coe_apply (T := (1 : ℝ)) (n := -n j) (x := ω j))
  rw [← Complex.exp_sum]
  congr 1
  rw [← (phaseFinEquiv (d := d)).sum_comp, Fintype.sum_sum_type]
  suffices hsimp :
      ∑ i : Fin d, 2 * ↑Real.pi * Complex.I * ↑(m i) *
          ↑(if ↑i + 1 = d then (↑q)⁻¹ * x i else x i) +
        -∑ i : Fin d, 2 * ↑Real.pi * Complex.I * ↑(n i) *
          ↑(if ↑i + 1 = d then ↑q * ω i else ω i) =
        2 * ↑Real.pi * Complex.I *
          (∑ i : Fin d, ↑(if ↑i + 1 = d then (↑q)⁻¹ * ↑(m i) * x i else ↑(m i) * x i) -
            ∑ i : Fin d, ↑(if ↑i + 1 = d then ↑q * ↑(n i) * ω i else ↑(n i) * ω i)) by
    simpa [phaseIntIndexEquiv, dotProduct, lambdaOfInt, muOfInt, phaseFinEquiv_apply_inl,
      phaseFinEquiv_apply_inr] using hsimp
  have hTime :
      (∑ i : Fin d, 2 * ↑Real.pi * Complex.I * ↑(m i) *
          ↑(if ↑i + 1 = d then (↑q)⁻¹ * x i else x i)) =
        2 * ↑Real.pi * Complex.I *
          (∑ i : Fin d, ↑(if ↑i + 1 = d then (↑q)⁻¹ * ↑(m i) * x i else ↑(m i) * x i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : (i : ℕ) + 1 = d
    · simp [h]
      ring
    · simp [h]
      ring
  have hFreq :
      (∑ i : Fin d, 2 * ↑Real.pi * Complex.I * ↑(n i) *
          ↑(if ↑i + 1 = d then ↑q * ω i else ω i)) =
        2 * ↑Real.pi * Complex.I *
          (∑ i : Fin d, ↑(if ↑i + 1 = d then ↑q * ↑(n i) * ω i else ↑(n i) * ω i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : (i : ℕ) + 1 = d
    · simp [h]
      ring
    · simp [h]
      ring
  rw [hTime, hFreq, mul_sub]
  simp [sub_eq_add_neg]

theorem rectCharacterLp_eq_mFourierLp {d : ℕ} (nm : PhaseIntIndex d) :
    rectCharacterLp nm =
      (by
        letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
        exact UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv nm)) := by
  letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  simp [rectCharacterLp, phaseTorusMeasure]

/-! ### Public theorem block D: Fourier expansion and Parseval -/

theorem hasSum_rectFourier_series_L2 {d : ℕ}
    (f : MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d)) :
    HasSum (fun (nm : PhaseIntIndex d) =>
      rectFourierCoeff f nm •
        UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv nm)) f := by
  simpa [rectFourierCoeff] using
    (Equiv.hasSum_iff (phaseIntIndexEquiv (d := d))).2
      (UnitAddTorus.hasSum_mFourier_series_L2 (d := PhaseTorusIndex d) (f := f))

theorem hasSum_sq_rectFourierCoeff {d : ℕ}
    (f : MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d)) :
    HasSum (fun (nm : PhaseIntIndex d) => ‖rectFourierCoeff f nm‖^2)
      (∫ t : PhaseTorus d, ‖(f : PhaseTorus d → ℂ) t‖^2 ∂ phaseTorusMeasure d) := by
  simpa [rectFourierCoeff] using
    (Equiv.hasSum_iff (phaseIntIndexEquiv (d := d))).2
      (UnitAddTorus.hasSum_sq_mFourierCoeff (d := PhaseTorusIndex d) (f := f))

theorem rectFourierCoeff_eq_mFourierCoeff {d : ℕ}
    (f : MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d))
    (nm : PhaseIntIndex d) :
    rectFourierCoeff f nm =
      UnitAddTorus.mFourierCoeff (f : PhaseTorus d → ℂ) (phaseIntIndexEquiv nm) := by
  rfl

theorem rectCharacter_span_dense {d : ℕ} :
    (Submodule.span ℂ (Set.range (rectCharacterLp (d := d)))).topologicalClosure = ⊤ := by
  letI : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  have hrange :
      Set.range (rectCharacterLp (d := d)) =
        Set.range (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2) := by
    ext f
    constructor
    · rintro ⟨nm, rfl⟩
      exact ⟨phaseIntIndexEquiv nm, by simpa using rectCharacterLp_eq_mFourierLp nm⟩
    · rintro ⟨n, hn⟩
      refine ⟨(phaseIntIndexEquiv (d := d)).symm n, ?_⟩
      rw [rectCharacterLp_eq_mFourierLp]
      simp [hn]
  rw [hrange]
  simpa using
    (UnitAddTorus.span_mFourierLp_closure_eq_top (d := PhaseTorusIndex d) (p := 2) (by simp))

end

end Common
end SchwartzGaborFrames
