/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CoordinateSpaces
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Common/PeriodicFormsOnCube

Cube-based replacement for Stokes on the torus: exact periodic top-degree
forms integrate to zero on the phase cube.
-/

namespace SchwartzGaborFrames
namespace Common

open MeasureTheory
open scoped Real Complex TensorProduct

/-! ### Definition block A: phase-cube forms and periodicity -/

/-- Complex-valued `2q`-forms on `PhaseSlice q`. -/
abbrev PhaseTopForm (q : ℕ) : Type :=
  PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q)]→L[ℝ] ℂ

/-- Complex-valued `(2q-1)`-forms on `PhaseSlice q`. -/
abbrev PhaseOneLessTopForm (q : ℕ) : Type :=
  PhaseSlice q → PhaseSlice q [⋀^Fin (2 * q - 1)]→L[ℝ] ℂ

/-- The closed cube `[0,1]^{2q}` in `PhaseSlice q`. -/
def phaseCube (q : ℕ) : Set (PhaseSlice q) :=
  {p | (∀ i : Fin q, p.1 i ∈ Set.Icc (0:ℝ) 1) ∧
       (∀ i : Fin q, p.2 i ∈ Set.Icc (0:ℝ) 1)}

def IsZPhasePeriodicForm {q k : ℕ}
    (β : PhaseSlice q → PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
  ∀ (n m : Fin q → ℤ) (p : PhaseSlice q), β (phaseShift n m p) = β p

/-! ### Definition block B: coefficient extraction and cube integral -/

/-- The interleaved basis realizing the frozen orientation
`du_0 ∧ dv_0 ∧ … ∧ du_{q-1} ∧ dv_{q-1}`.

Intended output (by parity on `Fin (2*q)`):
* at an even index `2r`, produce the basis vector `(δ_r, 0) ∈ PhaseSlice q =
  RealCoord q × RealCoord q` — i.e. the time direction `e_{u_r}`;
* at an odd index `2r+1`, produce the basis vector `(0, δ_r)` — i.e. the
  frequency direction `e_{v_r}`.

The explicit `Fin`-parity construction with the `r < q` bound recovered from
the index is intricate; downstream proofs should use this via the parity
specification above. -/
noncomputable def interleavedBasis (q : ℕ) : Fin (2 * q) → PhaseSlice q :=
  fun i =>
    if Even i.val then
      -- even index 2r ↦ (δ_r, 0)
      ((fun j : Fin q => if j.val = i.val / 2 then (1 : ℝ) else 0),
       (fun _ : Fin q => (0 : ℝ)))
    else
      -- odd index 2r+1 ↦ (0, δ_r)
      ((fun _ : Fin q => (0 : ℝ)),
       (fun j : Fin q => if j.val = i.val / 2 then (1 : ℝ) else 0))

/-- Top-form coefficient in the frozen orientation. -/
noncomputable def topFormCoeff {q : ℕ} (ω : PhaseTopForm q) (p : PhaseSlice q) : ℂ :=
  ω p (interleavedBasis q)

/-- The cube integral of a top-form, defined as the integral of its
interleaved-orientation scalar coefficient over `phaseCube q`. -/
noncomputable def integralPhaseCubeTopForm {q : ℕ} (ω : PhaseTopForm q) : ℂ :=
  ∫ p in phaseCube q, topFormCoeff ω p

private theorem phaseCube_eq_Icc (q : ℕ) :
    phaseCube q = Set.Icc (0 : PhaseSlice q) 1 := by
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

private noncomputable def evalAltConst {q k : ℕ} (v : Fin k → PhaseSlice q) :
    (PhaseSlice q [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ω => ω v
      map_add' := by intro ω η; simp
      map_smul' := by intro c ω; simp }
    (∏ i, ‖v i‖)
    (by
      intro ω
      calc
        ‖ω v‖ ≤ ‖ω‖ * ∏ i, ‖v i‖ := ContinuousAlternatingMap.le_opNorm ω v
        _ = (∏ i, ‖v i‖) * ‖ω‖ := by ring)

private noncomputable def phaseInterleavedIndexMap (q : ℕ) :
    Fin q ⊕ Fin q → Fin (2 * q)
  | Sum.inl j => ⟨2 * j.1, by have hj := j.2; omega⟩
  | Sum.inr j => ⟨2 * j.1 + 1, by have hj := j.2; omega⟩

private noncomputable def phaseInterleavedIndexInv (q : ℕ) :
    Fin (2 * q) → Fin q ⊕ Fin q :=
  fun i =>
    if h : Even i.1 then
      Sum.inl ⟨i.1 / 2, by omega⟩
    else
      Sum.inr ⟨i.1 / 2, by omega⟩

private theorem phaseInterleavedIndex_left_inv (q : ℕ) :
    Function.LeftInverse (phaseInterleavedIndexInv q) (phaseInterleavedIndexMap q) := by
  intro x
  cases x with
  | inl j =>
      simp [phaseInterleavedIndexMap, phaseInterleavedIndexInv]
  | inr j =>
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [phaseInterleavedIndexMap, phaseInterleavedIndexInv, hdiv]

private theorem phaseInterleavedIndex_right_inv (q : ℕ) :
    Function.RightInverse (phaseInterleavedIndexInv q) (phaseInterleavedIndexMap q) := by
  intro i
  by_cases h : Even i.1
  · rcases h with ⟨k, hk⟩
    have hdiv : (k + k) / 2 = k := by omega
    ext
    simp [phaseInterleavedIndexMap, phaseInterleavedIndexInv, hk, hdiv]
    omega
  · rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    ext
    simp [phaseInterleavedIndexMap, phaseInterleavedIndexInv, hk, hdiv]

private noncomputable def phaseInterleavedIndexEquiv (q : ℕ) :
    Fin q ⊕ Fin q ≃ Fin (2 * q) where
  toFun := phaseInterleavedIndexMap q
  invFun := phaseInterleavedIndexInv q
  left_inv := phaseInterleavedIndex_left_inv q
  right_inv := phaseInterleavedIndex_right_inv q

private theorem phaseInterleavedIndexMap_injective (q : ℕ) :
    Function.Injective (phaseInterleavedIndexMap q) :=
  (phaseInterleavedIndex_left_inv q).injective

private noncomputable def phaseInterleavedLinearEquiv (q : ℕ) :
    PhaseSlice q ≃L[ℝ] RealCoord (2 * q) :=
  (((LinearEquiv.sumArrowLequivProdArrow (Fin q) (Fin q) ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (phaseInterleavedIndexEquiv q)).symm).toContinuousLinearEquiv)

private theorem phaseInterleavedLinearEquiv_measurePreserving (q : ℕ) :
    MeasureTheory.MeasurePreserving (phaseInterleavedLinearEquiv q) MeasureTheory.volume
      MeasureTheory.volume := by
  let eProdSum : PhaseSlice q ≃ᵐ (Fin q ⊕ Fin q → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin q ⊕ Fin q => ℝ)).symm
  let eSumFin : (Fin q ⊕ Fin q → ℝ) ≃ᵐ RealCoord (2 * q) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin q ⊕ Fin q => ℝ)
      (phaseInterleavedIndexEquiv q).symm).symm
  have hProdSum : MeasureTheory.MeasurePreserving eProdSum MeasureTheory.volume
      MeasureTheory.volume := by
    simpa [eProdSum] using
      (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
        (fun _ : Fin q ⊕ Fin q => ℝ)).symm
  have hSumFin : MeasureTheory.MeasurePreserving eSumFin MeasureTheory.volume
      MeasureTheory.volume := by
    simpa [eSumFin] using
      (MeasureTheory.volume_measurePreserving_piCongrLeft
        (fun _ : Fin q ⊕ Fin q => ℝ) (phaseInterleavedIndexEquiv q).symm).symm
  simpa [phaseInterleavedLinearEquiv, eProdSum, eSumFin] using hSumFin.comp hProdSum

private theorem phaseInterleavedLinearEquiv_apply_inl {q : ℕ} (x : PhaseSlice q) (j : Fin q) :
    phaseInterleavedLinearEquiv q x (phaseInterleavedIndexMap q (Sum.inl j)) = x.1 j := by
  change (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) ℝ).symm x
      (phaseInterleavedIndexInv q (phaseInterleavedIndexMap q (Sum.inl j))) = x.1 j
  rw [phaseInterleavedIndex_left_inv q (Sum.inl j)]
  rfl

private theorem phaseInterleavedLinearEquiv_apply_inr {q : ℕ} (x : PhaseSlice q) (j : Fin q) :
    phaseInterleavedLinearEquiv q x (phaseInterleavedIndexMap q (Sum.inr j)) = x.2 j := by
  change (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) ℝ).symm x
      (phaseInterleavedIndexInv q (phaseInterleavedIndexMap q (Sum.inr j))) = x.2 j
  rw [phaseInterleavedIndex_left_inv q (Sum.inr j)]
  rfl

private theorem phaseInterleavedLinearEquiv_zero (q : ℕ) :
    phaseInterleavedLinearEquiv q (0 : PhaseSlice q) = 0 := by
  exact map_zero (phaseInterleavedLinearEquiv q : PhaseSlice q →L[ℝ] RealCoord (2 * q))

private theorem phaseInterleavedLinearEquiv_one (q : ℕ) :
    phaseInterleavedLinearEquiv q (1 : PhaseSlice q) = 1 := by
  ext i
  cases h : phaseInterleavedIndexInv q i with
  | inl j =>
      have hi : i = phaseInterleavedIndexMap q (Sum.inl j) := by
        calc
          i = phaseInterleavedIndexMap q (phaseInterleavedIndexInv q i) :=
            (phaseInterleavedIndex_right_inv q i).symm
          _ = phaseInterleavedIndexMap q (Sum.inl j) := by simp [h]
      simp [hi, phaseInterleavedLinearEquiv_apply_inl]
  | inr j =>
      have hi : i = phaseInterleavedIndexMap q (Sum.inr j) := by
        calc
          i = phaseInterleavedIndexMap q (phaseInterleavedIndexInv q i) :=
            (phaseInterleavedIndex_right_inv q i).symm
          _ = phaseInterleavedIndexMap q (Sum.inr j) := by simp [h]
      simp [hi, phaseInterleavedLinearEquiv_apply_inr]

private theorem phaseInterleavedLinearEquiv_symm_piSingle {q : ℕ} (i : Fin (2 * q)) :
    (phaseInterleavedLinearEquiv q).symm (Pi.single i (1 : ℝ)) = interleavedBasis q i := by
  cases h : phaseInterleavedIndexInv q i with
  | inl j0 =>
      have hi : phaseInterleavedIndexMap q (Sum.inl j0) = i := by
        simpa [h] using phaseInterleavedIndex_right_inv q i
      ext j
      · have hj := phaseInterleavedLinearEquiv_apply_inl
            ((phaseInterleavedLinearEquiv q).symm (Pi.single i (1 : ℝ))) j
        rw [← hi]
        rw [ContinuousLinearEquiv.apply_symm_apply, ← hi] at hj
        by_cases hEq : j = j0
        · subst hEq
          simpa [interleavedBasis, phaseInterleavedIndexMap] using hj.symm
        · have hneqMap :
              phaseInterleavedIndexMap q (Sum.inl j) ≠
                phaseInterleavedIndexMap q (Sum.inl j0) := by
            intro hMap
            apply hEq
            exact Sum.inl.inj (phaseInterleavedIndexMap_injective q hMap)
          simpa [Pi.single_apply, interleavedBasis, phaseInterleavedIndexMap, hEq, hneqMap]
            using hj.symm
      · have hj := phaseInterleavedLinearEquiv_apply_inr
            ((phaseInterleavedLinearEquiv q).symm (Pi.single i (1 : ℝ))) j
        rw [← hi]
        rw [ContinuousLinearEquiv.apply_symm_apply, ← hi] at hj
        have hneqNum : 2 * j.1 + 1 ≠ 2 * j0.1 := by omega
        simpa [Pi.single_apply, interleavedBasis, phaseInterleavedIndexMap, hneqNum] using hj.symm
  | inr j0 =>
      have hi : phaseInterleavedIndexMap q (Sum.inr j0) = i := by
        simpa [h] using phaseInterleavedIndex_right_inv q i
      ext j
      · have hj := phaseInterleavedLinearEquiv_apply_inl
            ((phaseInterleavedLinearEquiv q).symm (Pi.single i (1 : ℝ))) j
        rw [← hi]
        rw [ContinuousLinearEquiv.apply_symm_apply, ← hi] at hj
        have hneqNum : 2 * j.1 ≠ 2 * j0.1 + 1 := by omega
        simpa [Pi.single_apply, interleavedBasis, phaseInterleavedIndexMap, hneqNum] using hj.symm
      · have hj := phaseInterleavedLinearEquiv_apply_inr
            ((phaseInterleavedLinearEquiv q).symm (Pi.single i (1 : ℝ))) j
        rw [← hi]
        rw [ContinuousLinearEquiv.apply_symm_apply, ← hi] at hj
        by_cases hEq : j = j0
        · subst hEq
          have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
          simpa [interleavedBasis, phaseInterleavedIndexMap, hdiv] using hj.symm
        · have hneqMap :
              phaseInterleavedIndexMap q (Sum.inr j) ≠
                phaseInterleavedIndexMap q (Sum.inr j0) := by
            intro hMap
            apply hEq
            exact Sum.inr.inj (phaseInterleavedIndexMap_injective q hMap)
          have hdiv : (2 * j0.1 + 1) / 2 = j0.1 := by omega
          simpa [Pi.single_apply, interleavedBasis, phaseInterleavedIndexMap, hEq, hneqMap, hdiv]
            using hj.symm

private theorem phaseInterleavedLinearEquiv_le_iff {q : ℕ} (x y : PhaseSlice q) :
    phaseInterleavedLinearEquiv q x ≤ phaseInterleavedLinearEquiv q y ↔ x ≤ y := by
  constructor
  · intro hxy
    constructor
    · intro j
      simpa [phaseInterleavedLinearEquiv_apply_inl] using
        hxy (phaseInterleavedIndexMap q (Sum.inl j))
    · intro j
      simpa [phaseInterleavedLinearEquiv_apply_inr] using
        hxy (phaseInterleavedIndexMap q (Sum.inr j))
  · intro hxy i
    cases h : phaseInterleavedIndexInv q i with
    | inl j =>
      have hi : i = phaseInterleavedIndexMap q (Sum.inl j) := by
        calc
          i = phaseInterleavedIndexMap q (phaseInterleavedIndexInv q i) :=
            (phaseInterleavedIndex_right_inv q i).symm
          _ = phaseInterleavedIndexMap q (Sum.inl j) := by simp [h]
      simpa [hi, phaseInterleavedLinearEquiv_apply_inl]
        using hxy.1 j
    | inr j =>
      have hi : i = phaseInterleavedIndexMap q (Sum.inr j) := by
        calc
          i = phaseInterleavedIndexMap q (phaseInterleavedIndexInv q i) :=
            (phaseInterleavedIndex_right_inv q i).symm
          _ = phaseInterleavedIndexMap q (Sum.inr j) := by simp [h]
      simpa [hi, phaseInterleavedLinearEquiv_apply_inr]
        using hxy.2 j

private theorem cast_extDeriv_interleaved_eval {q : ℕ}
    (β : PhaseOneLessTopForm q) (x : PhaseSlice q)
    (hdeg : 2 * q - 1 + 1 = 2 * q) :
    let ω : PhaseTopForm q := Eq.mp (by simp [PhaseTopForm, hdeg]) (extDeriv β)
    let e : Fin (2 * q - 1 + 1) ≃ Fin (2 * q) := Equiv.cast (by simp [hdeg])
    let w : Fin (2 * q - 1 + 1) → PhaseSlice q := fun i => interleavedBasis q (e i)
    ω x (interleavedBasis q) = (extDeriv β x) w := by
  cases q with
  | zero =>
      cases hdeg
  | succ q =>
      dsimp
      rfl

theorem extDeriv_apply_const_tuple {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[ℝ] ℂ} {x : E}
    (hω : DifferentiableAt ℝ ω x) (w : Fin (n + 1) → E) :
    (extDeriv ω x) w =
      ∑ i : Fin (n + 1), (((-1 : ℝ) ^ (i : ℕ)) : ℝ) •
        fderiv ℝ (fun y => ω y (i.removeNth w)) x (w i) := by
  simpa using
    (extDeriv_apply_vectorField_of_pairwise_commute (ω := ω) (x := x)
      (V := fun i _ => w i) hω
      (fun i => differentiableAt_const (c := w i))
      (by
        intro i j hij
        simp [VectorField.lieBracket]))

theorem topFormCoeff_extDeriv_eq_coordinate_sum {q : ℕ}
    (hq : 0 < q)
    (β : PhaseOneLessTopForm q)
    (hβ_smooth : ContDiff ℝ 1 β)
    (x : PhaseSlice q) :
    let hdeg : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel (by omega : 1 ≤ 2 * q)
    let ω : PhaseTopForm q := Eq.mp (by simp [PhaseTopForm, hdeg]) (extDeriv β)
    let e : Fin (2 * q - 1 + 1) ≃ Fin (2 * q) := Equiv.cast (by simp [hdeg])
    let eL : PhaseSlice q ≃L[ℝ] (Fin (2 * q - 1 + 1) → ℝ) :=
      (phaseInterleavedLinearEquiv q).trans
        (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e).symm
    let w : Fin (2 * q - 1 + 1) → PhaseSlice q := fun i => interleavedBasis q (e i)
    let f : Fin (2 * q - 1 + 1) → PhaseSlice q → ℂ :=
      fun i y => (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • β y (i.removeNth w)
    topFormCoeff ω x = ∑ i : Fin (2 * q - 1 + 1), (fderiv ℝ (f i) x) (eL.symm (Pi.single i 1)) :=
  by
    have h2q : 1 ≤ 2 * q := by
      omega
    let hdeg : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel h2q
    let ω : PhaseTopForm q := Eq.mp (by simp [PhaseTopForm, hdeg]) (extDeriv β)
    let e : Fin (2 * q - 1 + 1) ≃ Fin (2 * q) := Equiv.cast (by simp [hdeg])
    let eL : PhaseSlice q ≃L[ℝ] (Fin (2 * q - 1 + 1) → ℝ) :=
      (phaseInterleavedLinearEquiv q).trans
        (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e).symm
    let w : Fin (2 * q - 1 + 1) → PhaseSlice q := fun i => interleavedBasis q (e i)
    let f : Fin (2 * q - 1 + 1) → PhaseSlice q → ℂ :=
      fun i y => (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • β y (i.removeNth w)
    have hsymm_single (i : Fin (2 * q - 1 + 1)) : eL.symm (Pi.single i (1 : ℝ)) = w i := by
      have hpi :
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e)
              (Pi.single i (1 : ℝ)) =
            Pi.single (e i) (1 : ℝ) := by
        ext j
        by_cases hji : j = e i
        · subst hji
          simp [ContinuousLinearEquiv.piCongrLeft]
        · have hne : e.symm j ≠ i := by
            intro hij
            apply hji
            simpa using congrArg e hij
          simpa [ContinuousLinearEquiv.piCongrLeft, Pi.single_apply, hne, hji] using
            (Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin (2 * q) => ℝ) (e := e)
              (f := Pi.single i (1 : ℝ)) (b := j))
      change
          (phaseInterleavedLinearEquiv q).symm
              ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e)
                (Pi.single i (1 : ℝ))) =
            interleavedBasis q (e i)
      rw [hpi]
      simpa using phaseInterleavedLinearEquiv_symm_piSingle (q := q) (e i)
    have hω : ω x (interleavedBasis q) = (extDeriv β x) w := by
      simpa [ω, e, w, hdeg] using cast_extDeriv_interleaved_eval (q := q) β x hdeg
    have hβx : DifferentiableAt ℝ β x := hβ_smooth.differentiable one_ne_zero x
    change ω x (interleavedBasis q) = _
    rw [hω]
    have hext :
        (extDeriv β x) w =
          ∑ i : Fin (2 * q - 1 + 1), (((-1 : ℝ) ^ (i : ℕ)) : ℝ) •
            fderiv ℝ (fun y => β y (i.removeNth w)) x (w i) := by
      simpa [w] using
        (extDeriv_apply_vectorField_of_pairwise_commute (ω := β) (x := x)
          (V := fun i _ => w i) hβx
          (fun i => differentiableAt_const (c := w i))
          (by
            intro i j hij
            simp [VectorField.lieBracket]))
    rw [hext]
    simp only
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hb : HasFDerivAt (fun y => β y (i.removeNth w))
        ((fderiv ℝ β x).flipAlternating (i.removeNth w)) x := by
      have hbx : HasFDerivAt β (fderiv ℝ β x) x := hβx.hasFDerivAt
      simpa [w] using hbx.continuousAlternatingMap_apply_const (i.removeNth w)
    have hEval : DifferentiableAt ℝ (fun y => β y (i.removeNth w)) x := hb.differentiableAt
    rw [hsymm_single]
    have happ := congrArg (fun L => L (w i))
      (fderiv_const_smul hEval (((-1 : ℝ) ^ (i : ℕ)) : ℝ))
    have happ' :
        (fderiv ℝ (fun y => (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • β y (i.removeNth w)) x)
            (w i) =
          (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • (fderiv ℝ (fun y => β y (i.removeNth w)) x) (w i) := by
      convert happ using 1
    symm
    exact happ'

/-! ### Public theorem block C: exact periodic forms integrate to zero

The blueprint statement is
`integralPhaseCubeTopForm (extDeriv β) = 0`. `extDeriv β` has alternating
degree `Fin (2*q - 1 + 1)` while `PhaseTopForm q` expects `Fin (2*q)`;
these agree propositionally via `Nat.sub_add_cancel hq` (given `0 < q`,
so `1 ≤ 2*q`). We use `h ▸ extDeriv β` to transport along the equality.
-/

theorem integralPhaseCubeTopForm_extDeriv_eq_zero_of_periodic {q : ℕ}
    (hq : 0 < q)
    (β : PhaseOneLessTopForm q)
    (hβ_smooth : ContDiff ℝ 1 β)
    (hβ_periodic : IsZPhasePeriodicForm β) :
    integralPhaseCubeTopForm
      (Eq.mp (by dsimp [PhaseTopForm]; rw [Nat.sub_add_cancel]; omega) (extDeriv β)) = 0 := by
  have h2q : 1 ≤ 2 * q := by omega
  have hdeg : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel h2q
  let ω : PhaseTopForm q := Eq.mp (by simp [PhaseTopForm, hdeg]) (extDeriv β)
  let e : Fin (2 * q - 1 + 1) ≃ Fin (2 * q) := Equiv.cast (by simp [hdeg])
  suffices hmain : integralPhaseCubeTopForm ω = 0 by
    simpa [ω] using hmain
  let eL : PhaseSlice q ≃L[ℝ] (Fin (2 * q - 1 + 1) → ℝ) :=
    (phaseInterleavedLinearEquiv q).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e).symm
  let w : Fin (2 * q - 1 + 1) → PhaseSlice q := fun i => interleavedBasis q (e i)
  let f : Fin (2 * q - 1 + 1) → PhaseSlice q → ℂ := fun i x =>
    (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • β x (i.removeNth w)
  let DF : PhaseSlice q → ℂ := fun x =>
    ∑ i : Fin (2 * q - 1 + 1), (fderiv ℝ (f i) x) (eL.symm (Pi.single i 1))
  have he_ord : ∀ x y : PhaseSlice q, eL x ≤ eL y ↔ x ≤ y := by
    intro x y
    constructor
    · intro hxy
      apply (phaseInterleavedLinearEquiv_le_iff (x := x) (y := y)).1
      intro j
      have h' : eL x (e.symm j) ≤ eL y (e.symm j) := hxy (e.symm j)
      change (phaseInterleavedLinearEquiv q x) (e (e.symm j)) ≤
          (phaseInterleavedLinearEquiv q y) (e (e.symm j)) at h'
      simpa using h'
    · intro hxy i
      have h' : (phaseInterleavedLinearEquiv q x) (e i) ≤
          (phaseInterleavedLinearEquiv q y) (e i) :=
        (phaseInterleavedLinearEquiv_le_iff (x := x) (y := y)).2 hxy (e i)
      change eL x i ≤ eL y i
      simpa using h'
  have he_vol : MeasureTheory.MeasurePreserving eL volume volume := by
    have hperm : MeasureTheory.MeasurePreserving
        (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e).symm volume volume := by
      convert
        (MeasureTheory.volume_measurePreserving_piCongrLeft
          (fun _ : Fin (2 * q - 1 + 1) => ℝ) e.symm) using 1
      ext x i
      have h1 :
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e).symm x i =
            x (e i) := by
        change ((Equiv.piCongrLeft (fun _ : Fin (2 * q) => ℝ) e).symm x) i = x (e i)
        exact Equiv.piCongrLeft_symm_apply (P := fun _ : Fin (2 * q) => ℝ) e x i
      have h2 :
          (Equiv.piCongrLeft (fun _ : Fin (2 * q - 1 + 1) => ℝ) e.symm) x i = x (e i) := by
        simpa using
          (Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (2 * q - 1 + 1) => ℝ) e.symm x
            (e i))
      exact h1.trans h2.symm
    exact hperm.comp (phaseInterleavedLinearEquiv_measurePreserving q)
  have hzero : eL (0 : PhaseSlice q) = 0 := by
    ext i
    simp [eL, e, ContinuousLinearEquiv.piCongrLeft]
  have hone : eL (1 : PhaseSlice q) = 1 := by
    ext i
    change (phaseInterleavedLinearEquiv q (1 : PhaseSlice q)) (e i) = 1
    cases h : phaseInterleavedIndexInv q (e i) with
    | inl j =>
        have hi : e i = phaseInterleavedIndexMap q (Sum.inl j) := by
          calc
            e i = phaseInterleavedIndexMap q (phaseInterleavedIndexInv q (e i)) :=
              (phaseInterleavedIndex_right_inv q (e i)).symm
            _ = phaseInterleavedIndexMap q (Sum.inl j) := by simp [h]
        simp [hi, phaseInterleavedLinearEquiv_apply_inl]
    | inr j =>
        have hi : e i = phaseInterleavedIndexMap q (Sum.inr j) := by
          calc
            e i = phaseInterleavedIndexMap q (phaseInterleavedIndexInv q (e i)) :=
              (phaseInterleavedIndex_right_inv q (e i)).symm
            _ = phaseInterleavedIndexMap q (Sum.inr j) := by simp [h]
        simp [hi, phaseInterleavedLinearEquiv_apply_inr]
  have hsymm_single (i : Fin (2 * q - 1 + 1)) : eL.symm (Pi.single i (1 : ℝ)) = w i := by
    have hpi :
        (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e) (Pi.single i (1 : ℝ)) =
          Pi.single (e i) (1 : ℝ) := by
      ext j
      by_cases hji : j = e i
      · subst hji
        simp [ContinuousLinearEquiv.piCongrLeft]
      · have hne : e.symm j ≠ i := by
          intro hij
          apply hji
          simpa using congrArg e hij
        simpa [ContinuousLinearEquiv.piCongrLeft, Pi.single_apply, hne, hji] using
          (Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin (2 * q) => ℝ) (e := e)
            (f := Pi.single i (1 : ℝ)) (b := j))
    change (phaseInterleavedLinearEquiv q).symm
        ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (2 * q) => ℝ) e) (Pi.single i (1 : ℝ))) =
      interleavedBasis q (e i)
    rw [hpi]
    simpa using phaseInterleavedLinearEquiv_symm_piSingle (q := q) (e i)
  have hContDiffCoeff (i : Fin (2 * q - 1 + 1)) : ContDiff ℝ 1 (f i) := by
    let L : (PhaseSlice q [⋀^Fin (2 * q - 1)]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousAlternatingMap.apply ℝ (PhaseSlice q) ℂ (i.removeNth w)
    have hEval : ContDiff ℝ 1 (fun x => β x (i.removeNth w)) := by
      simpa [L] using L.contDiff.comp hβ_smooth
    change ContDiff ℝ 1 (fun x => (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • β x (i.removeNth w))
    exact hEval.const_smul (((-1 : ℝ) ^ (i : ℕ)) : ℝ)
  have hCoeff (x : PhaseSlice q) : topFormCoeff ω x = DF x := by
    have hβx : DifferentiableAt ℝ β x := hβ_smooth.differentiable one_ne_zero x
    rw [topFormCoeff]
    have hω : ω x (interleavedBasis q) = (extDeriv β x) w := by
      simpa [ω, e, w, hdeg] using cast_extDeriv_interleaved_eval (q := q) β x hdeg
    rw [hω]
    have hext :
        (extDeriv β x) w =
          ∑ i : Fin (2 * q - 1 + 1), (((-1 : ℝ) ^ (i : ℕ)) : ℝ) •
            fderiv ℝ (fun y => β y (i.removeNth w)) x (w i) := by
      simpa [w] using
        (extDeriv_apply_vectorField_of_pairwise_commute (ω := β) (x := x)
          (V := fun i _ => w i) hβx
          (fun i => differentiableAt_const (c := w i))
          (by
            intro i j hij
            simp [VectorField.lieBracket]))
    rw [hext]
    unfold DF f
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hb : HasFDerivAt (fun y => β y (i.removeNth w))
        ((fderiv ℝ β x).flipAlternating (i.removeNth w)) x := by
      have hbx : HasFDerivAt β (fderiv ℝ β x) x := hβx.hasFDerivAt
      simpa [w] using hbx.continuousAlternatingMap_apply_const (i.removeNth w)
    have hEval : DifferentiableAt ℝ (fun y => β y (i.removeNth w)) x := hb.differentiableAt
    rw [hsymm_single]
    have happ := congrArg (fun L => L (w i))
      (fderiv_const_smul hEval (((-1 : ℝ) ^ (i : ℕ)) : ℝ))
    have happ' :
        (fderiv ℝ (fun x ↦ (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • (β x) (i.removeNth w)) x) (w i) =
          (((-1 : ℝ) ^ (i : ℕ)) : ℝ) • (fderiv ℝ (fun y => β y (i.removeNth w)) x) (w i) := by
      convert happ using 1
    symm
    exact happ'
  have hDFcont : Continuous DF := by
    refine continuous_finset_sum _ ?_
    intro i hi
    let v := eL.symm (Pi.single i 1)
    have hpair : Continuous fun x : PhaseSlice q => (x, v) := by
      fun_prop
    simpa [DF, f, v] using ((hContDiffCoeff i).continuous_fderiv_apply one_ne_zero).comp hpair
  have hHi : MeasureTheory.IntegrableOn DF (Set.Icc (0 : PhaseSlice q) 1) := by
    exact hDFcont.continuousOn.integrableOn_compact isCompact_Icc
  have hmain := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv
    eL
    he_ord
    he_vol
    f
    (fun i x => fderiv ℝ (f i) x)
    (∅ : Set (PhaseSlice q))
    Set.countable_empty
    (0 : PhaseSlice q)
    1
    (by constructor <;> intro i <;> simp)
    (fun i => (hContDiffCoeff i).continuous.continuousOn)
    (fun x hx i => ((hContDiffCoeff i).differentiable one_ne_zero x).hasFDerivAt)
    DF
    (by intro x; rfl)
    hHi
  have hboundary :
      ∑ i : Fin (2 * q - 1 + 1),
        ((∫ x in Set.Icc ((eL (0 : PhaseSlice q)) ∘ i.succAbove)
              ((eL (1 : PhaseSlice q)) ∘ i.succAbove),
            f i (eL.symm (i.insertNth ((eL (1 : PhaseSlice q)) i) x))) -
          ∫ x in Set.Icc ((eL (0 : PhaseSlice q)) ∘ i.succAbove)
              ((eL (1 : PhaseSlice q)) ∘ i.succAbove),
            f i (eL.symm (i.insertNth ((eL (0 : PhaseSlice q)) i) x))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hfaces :
        (∫ x in Set.Icc ((eL (0 : PhaseSlice q)) ∘ i.succAbove)
            ((eL (1 : PhaseSlice q)) ∘ i.succAbove),
          f i (eL.symm (i.insertNth ((eL (1 : PhaseSlice q)) i) x))) =
        (∫ x in Set.Icc ((eL (0 : PhaseSlice q)) ∘ i.succAbove)
            ((eL (1 : PhaseSlice q)) ∘ i.succAbove),
          f i (eL.symm (i.insertNth ((eL (0 : PhaseSlice q)) i) x))) := by
      rw [hzero, hone]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc ?_
      intro x hx
      let xs : Fin (2 * q - 1) → ℝ := x
      let x1 : Fin (2 * q - 1 + 1) → ℝ := i.insertNth (1 : ℝ) xs
      let x0 : Fin (2 * q - 1 + 1) → ℝ := i.insertNth (0 : ℝ) xs
      change f i (eL.symm x1) = f i (eL.symm x0)
      have hins :
          eL.symm x1 = eL.symm x0 + w i := by
        have h1 :
            x1 = Pi.single i (1 : ℝ) + x0 := by
          ext j
          rcases eq_or_ne j i with rfl | hji
          · simp [x1, x0, Fin.insertNth_apply_same]
          · rcases Fin.exists_succAbove_eq hji with ⟨k, rfl⟩
            simp [x1, x0, Fin.insertNth_apply_succAbove]
        calc
          eL.symm x1 = eL.symm (Pi.single i (1 : ℝ) + x0) := by rw [h1]
          _ = eL.symm (Pi.single i (1 : ℝ)) + eL.symm x0 := by rw [map_add]
          _ = w i + eL.symm x0 := by rw [hsymm_single]
          _ = eL.symm x0 + w i := by rw [add_comm]
      cases h : phaseInterleavedIndexInv q (e i) with
      | inl j =>
          have hi : e i = phaseInterleavedIndexMap q (Sum.inl j) := by
            simpa [h] using (phaseInterleavedIndex_right_inv q (e i)).symm
          rw [show w i = interleavedBasis q (phaseInterleavedIndexMap q (Sum.inl j)) by
              simp [w, hi]] at hins
          have hshift :
              phaseShift (Pi.single j (1 : ℤ)) 0 (eL.symm x0) =
                eL.symm x0 +
                  interleavedBasis q (phaseInterleavedIndexMap q (Sum.inl j)) := by
            have hdiv : (2 * (j : ℕ)) / 2 = (j : ℕ) := by omega
            ext k
            · by_cases hk : k = j
              · subst hk
                simp [phaseShift, intVec, interleavedBasis, phaseInterleavedIndexMap, hdiv]
              · have hk' : (k : ℕ) ≠ j := fun hEq => hk (Fin.ext hEq)
                simp [phaseShift, intVec, interleavedBasis, phaseInterleavedIndexMap, hk, hk', hdiv]
            · simp [phaseShift, intVec, interleavedBasis, phaseInterleavedIndexMap]
          rw [← hshift] at hins
          rw [hins]
          unfold f
          simp [hβ_periodic (Pi.single j (1 : ℤ)) 0]
      | inr j =>
          have hi : e i = phaseInterleavedIndexMap q (Sum.inr j) := by
            simpa [h] using (phaseInterleavedIndex_right_inv q (e i)).symm
          rw [show w i = interleavedBasis q (phaseInterleavedIndexMap q (Sum.inr j)) by
              simp [w, hi]] at hins
          have hshift :
              phaseShift 0 (Pi.single j (1 : ℤ)) (eL.symm x0) =
                eL.symm x0 +
                  interleavedBasis q (phaseInterleavedIndexMap q (Sum.inr j)) := by
            have hdiv : (2 * (j : ℕ) + 1) / 2 = (j : ℕ) := by omega
            ext k
            · simp [phaseShift, intVec, interleavedBasis, phaseInterleavedIndexMap]
            · by_cases hk : k = j
              · subst hk
                simp [phaseShift, intVec, interleavedBasis, phaseInterleavedIndexMap, hdiv]
              · have hk' : (k : ℕ) ≠ j := fun hEq => hk (Fin.ext hEq)
                simp [phaseShift, intVec, interleavedBasis, phaseInterleavedIndexMap, hk, hk', hdiv]
          rw [← hshift] at hins
          rw [hins]
          unfold f
          simp [hβ_periodic 0 (Pi.single j (1 : ℤ))]
    exact sub_eq_zero.mpr hfaces
  have hcube : integralPhaseCubeTopForm ω = ∫ x in Set.Icc (0 : PhaseSlice q) 1, DF x := by
    rw [integralPhaseCubeTopForm, phaseCube_eq_Icc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc ?_
    intro x hx
    symm
    exact (hCoeff x).symm
  rw [hcube, hmain, hboundary]

/-! ### Definition block D: standard symplectic two-form -/

/-- The standard symplectic two-form `∑_j du_j ∧ dv_j` on `PhaseSlice q`
in interleaved coordinates.

In the `PhaseSlice q = RealCoord q × RealCoord q` convention, `du_j`
evaluates at a tangent vector `(x, y)` to its `j`-th time component `x j`,
and `dv_j` evaluates to `y j`. We realize `∑_j du_j ∧ dv_j` as the
alternatization of the continuous bilinear form

`B ((x₁, y₁), (x₂, y₂)) = ∑ j, (x₁ j) * (y₂ j)`.

The resulting alternating form is constant in the base point. -/
private noncomputable def stdSymplecticSeed (q : ℕ) :
    PhaseSlice q →ₗ[ℝ] PhaseSlice q →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ
    (fun x y => ∑ j, (((x.1 j) * (y.2 j) : ℝ) : ℂ))
    (by
      intro x y z
      simp [add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      change (∑ j, ((((c • x).1 j) * (y.2 j) : ℝ) : ℂ)) =
        c • ∑ j, ((((x.1 j) * (y.2 j) : ℝ) : ℂ))
      simp [smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by
      intro x y z
      simp [mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      change (∑ j, (((x.1 j) * ((c • y).2 j) : ℝ) : ℂ)) =
        c • ∑ j, ((((x.1 j) * (y.2 j) : ℝ) : ℂ))
      simp [smul_eq_mul, mul_left_comm, Finset.mul_sum])

private theorem stdSymplecticSeed_bound (q : ℕ) (x y : PhaseSlice q) :
    ‖stdSymplecticSeed q x y‖ ≤ (q : ℝ) * ‖x‖ * ‖y‖ := by
  have hcoord1 (j : Fin q) : ‖x.1 j‖ ≤ ‖x‖ :=
    (norm_le_pi_norm x.1 j).trans (norm_fst_le x)
  have hcoord2 (j : Fin q) : ‖y.2 j‖ ≤ ‖y‖ :=
    (norm_le_pi_norm y.2 j).trans (norm_snd_le y)
  have hterm (j : Fin q) :
      ‖(((x.1 j) * (y.2 j) : ℝ) : ℂ)‖ ≤ ‖x‖ * ‖y‖ := by
    calc
      ‖(((x.1 j) * (y.2 j) : ℝ) : ℂ)‖ = ‖x.1 j‖ * ‖y.2 j‖ := by
        rw [Complex.norm_real, norm_mul]
      _ ≤ ‖x‖ * ‖y‖ :=
        mul_le_mul (hcoord1 j) (hcoord2 j) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖stdSymplecticSeed q x y‖
        = ‖∑ j, (((x.1 j) * (y.2 j) : ℝ) : ℂ)‖ := rfl
    _ ≤ ∑ j, ‖(((x.1 j) * (y.2 j) : ℝ) : ℂ)‖ := by
          simpa using
            (norm_sum_le Finset.univ (fun j : Fin q => (((x.1 j) * (y.2 j) : ℝ) : ℂ)))
    _ ≤ ∑ _j : Fin q, ‖x‖ * ‖y‖ := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact hterm j
    _ = (q : ℝ) * (‖x‖ * ‖y‖) := by simp
    _ = (q : ℝ) * ‖x‖ * ‖y‖ := by ring

private noncomputable def stdSymplecticMultilinear (q : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => PhaseSlice q) ℂ := by
  let B : PhaseSlice q →L[ℝ] PhaseSlice q →L[ℝ] ℂ :=
    LinearMap.mkContinuous₂ (stdSymplecticSeed q) (q : ℝ)
      (stdSymplecticSeed_bound q)
  let curry1 :
      (PhaseSlice q →L[ℝ] ℂ) ≃L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 => PhaseSlice q) ℂ :=
    (continuousMultilinearCurryFin1 ℝ (PhaseSlice q) ℂ).symm
  let B1 : PhaseSlice q →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => PhaseSlice q) ℂ :=
    curry1.toContinuousLinearMap.comp B
  exact B1.uncurryLeft

noncomputable def stdSymplecticForm (q : ℕ) :
    PhaseSlice q → PhaseSlice q [⋀^Fin 2]→L[ℝ] ℂ :=
  fun _ => (stdSymplecticMultilinear q).alternatization

private theorem sum_perm_fin_two (f : Equiv.Perm (Fin 2) → ℂ) :
    (∑ σ, f σ) = f 1 + f (Equiv.swap 0 1) := by
  classical
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    fin_cases σ <;> simp
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    decide
  rw [huniv]
  simp [hne]

theorem stdSymplecticForm_apply {q : ℕ} (p : PhaseSlice q) (v : Fin 2 → PhaseSlice q) :
    stdSymplecticForm q p v =
      ∑ j, ((((v 0).1 j) * (v 1).2 j - (v 1).1 j * (v 0).2 j : ℝ) : ℂ) := by
  unfold stdSymplecticForm
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  rw [sum_perm_fin_two]
  simp [stdSymplecticMultilinear, stdSymplecticSeed, sub_eq_add_neg, Fin.tail, Function.comp_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]

private noncomputable def sumBasis (q : ℕ) : Fin q ⊕ Fin q → PhaseSlice q
  | Sum.inl j => (Pi.single j (1 : ℝ), 0)
  | Sum.inr j => (0, Pi.single j (1 : ℝ))

private theorem sumBasis_eq_interleavedBasis_comp (q : ℕ) :
    sumBasis q = interleavedBasis q ∘ phaseInterleavedIndexEquiv q := by
  funext s
  cases s with
  | inl j =>
      ext k
      · by_cases h : k = j
        · subst h
          simp [sumBasis, interleavedBasis, phaseInterleavedIndexEquiv,
            phaseInterleavedIndexMap]
        · have hval : ¬ ((k : ℕ) = (j : ℕ)) := fun hEq => h (Fin.ext hEq)
          simp [sumBasis, interleavedBasis, phaseInterleavedIndexEquiv,
            phaseInterleavedIndexMap, h, hval]
      · simp [sumBasis, interleavedBasis, phaseInterleavedIndexEquiv,
          phaseInterleavedIndexMap]
  | inr j =>
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      ext k
      · simp [sumBasis, interleavedBasis, phaseInterleavedIndexEquiv,
          phaseInterleavedIndexMap, hdiv]
      · by_cases h : k = j
        · subst h
          simp [sumBasis, interleavedBasis, phaseInterleavedIndexEquiv,
            phaseInterleavedIndexMap, hdiv]
        · have hval : ¬ ((k : ℕ) = (j : ℕ)) := fun hEq => h (Fin.ext hEq)
          simp [sumBasis, interleavedBasis, phaseInterleavedIndexEquiv,
            phaseInterleavedIndexMap, hdiv, h, hval]

private theorem stdSymplecticSeed_sumBasis_inl_inr_same (q : ℕ) (j : Fin q) :
    stdSymplecticSeed q (sumBasis q (Sum.inl j)) (sumBasis q (Sum.inr j)) = 1 := by
  classical
  simp only [stdSymplecticSeed, sumBasis, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem stdSymplecticSeed_sumBasis_inl_inr_ne {q : ℕ} {j k : Fin q} (hjk : j ≠ k) :
    stdSymplecticSeed q (sumBasis q (Sum.inl j)) (sumBasis q (Sum.inr k)) = 0 := by
  classical
  simp only [stdSymplecticSeed, sumBasis, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j]
  · simp [hjk]
  · intro x _ hx
    simp [hx]
  · simp

private theorem stdSymplecticSeed_sumBasis_inl_inl (q : ℕ) (j k : Fin q) :
    stdSymplecticSeed q (sumBasis q (Sum.inl j)) (sumBasis q (Sum.inl k)) = 0 := by
  simp [stdSymplecticSeed, sumBasis]

private theorem stdSymplecticSeed_sumBasis_inr_inr (q : ℕ) (j k : Fin q) :
    stdSymplecticSeed q (sumBasis q (Sum.inr j)) (sumBasis q (Sum.inr k)) = 0 := by
  simp [stdSymplecticSeed, sumBasis]

private theorem stdSymplecticSeed_sumBasis_inr_inl (q : ℕ) (j k : Fin q) :
    stdSymplecticSeed q (sumBasis q (Sum.inr j)) (sumBasis q (Sum.inl k)) = 0 := by
  simp [stdSymplecticSeed, sumBasis]

private noncomputable def altWedgeAlg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    E [⋀^Fin (m + n)]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap
    ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domDomCongr
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)))

private theorem altWedgeAlg_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (m + n) → E) :
    ‖altWedgeAlg a b v‖ ≤
      ((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℕ) : ℝ) *
        ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ := by
  classical
  rw [altWedgeAlg]
  rw [LinearMap.compAlternatingMap_apply]
  change
    ‖(LinearMap.mul' ℝ ℂ)
        (((↑(a.toAlternatingMap.domCoprod b.toAlternatingMap) :
              MultilinearMap ℝ (fun _ : Fin m ⊕ Fin n => E) (TensorProduct ℝ ℂ ℂ))
          (v ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)))))‖ ≤ _
  rw [AlternatingMap.domCoprod_coe]
  let t : Equiv.Perm.ModSumCongr (Fin m) (Fin n) → ℂ := fun σ =>
    (LinearMap.mul' ℝ ℂ)
      (AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ
        (v ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))))
  have ht :
      ‖(LinearMap.mul' ℝ ℂ)
          ((∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n),
              AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ)
            (v ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))))‖ =
        ‖∑ σ, t σ‖ := by
    simp [t]
  rw [ht]
  have hsum : ‖∑ σ, t σ‖ ≤ ∑ σ, ‖t σ‖ := by
    simpa [t] using (norm_sum_le Finset.univ t)
  let C : ℝ := ‖a‖ * ‖b‖ * ∏ i, ‖v i‖
  have hterm : ∀ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n), ‖t σ‖ ≤ C := by
    intro σ
    induction σ using Quotient.inductionOn' with
    | h σ =>
        dsimp [t, C]
        have hs_int : |(Equiv.Perm.sign σ : ℤ)| = 1 := Equiv.Perm.sign_abs σ
        have hs_real : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          exact_mod_cast hs_int
        have hsummand :
            ‖(LinearMap.mul' ℝ ℂ)
                ((AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap
                    (Quotient.mk'' σ))
                  (v ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))))‖ ≤
              ‖a.toAlternatingMap (fun i => v (finSumFinEquiv (σ (Sum.inl i))))‖ *
                ‖b.toAlternatingMap (fun i => v (finSumFinEquiv (σ (Sum.inr i))))‖ := by
          simp [AlternatingMap.domCoprod.summand]
        refine hsummand.trans ?_
        calc
          ‖a.toAlternatingMap (fun i => v (finSumFinEquiv (σ (Sum.inl i))))‖ *
              ‖b.toAlternatingMap (fun i => v (finSumFinEquiv (σ (Sum.inr i))))‖ ≤
            (‖a‖ * ∏ i : Fin m, ‖v (finSumFinEquiv (σ (Sum.inl i)))‖) *
              (‖b‖ * ∏ i : Fin n, ‖v (finSumFinEquiv (σ (Sum.inr i)))‖) := by
                gcongr
                · exact ContinuousAlternatingMap.le_opNorm a _
                · exact ContinuousAlternatingMap.le_opNorm b _
          _ = C := by
              dsimp [C]
              have hprod :
                  (∏ i : Fin m, ‖v (finSumFinEquiv (σ (Sum.inl i)))‖) *
                    (∏ i : Fin n, ‖v (finSumFinEquiv (σ (Sum.inr i)))‖) =
                    ∏ i, ‖v i‖ := by
                rw [← Fintype.prod_sum_type
                  (fun s : Fin m ⊕ Fin n => ‖v (finSumFinEquiv (σ s))‖)]
                refine (Fintype.prod_equiv (σ.trans finSumFinEquiv)
                  (fun s : Fin m ⊕ Fin n => ‖v (finSumFinEquiv (σ s))‖)
                  (fun i : Fin (m + n) => ‖v i‖) ?_)
                intro s
                simp
              calc
                (‖a‖ * ∏ i : Fin m, ‖v (finSumFinEquiv (σ (Sum.inl i)))‖) *
                    (‖b‖ * ∏ i : Fin n, ‖v (finSumFinEquiv (σ (Sum.inr i)))‖) =
                    ‖a‖ * ‖b‖ *
                      ((∏ i : Fin m, ‖v (finSumFinEquiv (σ (Sum.inl i)))‖) *
                        (∏ i : Fin n, ‖v (finSumFinEquiv (σ (Sum.inr i)))‖)) := by
                          ring
                _ = ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ := by rw [hprod]
  have hsum' : ∑ σ, ‖t σ‖ ≤ ∑ _σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n), C := by
    exact Finset.sum_le_sum (fun σ _ => hterm σ)
  calc
    ‖∑ σ, t σ‖ ≤ ∑ σ, ‖t σ‖ := hsum
    _ ≤ ∑ _σ : Equiv.Perm.ModSumCongr (Fin m) (Fin n), C := hsum'
    _ = ((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℕ) : ℝ) * C := by
          simp [C]
    _ =
        ((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℕ) : ℝ) *
          ‖a‖ * ‖b‖ * ∏ i, ‖v i‖ := by
            dsimp [C]
            ring

private noncomputable def altWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    E [⋀^Fin (m + n)]→L[ℝ] ℂ :=
  (altWedgeAlg a b).mkContinuous
    (((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℕ) : ℝ) * ‖a‖ * ‖b‖)
    (altWedgeAlg_bound a b)

@[simp] private theorem altWedge_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (m + n) → E) :
    altWedge a b v = altWedgeAlg a b v := rfl

/-- Public wrapper for the wedge of two complex-valued alternating forms. -/
noncomputable def formWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    E [⋀^Fin (m + n)]→L[ℝ] ℂ :=
  altWedge a b

@[simp] theorem formWedge_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (m + n) → E) :
    formWedge a b v = altWedgeAlg a b v := rfl

noncomputable def oneFormToCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 1]→L[ℝ] ℂ) : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℂ) (ι := Fin 1) (0 : Fin 1)).symm a

@[simp] theorem oneFormToCLM_ofSubsingleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) :
    oneFormToCLM
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) L) = L := by
  simp [oneFormToCLM]

private def finAssocZero (n : ℕ) : Fin (n + 1) ≃ Fin (1 + n) where
  toFun x := ⟨x.1, by omega⟩
  invFun x := ⟨x.1, by omega⟩
  left_inv x := by
    ext
    rfl
  right_inv x := by
    ext
    rfl

private def finAssocSucc (n : ℕ) : Fin ((n + 1) + 1) ≃ Fin (1 + n + 1) where
  toFun x := ⟨x.1, by omega⟩
  invFun x := ⟨x.1, by omega⟩
  left_inv x := by
    ext
    rfl
  right_inv x := by
    ext
    rfl

private theorem finAssocSucc_succAbove {n : ℕ}
    (i : Fin ((n + 1) + 1)) (j : Fin (n + 1)) :
    finAssocSucc n (i.succAbove j) = (finAssocSucc n i).succAbove (finAssocZero n j) := by
  apply Fin.ext
  by_cases h : j.castSucc < i
  · have hval : (j : ℕ) < i := by
      simpa using h
    simp [Fin.succAbove, h, hval, finAssocZero, finAssocSucc]
  · have hval : ¬ (j : ℕ) < i := by
      simpa using h
    simp [Fin.succAbove, h, hval, finAssocZero, finAssocSucc]

private theorem finAssocSucc_removeNth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (i : Fin ((n + 1) + 1)) (v : Fin (1 + n + 1) → E) :
    (fun j : Fin (n + 1) => i.removeNth (fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)) j) =
      fun j : Fin (n + 1) => (finAssocSucc n i).removeNth v (finAssocZero n j) := by
  funext j
  rw [Fin.removeNth_apply, Fin.removeNth_apply]
  rw [finAssocSucc_succAbove]

theorem cast_form_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n = m) (ω : E [⋀^Fin n]→L[ℝ] ℂ) (v : Fin m → E) :
    (Eq.mp (show E [⋀^Fin n]→L[ℝ] ℂ = E [⋀^Fin m]→L[ℝ] ℂ by cases h; rfl) ω) v =
      ω (fun i : Fin n => v (Fin.cast h i)) := by
  cases h
  rfl

theorem cast_form_fun_apply {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n = m) (ω : X → E [⋀^Fin n]→L[ℝ] ℂ) (x : X) :
    (cast (by cases h; rfl :
      (X → E [⋀^Fin n]→L[ℝ] ℂ) = (X → E [⋀^Fin m]→L[ℝ] ℂ)) ω) x =
      cast (by cases h; rfl : E [⋀^Fin n]→L[ℝ] ℂ = E [⋀^Fin m]→L[ℝ] ℂ) (ω x) := by
  cases h
  rfl

private noncomputable def oneFinEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  (finSumFinEquiv : Fin 1 ⊕ Fin n ≃ Fin (1 + n)).trans
    (Fin.castOrderIso (Nat.add_comm 1 n)).toEquiv

private noncomputable def oneLeftPerm (n : ℕ) (p : Fin (n + 1)) :
    Equiv.Perm (Fin 1 ⊕ Fin n) :=
  (oneFinEquiv n).trans p.cycleRange.symm |>.trans (oneFinEquiv n).symm

private theorem oneLeftPerm_apply_inl_zero (n : ℕ) (p : Fin (n + 1)) :
    oneLeftPerm n p (Sum.inl (0 : Fin 1)) = (oneFinEquiv n).symm p := by
  change (oneFinEquiv n).symm (p.cycleRange.symm (0 : Fin (n + 1))) = (oneFinEquiv n).symm p
  exact congrArg (oneFinEquiv n).symm (Fin.cycleRange_symm_zero p)

private theorem oneLeftPerm_sign (n : ℕ) (p : Fin (n + 1)) :
    Equiv.Perm.sign (oneLeftPerm n p) = ((-1 : ℤˣ) ^ (p : ℕ)) := by
  have hs : Equiv.Perm.sign (oneLeftPerm n p) = Equiv.Perm.sign p.cycleRange.symm := by
    unfold oneLeftPerm
    exact Equiv.Perm.sign_trans_trans_symm p.cycleRange.symm (oneFinEquiv n)
  rw [hs, Equiv.Perm.sign_symm]
  exact Fin.sign_cycleRange p

private noncomputable def modSumCongrOneToFin (n : ℕ) :
    Equiv.Perm.ModSumCongr (Fin 1) (Fin n) → Fin (n + 1) :=
  fun σq =>
    Quotient.liftOn' σq
      (fun σ => (oneFinEquiv n) (σ (Sum.inl (0 : Fin 1))))
    (by
      intro σ₁ σ₂ h
      rw [QuotientGroup.leftRel_apply] at h
      rcases h with ⟨⟨σl, σr⟩, hσ⟩
      have hfix : (σ₁⁻¹ * σ₂) (Sum.inl (0 : Fin 1)) = Sum.inl (0 : Fin 1) := by
        have hs0 : σl (0 : Fin 1) = 0 := Subsingleton.elim _ _
        simpa [hs0] using (congrArg (fun τ => τ (Sum.inl (0 : Fin 1))) hσ).symm
      have heq : σ₁ (Sum.inl (0 : Fin 1)) = σ₂ (Sum.inl (0 : Fin 1)) := by
        calc
          σ₁ (Sum.inl (0 : Fin 1)) =
              σ₁ ((σ₁⁻¹ * σ₂) (Sum.inl (0 : Fin 1))) := by rw [hfix]
          _ = σ₂ (Sum.inl (0 : Fin 1)) := by simp
      exact congrArg (oneFinEquiv n) heq)

private noncomputable def modSumCongrOneEquivFin (n : ℕ) :
    Equiv.Perm.ModSumCongr (Fin 1) (Fin n) ≃ Fin (n + 1) where
  toFun := modSumCongrOneToFin n
  invFun := fun p => Quotient.mk'' (oneLeftPerm n p)
  left_inv := by
    intro σq
    induction σq using Quotient.inductionOn' with
    | h σ =>
        change Quotient.mk'' (oneLeftPerm n
          ((oneFinEquiv n) (σ (Sum.inl 0)))) =
            Quotient.mk'' σ
        symm
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
        intro x hx
        rcases hx with ⟨a, rfl⟩
        have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
        subst ha
        refine ⟨0, ?_⟩
        change Sum.inl (0 : Fin 1) =
          (σ⁻¹ * oneLeftPerm n
            ((oneFinEquiv n) (σ (Sum.inl (0 : Fin 1)))))
            (Sum.inl (0 : Fin 1))
        calc
          Sum.inl (0 : Fin 1) = σ⁻¹ (σ (Sum.inl (0 : Fin 1))) := by simp
          _ = σ⁻¹ (oneLeftPerm n
                ((oneFinEquiv n) (σ (Sum.inl (0 : Fin 1))))
                (Sum.inl (0 : Fin 1))) := by
                  rw [oneLeftPerm_apply_inl_zero]
                  simp
          _ =
              (σ⁻¹ * oneLeftPerm n
                ((oneFinEquiv n) (σ (Sum.inl (0 : Fin 1)))))
                (Sum.inl (0 : Fin 1)) := by
                  simp
  right_inv := by
    intro p
    change (oneFinEquiv n) (oneLeftPerm n p (Sum.inl (0 : Fin 1))) = p
    rw [oneLeftPerm_apply_inl_zero]
    simp

private theorem altWedge_one_left_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 1) → E) :
    altWedgeAlg a b (fun j : Fin (1 + n) => v (Fin.cast (Nat.add_comm 1 n) j)) =
      ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * a (fun _ => v i) * b (i.removeNth v) := by
  unfold altWedgeAlg
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  change
    (LinearMap.mul' ℝ ℂ) ((a.toAlternatingMap.domCoprod b.toAlternatingMap) (v ∘ oneFinEquiv n)) =
      _
  have hcoe := congrArg
    (fun M : MultilinearMap ℝ (fun _ : Fin 1 ⊕ Fin n => E) _ =>
      (LinearMap.mul' ℝ ℂ) (M (v ∘ oneFinEquiv n)))
    (AlternatingMap.domCoprod_coe a.toAlternatingMap b.toAlternatingMap)
  calc
    (LinearMap.mul' ℝ ℂ) ((a.toAlternatingMap.domCoprod b.toAlternatingMap) (v ∘ oneFinEquiv n))
      = (LinearMap.mul' ℝ ℂ)
          ((∑ σ, AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ)
            (v ∘ oneFinEquiv n)) := by
              exact hcoe
    _ = _ := by
      simp only [MultilinearMap.sum_apply]
      rw [_root_.map_sum]
      let e' : Equiv.Perm.ModSumCongr (Fin 1) (Fin n) ≃ Fin (n + 1) := modSumCongrOneEquivFin n
      refine Fintype.sum_equiv e'
        (fun σ =>
          (LinearMap.mul' ℝ ℂ)
            ((AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ)
              (v ∘ oneFinEquiv n)))
        (fun i => (-1 : ℂ) ^ (i : ℕ) * a (fun _ => v i) * b (i.removeNth v)) ?_
      intro σ
      change (LinearMap.mul' ℝ ℂ)
          ((AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ)
            (v ∘ oneFinEquiv n)) =
        ((-1 : ℂ) ^ ((e' σ : Fin (n + 1)) : ℕ) * a (fun _ => v (e' σ)) * b ((e' σ).removeNth v))
      let i : Fin (n + 1) := e' σ
      have hσ : σ = Quotient.mk'' (oneLeftPerm n i) := by
        symm
        exact e'.left_inv σ
      rw [hσ]
      have hi : e' (Quotient.mk'' (oneLeftPerm n i)) = i := by
        exact e'.right_inv i
      rw [hi, AlternatingMap.domCoprod.summand_mk'']
      have ha :
          (a fun i₁ => v ((oneFinEquiv n) ((oneLeftPerm n i) (Sum.inl i₁)))) =
            a (fun _ => v i) := by
        congr
        funext i₁
        have hi₁ : i₁ = 0 := Subsingleton.elim _ _
        subst hi₁
        rw [show (oneFinEquiv n) (oneLeftPerm n i (Sum.inl (0 : Fin 1))) = i by
          rw [oneLeftPerm_apply_inl_zero]
          simp]
      have hb :
          (b fun i₂ => v ((oneFinEquiv n) ((oneLeftPerm n i) (Sum.inr i₂)))) =
            b (i.removeNth v) := by
        congr
        funext i₂
        simp [Fin.removeNth_apply, oneLeftPerm, oneFinEquiv, Fin.cycleRange_symm_succ]
      have hcast : (((((-1 : ℤˣ) ^ (i : ℕ) : ℤˣ) : ℤ) : ℂ)) = (-1 : ℂ) ^ (i : ℕ) := by
        change ((((-1 : ℤ) ^ (i : ℕ)) : ℤ) : ℂ) = (-1 : ℂ) ^ (i : ℕ)
        simp
      simpa [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply] using
        show Equiv.Perm.sign (oneLeftPerm n i) •
            ((a fun i₁ => v ((oneFinEquiv n) ((oneLeftPerm n i) (Sum.inl i₁)))) *
              b fun i₂ => v ((oneFinEquiv n) ((oneLeftPerm n i) (Sum.inr i₂)))) =
            ((-1 : ℂ) ^ (i : ℕ) * a (fun _ => v i)) * b (i.removeNth v) by
          rw [ha, hb, Units.smul_def, oneLeftPerm_sign, zsmul_eq_mul', hcast]
          ring

theorem formWedge_one_left_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 1) → E) :
    formWedge (m := 1) (n := n) a b (fun j : Fin (1 + n) => v (Fin.cast (Nat.add_comm 1 n) j)) =
      ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * a (fun _ => v i) * b (i.removeNth v) := by
  simpa [formWedge_apply] using altWedge_one_left_apply (a := a) (b := b) v

theorem alternatizeUncurryFin_smulRight_oneForm_eq_formWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        (ContinuousLinearMap.smulRight (oneFormToCLM a) b) =
      Eq.mp (by simp [Nat.add_comm]) (formWedge a b) := by
  ext v
  have h : 1 + n = n + 1 := by omega
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [cast_form_apply (h := h)]
  rw [formWedge_one_left_apply]
  simp only [Int.reduceNeg, ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : (oneFormToCLM a) (v i) = a (fun _ => v i) := by
    simp [oneFormToCLM]
  rw [hi']
  ring

private noncomputable def oneFormToCLMCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ :=
  (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (ι := Fin 1)
    (0 : Fin 1)).symm : (E [⋀^Fin 1]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] E →L[ℝ] ℂ) :
      (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ)

private noncomputable def smulRightOneFormConstCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ := by
  let Tlin : (E [⋀^Fin 1]→L[ℝ] ℂ) →ₗ[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ :=
    { toFun := fun a => ContinuousLinearMap.smulRight (oneFormToCLMCLM a) b
      map_add' := by
        intro a₁ a₂
        ext x v
        simp [oneFormToCLMCLM, add_mul]
      map_smul' := by
        intro r a
        ext x v
        simp [oneFormToCLMCLM] }
  exact
    (LinearMap.mkContinuous Tlin ‖b‖ (by
      intro a
      refine ContinuousLinearMap.opNorm_le_bound (Tlin a)
        (show 0 ≤ ‖b‖ * ‖a‖ by positivity) ?_
      intro x
      calc
        ‖Tlin a x‖ = ‖(oneFormToCLMCLM a) x • b‖ := by rfl
        _ = ‖(oneFormToCLMCLM a) x‖ * ‖b‖ := by
          simpa using norm_smul ((oneFormToCLMCLM a) x) b
        _ ≤ (‖oneFormToCLMCLM a‖ * ‖x‖) * ‖b‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (oneFormToCLMCLM a) x
        _ ≤ ((‖oneFormToCLMCLM (E := E)‖ * ‖a‖) * ‖x‖) * ‖b‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (oneFormToCLMCLM (E := E)) a
        _ ≤ ((1 * ‖a‖) * ‖x‖) * ‖b‖ := by
          gcongr
          simpa [oneFormToCLMCLM] using
            (LinearIsometry.norm_toContinuousLinearMap_le
              (((ContinuousAlternatingMap.ofSubsingletonLIE
                (𝕜 := ℝ) (E := E) (F := ℂ) (ι := Fin 1) (0 : Fin 1)).symm.toLinearIsometry)))
        _ = (‖b‖ * ‖a‖) * ‖x‖ := by
          ring) : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ)

@[simp] private theorem smulRightOneFormConstCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : E [⋀^Fin n]→L[ℝ] ℂ) (a : E [⋀^Fin 1]→L[ℝ] ℂ) :
    smulRightOneFormConstCLM b a = ContinuousLinearMap.smulRight (oneFormToCLM a) b := by
  ext x v
  simp [smulRightOneFormConstCLM, oneFormToCLMCLM, oneFormToCLM]

private theorem
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_smulRightOneFormConstCLM_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 2) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          ((smulRightOneFormConstCLM (E := E) (n := n) b).comp u)) v =
      ∑ (i : Fin (n + 1)), ∑ j ≥ i,
        (-1 : ℤ) ^ (i + j : ℕ) •
          (((u (v i.castSucc)) (fun _ ↦ v j.succ) - (u (v j.succ)) (fun _ ↦ v i.castSucc)) *
            b (j.removeNth <| i.castSucc.removeNth v)) := by
  simpa [smulRightOneFormConstCLM_apply, oneFormToCLM, sub_mul] using
    (ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply
      (𝕜 := ℝ) (E := E) (F := ℂ)
      ((smulRightOneFormConstCLM (E := E) (n := n) b).comp u) v)

private theorem
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_smulRightOneFormConstCLM_curryLeft_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 2]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 2) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          ((smulRightOneFormConstCLM (E := E) (n := n) b).comp a.curryLeft)) v =
      (2 : ℂ) *
        ∑ (i : Fin (n + 1)), ∑ j ≥ i,
          (-1 : ℂ) ^ (i + j : ℕ) *
            a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
              b (j.removeNth <| i.castSucc.removeNth v) := by
  rw [alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_smulRightOneFormConstCLM_apply
    (u := a.curryLeft) (b := b) (v := v)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hswap :
      a (Matrix.vecCons (v j.succ) fun _ => v i.castSucc) =
        -a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) := by
    have hswapFun :
        (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) ∘ Equiv.swap (0 : Fin 2) 1 =
          Matrix.vecCons (v j.succ) fun _ => v i.castSucc := by
      funext t
      fin_cases t <;> simp [Matrix.vecCons, Equiv.swap, Equiv.swapCore]
    rw [← hswapFun]
    simpa using
      (a.toAlternatingMap.map_swap
        (v := Matrix.vecCons (v i.castSucc) fun _ => v j.succ)
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) (hij := by decide))
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, hswap]
  simp [add_mul]
  ring

private theorem residual_sum_cast_formWedge_eq_nested_alternatize
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 2) → E) :
    ∑ x : Fin (n + 2), (-1 : ℤ) ^ (x : ℕ) •
      ((Eq.mp
          (show E [⋀^Fin (1 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 1)]→L[ℝ] ℂ by
            simp [Nat.add_comm])
          (formWedge (u (v x)) b)) (x.removeNth v)) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          ((smulRightOneFormConstCLM (E := E) (n := n) b).comp u)) v := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := congrArg
      (fun ω : E [⋀^Fin (n + 1)]→L[ℝ] ℂ => ω (i.removeNth v))
      (alternatizeUncurryFin_smulRight_oneForm_eq_formWedge (a := u (v i)) (b := b))
  simpa using hi'.symm

private theorem residual_sum_cast_formWedge_eq_double_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 2) → E) :
    ∑ x : Fin (n + 2), (-1 : ℤ) ^ (x : ℕ) •
      ((Eq.mp
          (show E [⋀^Fin (1 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 1)]→L[ℝ] ℂ by
            simp [Nat.add_comm])
          (formWedge (u (v x)) b)) (x.removeNth v)) =
      ∑ (i : Fin (n + 1)), ∑ j ≥ i,
        (-1 : ℤ) ^ (i + j : ℕ) •
          (((u (v i.castSucc)) (fun _ ↦ v j.succ) - (u (v j.succ)) (fun _ ↦ v i.castSucc)) *
            b (j.removeNth <| i.castSucc.removeNth v)) := by
  rw [residual_sum_cast_formWedge_eq_nested_alternatize (u := u) (b := b) (v := v)]
  simpa using
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_smulRightOneFormConstCLM_apply
      (u := u) (b := b) (v := v)

private theorem theorem_local_sum_eq_residual_sum_cast_formWedge_assoc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (1 + n + 1) → E) :
    ∑ x : Fin (1 + n + 1), (-1 : ℤ) ^ (x : ℕ) • altWedgeAlg (u (v x)) b (x.removeNth v) =
      ∑ x : Fin ((n + 1) + 1), (-1 : ℤ) ^ (x : ℕ) •
        ((Eq.mp
            (show E [⋀^Fin (1 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 1)]→L[ℝ] ℂ by
              simp [Nat.add_comm])
            (formWedge (u ((fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)) x)) b))
          (x.removeNth (fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)))) := by
  symm
  refine Fintype.sum_equiv (finAssocSucc n)
    (fun x : Fin ((n + 1) + 1) =>
      (-1 : ℤ) ^ (x : ℕ) •
        ((Eq.mp
            (show E [⋀^Fin (1 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 1)]→L[ℝ] ℂ by
              simp [Nat.add_comm])
            (formWedge (u ((fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)) x)) b))
          (x.removeNth (fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)))) )
    (fun i : Fin (1 + n + 1) =>
      (-1 : ℤ) ^ (i : ℕ) • altWedgeAlg (u (v i)) b (i.removeNth v))
    ?_
  intro x
  change
    (-1 : ℤ) ^ (x : ℕ) •
      ((Eq.mp
          (show E [⋀^Fin (1 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 1)]→L[ℝ] ℂ by
            simp [Nat.add_comm])
          (formWedge (u ((fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)) x)) b))
        (x.removeNth (fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k)))) =
      (-1 : ℤ) ^ ((finAssocSucc n x : Fin (1 + n + 1)) : ℕ) •
        altWedgeAlg (u (v (finAssocSucc n x))) b ((finAssocSucc n x).removeNth v)
  rw [cast_form_apply (h := by simp [Nat.add_comm])]
  rw [formWedge_apply]
  have harg :
        (fun i : Fin (1 + n) =>
          x.removeNth (fun k : Fin ((n + 1) + 1) => v (finAssocSucc n k))
            (Fin.cast (by simp [Nat.add_comm]) i)) =
          fun i : Fin (1 + n) => (finAssocSucc n x).removeNth v i := by
    funext i
    have hremove := congrArg
      (fun f : Fin (n + 1) → E => f (Fin.cast (by simp [Nat.add_comm]) i))
      (finAssocSucc_removeNth (E := E) (n := n) (i := x) (v := v))
    simpa [finAssocZero] using hremove
  rw [harg]
  simp [finAssocSucc]

private theorem alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_lhs_eq_double_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (1 + n + 1) → E) :
    ∑ x : Fin (1 + n + 1),
      (-1 : ℤ) ^ (x : ℕ) • (altWedgeAlg (u (v x)) b) (x.removeNth v) =
      let v' : Fin ((n + 1) + 1) → E := fun i => v (finAssocSucc n i)
      ∑ (i : Fin (n + 1)), ∑ j ≥ i,
        (-1 : ℤ) ^ (i + j : ℕ) •
          (((u (v' i.castSucc)) (fun _ ↦ v' j.succ) - (u (v' j.succ)) (fun _ ↦ v' i.castSucc)) *
            b (j.removeNth <| i.castSucc.removeNth v')) := by
  rw [theorem_local_sum_eq_residual_sum_cast_formWedge_assoc (u := u) (b := b) (v := v)]
  let v' : Fin ((n + 1) + 1) → E := fun i => v (finAssocSucc n i)
  simpa [v'] using residual_sum_cast_formWedge_eq_double_sum (u := u) (b := b) (v := v')


@[simp] theorem formWedge_compContinuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} (L : E →L[ℝ] F) (a : F [⋀^Fin m]→L[ℝ] ℂ) (b : F [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) =
      (formWedge a b).compContinuousLinearMap L := by
  ext v
  suffices h :
      (altWedgeAlg (a.compContinuousLinearMap L) (b.compContinuousLinearMap L)) v =
        (altWedgeAlg a b) (⇑L ∘ v) by
    simpa only [formWedge_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply] using h
  simp only [altWedgeAlg, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, MultilinearMap.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ hσ
  induction σ using Quotient.inductionOn' with
  | h σ =>
      simp [AlternatingMap.domCoprod.summand_mk'',
        ContinuousAlternatingMap.compContinuousLinearMap_apply, MultilinearMap.domDomCongr_apply,
        MultilinearMap.domCoprod_apply, Function.comp]
      rfl

private theorem domCoprod_add_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a₁ a₂ : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    (a₁.toAlternatingMap + a₂.toAlternatingMap).domCoprod b.toAlternatingMap =
      a₁.toAlternatingMap.domCoprod b.toAlternatingMap +
        a₂.toAlternatingMap.domCoprod b.toAlternatingMap := by
  rw [← AlternatingMap.domCoprod'_apply, ← AlternatingMap.domCoprod'_apply,
    ← AlternatingMap.domCoprod'_apply]
  rw [TensorProduct.add_tmul, LinearMap.map_add]

private theorem domCoprod_smul_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (c : ℝ) (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    (c • a.toAlternatingMap).domCoprod b.toAlternatingMap =
      c • (a.toAlternatingMap.domCoprod b.toAlternatingMap) := by
  rw [← AlternatingMap.domCoprod'_apply, ← AlternatingMap.domCoprod'_apply]
  rw [← TensorProduct.smul_tmul', LinearMap.map_smul]

private theorem domCoprod_add_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b₁ b₂ : E [⋀^Fin n]→L[ℝ] ℂ) :
    a.toAlternatingMap.domCoprod (b₁.toAlternatingMap + b₂.toAlternatingMap) =
      a.toAlternatingMap.domCoprod b₁.toAlternatingMap +
        a.toAlternatingMap.domCoprod b₂.toAlternatingMap := by
  rw [← AlternatingMap.domCoprod'_apply, ← AlternatingMap.domCoprod'_apply,
    ← AlternatingMap.domCoprod'_apply]
  rw [TensorProduct.tmul_add, LinearMap.map_add]

private theorem domCoprod_smul_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (c : ℝ) (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    a.toAlternatingMap.domCoprod (c • b.toAlternatingMap) =
      c • (a.toAlternatingMap.domCoprod b.toAlternatingMap) := by
  rw [← AlternatingMap.domCoprod'_apply, ← AlternatingMap.domCoprod'_apply]
  rw [TensorProduct.tmul_smul, LinearMap.map_smul]

theorem formWedge_add_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a₁ a₂ : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge (a₁ + a₂) b = formWedge a₁ b + formWedge a₂ b := by
  ext v
  simp [formWedge, altWedgeAlg, domCoprod_add_left]

theorem formWedge_smul_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (c : ℝ) (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge (c • a) b = c • formWedge a b := by
  ext v
  simp [formWedge, altWedgeAlg, domCoprod_smul_left]

theorem formWedge_add_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b₁ b₂ : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge a (b₁ + b₂) = formWedge a b₁ + formWedge a b₂ := by
  ext v
  simp [formWedge, altWedgeAlg, domCoprod_add_right]

theorem formWedge_smul_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (c : ℝ) (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge a (c • b) = c • formWedge a b := by
  ext v
  simp [formWedge, altWedgeAlg, domCoprod_smul_right]

theorem norm_formWedge_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    ‖formWedge a b‖ ≤
      ((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℕ) : ℝ) * ‖a‖ * ‖b‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  simpa [formWedge] using altWedgeAlg_bound a b v

theorem isBoundedBilinearMap_formWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p :
        (E [⋀^Fin m]→L[ℝ] ℂ) × (E [⋀^Fin n]→L[ℝ] ℂ) => formWedge p.1 p.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ b
    exact formWedge_add_left a₁ a₂ b
  · intro c a b
    exact formWedge_smul_left c a b
  · intro a b₁ b₂
    exact formWedge_add_right a b₁ b₂
  · intro c a b
    exact formWedge_smul_right c a b
  · refine ⟨((Fintype.card (Equiv.Perm.ModSumCongr (Fin m) (Fin n)) : ℕ) : ℝ), by positivity, ?_⟩
    intro a b
    simpa [mul_assoc] using norm_formWedge_le a b

noncomputable def formWedgeCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ} :
    (E [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ) →L[ℝ] E [⋀^Fin (m + n)]→L[ℝ] ℂ :=
  IsBoundedBilinearMap.toContinuousLinearMap isBoundedBilinearMap_formWedge

@[simp] theorem formWedgeCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (a : E [⋀^Fin m]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedgeCLM a b = formWedge a b := rfl


theorem alternatizeUncurryFin_cast {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n = m) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (Eq.mp (show (E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) = (E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℂ) by
        cases h
        rfl) u) =
    Eq.mp (show (E [⋀^Fin (n + 1)]→L[ℝ] ℂ) = (E [⋀^Fin (m + 1)]→L[ℝ] ℂ) by
      cases h
      rfl) (ContinuousAlternatingMap.alternatizeUncurryFin u) := by
  ext v
  cases h
  rfl


private noncomputable def alternatizeUncurryFinRaw₂ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) : MultilinearMap ℝ (fun _ : Fin 2 => E) ℂ :=
  LinearMap.uncurryMid 0
    (AlternatingMap.toMultilinearMapLM ∘ₗ ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ u)

private theorem alternatizeUncurryFinRaw₂_alternatization_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) :
  (alternatizeUncurryFinRaw₂ u).alternatization =
      (ContinuousAlternatingMap.alternatizeUncurryFin u).toAlternatingMap := by
  ext v
  suffices h :
      ∑ x, Equiv.Perm.sign x • (u (v (x 0))) (Fin.tail fun i ↦ v (x i)) =
        (u (v 0)) (Fin.tail v) + -(u (v 1)) (Fin.removeNth 1 v) by
    simpa [alternatizeUncurryFinRaw₂, MultilinearMap.alternatization,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply] using h
  rw [sum_perm_fin_two]
  have htail : Fin.tail (fun i => v ((Equiv.swap 0 1) i)) = Fin.removeNth 1 v := by
    funext i
    fin_cases i
    simp [Fin.tail, Fin.removeNth_apply, Fin.succAbove]
  rw [htail]
  simp

private theorem alternatizeUncurryFin_apply_fin_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 2 → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin u v =
      (u (v 0)) (fun _ => v 1) - (u (v 1)) (fun _ => v 0) := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have htail : Fin.tail v = (fun _ => v 1) := by
    funext i
    fin_cases i
    rfl
  have hremove : Fin.removeNth 1 v = (fun _ => v 0) := by
    funext i
    fin_cases i
    rfl
  simp [htail, hremove, sub_eq_add_neg]

private theorem domCoprod_summand_alternatizeUncurryFin_mk''_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (σ : Equiv.Perm (Fin 2 ⊕ Fin n)) (w : Fin 2 ⊕ Fin n → E) :
    (LinearMap.mul' ℝ ℂ)
        ((AlternatingMap.domCoprod.summand
            ((AlternatingMap.alternatizeUncurryFin
                (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
                  (u : E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ))) :
              E [⋀^Fin 2]→ₗ[ℝ] ℂ)
            b.toAlternatingMap
            (Quotient.mk'' σ))
          w) =
      Equiv.Perm.sign σ •
        (((u (w (σ (Sum.inl 0)))) (fun _ => w (σ (Sum.inl 1))) -
            (u (w (σ (Sum.inl 1)))) (fun _ => w (σ (Sum.inl 0)))) *
          b (fun j => w (σ (Sum.inr j)))) := by
  rw [AlternatingMap.domCoprod.summand_mk'']
  have htail :
      Fin.tail (fun i₁ : Fin 2 => w (σ (Sum.inl i₁))) = (fun _ => w (σ (Sum.inl 1))) := by
    funext i
    fin_cases i
    rfl
  have hremove :
      Fin.removeNth 1 (fun i₁ : Fin 2 => w (σ (Sum.inl i₁))) = (fun _ => w (σ (Sum.inl 0))) := by
    funext i
    fin_cases i
    rfl
  simp [AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, LinearMap.mul'_apply,
    htail, hremove, sub_eq_add_neg]

private noncomputable def twoAssocEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin 1 ⊕ (Fin 1 ⊕ Fin n) where
  toFun
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl 1 => Sum.inr (Sum.inl 0)
    | Sum.inr i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl 0 => Sum.inl 0
    | Sum.inr (Sum.inl 0) => Sum.inl 1
    | Sum.inr (Sum.inr i) => Sum.inr i
  left_inv := by
    intro x
    rcases x with (i | i)
    · fin_cases i <;> rfl
    · rfl
  right_inv := by
    intro x
    rcases x with (i | x)
    · fin_cases i; rfl
    rcases x with (i | i)
    · fin_cases i; rfl
    · rfl

private noncomputable def onePlusOneFinEquiv (n : ℕ) :
    Fin 1 ⊕ (Fin 1 ⊕ Fin n) ≃ Fin 1 ⊕ Fin (n + 1) :=
  Equiv.sumCongr (Equiv.refl (Fin 1)) (oneFinEquiv n)

private theorem onePlusOneFinEquiv_transport (n : ℕ) (x : Fin 1 ⊕ Fin (n + 1)) :
    (onePlusOneFinEquiv n)
        ((twoAssocEquiv n) ((twoAssocEquiv n).symm ((onePlusOneFinEquiv n).symm x))) = x := by
  simp [onePlusOneFinEquiv]

private noncomputable def twoFinEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  (twoAssocEquiv n).trans (onePlusOneFinEquiv n) |>.trans (oneFinEquiv (n + 1))

private noncomputable def twoLeftPermInner (n : ℕ) (j : Fin (n + 1)) :
    Equiv.Perm (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) :=
  Equiv.sumCongr (Equiv.refl (Fin 1)) (oneLeftPerm n j)

private noncomputable def twoLeftPermOuter (n : ℕ) (i : Fin (n + 1)) :
    Equiv.Perm (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) :=
  (onePlusOneFinEquiv n).trans (oneLeftPerm (n + 1) i.castSucc) |>.trans (onePlusOneFinEquiv n).symm

private noncomputable def twoLeftPerm (n : ℕ) (i j : Fin (n + 1)) :
    Equiv.Perm (Fin 2 ⊕ Fin n) :=
  (twoAssocEquiv n).trans (twoLeftPermOuter n i * twoLeftPermInner n j)
    |>.trans (twoAssocEquiv n).symm

private theorem twoLeftPerm_sign (n : ℕ) (i j : Fin (n + 1)) :
    Equiv.Perm.sign (twoLeftPerm n i j) = ((-1 : ℤˣ) ^ (i : ℕ)) * ((-1 : ℤˣ) ^ (j : ℕ)) := by
  have houter :
      Equiv.Perm.sign (twoLeftPermOuter n i) = ((-1 : ℤˣ) ^ (i : ℕ)) := by
    unfold twoLeftPermOuter
    simpa using (oneLeftPerm_sign (n := n + 1) i.castSucc)
  have hinner :
      Equiv.Perm.sign (twoLeftPermInner n j) = ((-1 : ℤˣ) ^ (j : ℕ)) := by
    unfold twoLeftPermInner
    simpa using (oneLeftPerm_sign (n := n) j)
  unfold twoLeftPerm
  simp [Equiv.Perm.sign_mul, houter, hinner]

private theorem oneLeftPerm_castSucc_apply_inr_of_le (n : ℕ)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    (oneFinEquiv (n + 1)) (oneLeftPerm (n + 1) i.castSucc (Sum.inr j)) = j.succ := by
  simp [oneLeftPerm, oneFinEquiv, Fin.cycleRange_symm_succ]
  simpa using Fin.succAbove_of_lt_succ (p := i.castSucc) (i := j) (by simpa using hij)

private theorem twoLeftPerm_apply_inl_zero (n : ℕ) (i j : Fin (n + 1)) :
    (twoFinEquiv n) (twoLeftPerm n i j (Sum.inl (0 : Fin 2))) = i.castSucc := by
  unfold twoFinEquiv twoLeftPerm twoLeftPermOuter twoLeftPermInner
  suffices h :
      (oneFinEquiv (n + 1))
          ((oneLeftPerm (n + 1) i.castSucc)
            ((onePlusOneFinEquiv n)
              (Sum.map id (⇑(oneLeftPerm n j)) ((twoAssocEquiv n) (Sum.inl (0 : Fin 2)))))) =
        i.castSucc by
    simpa only [Fin.isValue, Equiv.trans_apply, Equiv.Perm.coe_mul, Equiv.coe_trans,
      Function.comp_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Equiv.apply_symm_apply] using h
  have harg :
      (onePlusOneFinEquiv n) (Sum.map id (⇑(oneLeftPerm n j)) ((twoAssocEquiv n) (Sum.inl 0))) =
        Sum.inl (0 : Fin 1) := by
    unfold onePlusOneFinEquiv twoAssocEquiv
    rfl
  have hzero :=
    congrArg (oneFinEquiv (n + 1)) (oneLeftPerm_apply_inl_zero (n := n + 1) (p := i.castSucc))
  simpa [harg] using hzero

private theorem twoLeftPerm_apply_inl_one (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    (twoFinEquiv n) (twoLeftPerm n i j (Sum.inl (1 : Fin 2))) = j.succ := by
  unfold twoFinEquiv twoLeftPerm twoLeftPermOuter twoLeftPermInner
  suffices h :
      (oneFinEquiv (n + 1))
          ((oneLeftPerm (n + 1) i.castSucc)
            ((onePlusOneFinEquiv n)
              (Sum.map id (⇑(oneLeftPerm n j)) ((twoAssocEquiv n) (Sum.inl (1 : Fin 2)))))) =
        j.succ by
    simpa only [Fin.isValue, Equiv.trans_apply, Equiv.Perm.coe_mul, Equiv.coe_trans,
      Function.comp_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Equiv.apply_symm_apply] using h
  have harg :
      (onePlusOneFinEquiv n) (Sum.map id (⇑(oneLeftPerm n j)) ((twoAssocEquiv n) (Sum.inl 1))) =
        Sum.inr j := by
    unfold onePlusOneFinEquiv twoAssocEquiv
    simp [oneLeftPerm_apply_inl_zero]
  simpa [harg] using oneLeftPerm_castSucc_apply_inr_of_le (n := n) i j hij

private theorem twoLeftPerm_apply_inr (n : ℕ) (i j : Fin (n + 1)) (_hij : i ≤ j)
    {E : Type*} (v : Fin (n + 2) → E) :
    (fun k : Fin n => v ((twoFinEquiv n) (twoLeftPerm n i j (Sum.inr k)))) =
      j.removeNth (i.castSucc.removeNth v) := by
  funext k
  unfold twoFinEquiv twoLeftPerm twoLeftPermOuter twoLeftPermInner
  suffices h :
      v
          ((oneFinEquiv (n + 1))
            ((oneLeftPerm (n + 1) i.castSucc)
              ((onePlusOneFinEquiv n)
                (Sum.map id (⇑(oneLeftPerm n j)) ((twoAssocEquiv n) (Sum.inr k)))))) =
        j.removeNth (i.castSucc.removeNth v) k by
    simpa only [Equiv.trans_apply, Equiv.Perm.coe_mul, Equiv.coe_trans, Function.comp_apply,
      Equiv.sumCongr_apply, Equiv.coe_refl, Equiv.apply_symm_apply] using h
  have harg :
      (onePlusOneFinEquiv n) (Sum.map id (⇑(oneLeftPerm n j)) ((twoAssocEquiv n) (Sum.inr k))) =
        Sum.inr ((oneFinEquiv n) (oneLeftPerm n j (Sum.inr k))) := by
    unfold onePlusOneFinEquiv twoAssocEquiv
    rfl
  rw [harg]
  have houter := congrArg
    (fun f : Fin (n + 1) → E => f ((oneFinEquiv n) (oneLeftPerm n j (Sum.inr k))))
    (show
      (fun k : Fin (n + 1) =>
          v ((oneFinEquiv (n + 1)) (oneLeftPerm (n + 1) i.castSucc (Sum.inr k)))) =
        i.castSucc.removeNth v by
      funext k
      simp [Fin.removeNth_apply, oneLeftPerm, oneFinEquiv, Fin.cycleRange_symm_succ])
  have hinner := congrArg (fun f : Fin n → E => f k)
    (show
      (fun k : Fin n => (i.castSucc.removeNth v) ((oneFinEquiv n) (oneLeftPerm n j (Sum.inr k)))) =
        j.removeNth (i.castSucc.removeNth v) by
      funext k
      simp [Fin.removeNth_apply, oneLeftPerm, oneFinEquiv, Fin.cycleRange_symm_succ])
  have houter' :
      v ((oneFinEquiv (n + 1))
        ((oneLeftPerm (n + 1) i.castSucc)
          (Sum.inr ((oneFinEquiv n) (oneLeftPerm n j (Sum.inr k)))))) =
        (i.castSucc.removeNth v) ((oneFinEquiv n) (oneLeftPerm n j (Sum.inr k))) := by
    simpa using houter
  have hinner' :
      (i.castSucc.removeNth v) ((oneFinEquiv n) (oneLeftPerm n j (Sum.inr k))) =
        j.removeNth (i.castSucc.removeNth v) k := by
    simpa using hinner
  exact houter'.trans hinner'

private theorem domCoprod_summand_alternatizeUncurryFin_twoLeftPerm_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (i j : Fin (n + 1)) (hij : i ≤ j) (v : Fin (n + 2) → E) :
    (LinearMap.mul' ℝ ℂ)
        ((AlternatingMap.domCoprod.summand
            ((AlternatingMap.alternatizeUncurryFin
                (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
                  (u : E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ))) :
              E [⋀^Fin 2]→ₗ[ℝ] ℂ)
            b.toAlternatingMap
            (Quotient.mk'' (twoLeftPerm n i j)))
          (v ∘ twoFinEquiv n)) =
      (-1 : ℂ) ^ (i + j : ℕ) *
        (((u (v i.castSucc)) (fun _ => v j.succ) - (u (v j.succ)) (fun _ => v i.castSucc)) *
          b (j.removeNth <| i.castSucc.removeNth v)) := by
  rw [AlternatingMap.domCoprod.summand_mk'']
  have htail :
      Fin.tail (fun i₁ : Fin 2 => (v ∘ twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl i₁))) =
        (fun _ => (v ∘ twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl 1))) := by
    funext i'
    fin_cases i'
    rfl
  have hremove :
      Fin.removeNth 1
          (fun i₁ : Fin 2 => (v ∘ twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl i₁))) =
        (fun _ => (v ∘ twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl 0))) := by
    funext i'
    fin_cases i'
    rfl
  have hsign :
      (((((Equiv.Perm.sign (twoLeftPerm n i j) : ℤˣ) : ℤ) : ℂ))) = (-1 : ℂ) ^ (i + j : ℕ) := by
    have hsign' :=
      congrArg (fun z : ℤˣ => (((z : ℤ) : ℂ))) (twoLeftPerm_sign (n := n) i j)
    have hi :
        (((((-1 : ℤˣ) ^ (i : ℕ) : ℤˣ) : ℤ) : ℂ)) = (-1 : ℂ) ^ (i : ℕ) := by
      have hi0 : ((((-1 : ℤˣ) ^ (i : ℕ) : ℤˣ) : ℤ)) = ((((-1 : ℤˣ) : ℤ) ^ (i : ℕ))) := by
        exact Units.val_pow_eq_pow_val (a := (-1 : ℤˣ)) (n := (i : ℕ))
      rw [hi0, Int.cast_pow]
      norm_num
    have hj :
        (((((-1 : ℤˣ) ^ (j : ℕ) : ℤˣ) : ℤ) : ℂ)) = (-1 : ℂ) ^ (j : ℕ) := by
      have hj0 : ((((-1 : ℤˣ) ^ (j : ℕ) : ℤˣ) : ℤ)) = ((((-1 : ℤˣ) : ℤ) ^ (j : ℕ))) := by
        exact Units.val_pow_eq_pow_val (a := (-1 : ℤˣ)) (n := (j : ℕ))
      rw [hj0, Int.cast_pow]
      norm_num
    calc
      (((((Equiv.Perm.sign (twoLeftPerm n i j) : ℤˣ) : ℤ) : ℂ)))
          = (((((-1 : ℤˣ) ^ (i : ℕ) : ℤˣ) : ℤ) : ℂ)) *
              (((((-1 : ℤˣ) ^ (j : ℕ) : ℤˣ) : ℤ) : ℂ)) := by
            simpa using hsign'
      _ = (-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ) := by rw [hi, hj]
      _ = (-1 : ℂ) ^ (i + j : ℕ) := by simp [pow_add]
  suffices hmain :
      ((u (v i.castSucc))
            (Fin.tail fun i₁ ↦ v ((twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl i₁)))) +
          -(u (v j.succ))
            (Fin.removeNth 1 fun i₁ ↦ v ((twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl i₁)))) =
        ((u (v i.castSucc)) fun _ ↦ v j.succ) + -(u (v j.succ)) fun _ ↦ v i.castSucc) ∨
        b (j.removeNth (i.castSucc.removeNth v)) = 0 by
    simpa [AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, LinearMap.mul'_apply,
      twoLeftPerm_apply_inl_zero, twoLeftPerm_apply_inl_one, twoLeftPerm_apply_inr, hij,
      Units.smul_def, hsign, sub_eq_add_neg] using hmain
  left
  have htail' :
      Fin.tail (fun i₁ => v ((twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl i₁)))) =
        fun _ => v j.succ := by
    simpa [Function.comp, twoLeftPerm_apply_inl_one, hij] using htail
  have hremove' :
      Fin.removeNth 1 (fun i₁ => v ((twoFinEquiv n) ((twoLeftPerm n i j) (Sum.inl i₁)))) =
        fun _ => v i.castSucc := by
    simpa [Function.comp, twoLeftPerm_apply_inl_zero] using hremove
  rw [htail', hremove']

private abbrev StrictTwoLeftSlots (n : ℕ) : Type :=
  { pq : Fin (n + 2) × Fin (n + 2) // pq.1 < pq.2 }

private abbrev OrderedTwoLeftSlots (n : ℕ) : Type :=
  Σ i : Fin (n + 1), { j : Fin (n + 1) // i ≤ j }

private noncomputable def strictTwoLeftSlotsToOrdered (n : ℕ) :
    StrictTwoLeftSlots n → OrderedTwoLeftSlots n
  | ⟨⟨p, q⟩, hpq⟩ =>
      let i : Fin (n + 1) := p.castPred (Fin.ne_last_of_lt (lt_of_lt_of_le hpq q.le_last))
      let j : Fin (n + 1) := q.pred (Fin.ne_zero_of_lt (lt_of_le_of_lt p.zero_le hpq))
      have hij : i ≤ j := by
        have hpq' : i.castSucc < j.succ := by
          simpa [i, j] using hpq
        exact Fin.castSucc_lt_succ_iff.mp hpq'
      ⟨i, ⟨j, hij⟩⟩

private noncomputable def orderedTwoLeftSlotsToStrict (n : ℕ) :
    OrderedTwoLeftSlots n → StrictTwoLeftSlots n
  | ⟨i, ⟨j, hij⟩⟩ =>
      ⟨(i.castSucc, j.succ), by simpa using (Fin.castSucc_lt_succ_iff.mpr hij)⟩

private theorem strictTwoLeftSlotsToOrdered_orderedTwoLeftSlotsToStrict (n : ℕ) :
    Function.LeftInverse (strictTwoLeftSlotsToOrdered n) (orderedTwoLeftSlotsToStrict n) := by
  intro ij
  rcases ij with ⟨i, ⟨j, hij⟩⟩
  ext <;> simp [orderedTwoLeftSlotsToStrict, strictTwoLeftSlotsToOrdered]

private theorem orderedTwoLeftSlotsToStrict_strictTwoLeftSlotsToOrdered (n : ℕ) :
    Function.RightInverse (strictTwoLeftSlotsToOrdered n) (orderedTwoLeftSlotsToStrict n) := by
  intro pq
  rcases pq with ⟨⟨p, q⟩, hpq⟩
  have hp : p ≠ Fin.last (n + 1) := Fin.ne_last_of_lt (lt_of_lt_of_le hpq q.le_last)
  have hq : q ≠ 0 := Fin.ne_zero_of_lt (lt_of_le_of_lt p.zero_le hpq)
  simp [orderedTwoLeftSlotsToStrict, strictTwoLeftSlotsToOrdered]

private noncomputable def orderedTwoLeftSlotsEquiv (n : ℕ) :
    StrictTwoLeftSlots n ≃ OrderedTwoLeftSlots n where
  toFun := strictTwoLeftSlotsToOrdered n
  invFun := orderedTwoLeftSlotsToStrict n
  left_inv := orderedTwoLeftSlotsToStrict_strictTwoLeftSlotsToOrdered n
  right_inv := strictTwoLeftSlotsToOrdered_orderedTwoLeftSlotsToStrict n

private noncomputable def normalizeTwoLeftSlots {n : ℕ} (a b : Fin (n + 2)) (hneq : a ≠ b) :
    StrictTwoLeftSlots n := by
  by_cases hab : a < b
  · exact ⟨(a, b), hab⟩
  · exact ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hab) hneq.symm⟩

private noncomputable def modSumCongrTwoToStrictTwoLeftSlotsRaw (n : ℕ)
    (σ : Equiv.Perm (Fin 2 ⊕ Fin n)) : StrictTwoLeftSlots n := by
  let a : Fin (n + 2) := twoFinEquiv n (σ (Sum.inl 0))
  let b : Fin (n + 2) := twoFinEquiv n (σ (Sum.inl 1))
  have hneq : a ≠ b := by
    intro hab
    apply (show (Sum.inl (0 : Fin 2)) ≠ Sum.inl (1 : Fin 2) by simp)
    apply σ.injective
    exact (twoFinEquiv n).injective hab
  exact normalizeTwoLeftSlots a b hneq

private theorem modSumCongrTwoToStrictTwoLeftSlotsRaw_swap_eq (n : ℕ)
    (a b : Fin (n + 2)) (hneq : a ≠ b) :
    normalizeTwoLeftSlots a b hneq = normalizeTwoLeftSlots b a hneq.symm := by
  by_cases hab : a < b
  · have hba : ¬ b < a := not_lt_of_ge hab.le
    simp [normalizeTwoLeftSlots, hab, hba]
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) hneq.symm
    simp [normalizeTwoLeftSlots, hab, hba]

private noncomputable def modSumCongrTwoToStrictTwoLeftSlots (n : ℕ) :
    Equiv.Perm.ModSumCongr (Fin 2) (Fin n) → StrictTwoLeftSlots n :=
  fun σq =>
    Quotient.liftOn' σq
      (modSumCongrTwoToStrictTwoLeftSlotsRaw n)
      (by
        intro σ₁ σ₂ h
        rw [QuotientGroup.leftRel_apply] at h
        rcases h with ⟨⟨σl, σr⟩, hσ⟩
        have hcomp : σ₂ = σ₁ * Equiv.sumCongr σl σr := by
          calc
            σ₂ = 1 * σ₂ := by simp
            _ = (σ₁ * σ₁⁻¹) * σ₂ := by simp
            _ = σ₁ * (σ₁⁻¹ * σ₂) := by simp
            _ = σ₁ * Equiv.sumCongr σl σr := by
              rw [← hσ]
              rfl
        let a₁ : Fin (n + 2) := twoFinEquiv n (σ₁ (Sum.inl 0))
        let b₁ : Fin (n + 2) := twoFinEquiv n (σ₁ (Sum.inl 1))
        let a₂ : Fin (n + 2) := twoFinEquiv n (σ₂ (Sum.inl 0))
        let b₂ : Fin (n + 2) := twoFinEquiv n (σ₂ (Sum.inl 1))
        have hneq₁ : a₁ ≠ b₁ := by
          intro hab
          apply (show (Sum.inl (0 : Fin 2)) ≠ Sum.inl (1 : Fin 2) by simp)
          apply σ₁.injective
          exact (twoFinEquiv n).injective hab
        have h0 :
            a₂ = twoFinEquiv n (σ₁ (Sum.inl (σl 0))) := by
          dsimp [a₂]
          rw [hcomp]
          simp
        have h1 :
            b₂ = twoFinEquiv n (σ₁ (Sum.inl (σl 1))) := by
          dsimp [b₂]
          rw [hcomp]
          simp
        have hσl0 : σl 0 = 0 ∨ σl 0 = 1 := by
          rcases Fin.eq_zero_or_eq_succ (σl 0) with hσl0 | ⟨i, hσl0⟩
          · exact Or.inl hσl0
          · fin_cases i
            exact Or.inr hσl0
        cases hσl0 with
        | inl hσl0 =>
            have hσl1 : σl 1 = 1 := by
              rcases Fin.eq_zero_or_eq_succ (σl 1) with h0 | ⟨i, hi⟩
              · exfalso
                have : (1 : Fin 2) = 0 := σl.injective (h0.trans hσl0.symm)
                simp at this
              · fin_cases i
                simpa using hi
            simp [modSumCongrTwoToStrictTwoLeftSlotsRaw, normalizeTwoLeftSlots,
              a₂, b₂, h0, h1, hσl0, hσl1]
        | inr hσl0 =>
            have hσl1 : σl 1 = 0 := by
              rcases Fin.eq_zero_or_eq_succ (σl 1) with h0 | ⟨i, hi⟩
              · exact h0
              · fin_cases i
                exfalso
                have : (1 : Fin 2) = 0 := σl.injective (hi.trans hσl0.symm)
                simp at this
            simpa [modSumCongrTwoToStrictTwoLeftSlotsRaw, normalizeTwoLeftSlots,
              a₁, b₁, a₂, b₂, h0, h1, hσl0, hσl1] using
              (modSumCongrTwoToStrictTwoLeftSlotsRaw_swap_eq n a₁ b₁ hneq₁))

private theorem modSumCongrTwoToStrictTwoLeftSlots_mk_twoLeftPerm (n : ℕ)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    modSumCongrTwoToStrictTwoLeftSlots n (Quotient.mk'' (twoLeftPerm n i j)) =
      orderedTwoLeftSlotsToStrict n ⟨i, ⟨j, hij⟩⟩ := by
  simp [modSumCongrTwoToStrictTwoLeftSlots, modSumCongrTwoToStrictTwoLeftSlotsRaw,
    orderedTwoLeftSlotsToStrict, normalizeTwoLeftSlots, twoLeftPerm_apply_inl_zero,
    twoLeftPerm_apply_inl_one, hij]

private noncomputable def modSumCongrTwoToOrderedTwoLeftSlots (n : ℕ) :
    Equiv.Perm.ModSumCongr (Fin 2) (Fin n) → OrderedTwoLeftSlots n :=
  fun σq => orderedTwoLeftSlotsEquiv n (modSumCongrTwoToStrictTwoLeftSlots n σq)

private theorem modSumCongrTwoToOrderedTwoLeftSlots_mk_twoLeftPerm (n : ℕ)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    modSumCongrTwoToOrderedTwoLeftSlots n (Quotient.mk'' (twoLeftPerm n i j)) =
      ⟨i, ⟨j, hij⟩⟩ := by
  rw [modSumCongrTwoToOrderedTwoLeftSlots, modSumCongrTwoToStrictTwoLeftSlots_mk_twoLeftPerm]
  · simp [orderedTwoLeftSlotsEquiv, orderedTwoLeftSlotsToStrict, strictTwoLeftSlotsToOrdered]
  · exact hij

private noncomputable def orderedTwoLeftSlotsToModSumCongrTwo (n : ℕ) :
    OrderedTwoLeftSlots n → Equiv.Perm.ModSumCongr (Fin 2) (Fin n)
  | ⟨i, ⟨j, _hij⟩⟩ => Quotient.mk'' (twoLeftPerm n i j)

private theorem modSumCongrTwoToOrderedTwoLeftSlots_leftInverse (n : ℕ) :
    Function.LeftInverse
      (modSumCongrTwoToOrderedTwoLeftSlots n) (orderedTwoLeftSlotsToModSumCongrTwo n) := by
  intro ij
  rcases ij with ⟨i, ⟨j, hij⟩⟩
  exact modSumCongrTwoToOrderedTwoLeftSlots_mk_twoLeftPerm n i j hij

private theorem quotient_mk_twoLeftPerm_eq_of_images (n : ℕ)
    (σ : Equiv.Perm (Fin 2 ⊕ Fin n)) (i j : Fin (n + 1))
    (h0 : twoLeftPerm n i j (Sum.inl (0 : Fin 2)) = σ (Sum.inl 0))
    (h1 : twoLeftPerm n i j (Sum.inl (1 : Fin 2)) = σ (Sum.inl 1)) :
    ((Quotient.mk'' (twoLeftPerm n i j)) : Equiv.Perm.ModSumCongr (Fin 2) (Fin n)) =
      Quotient.mk'' σ := by
  symm
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  refine Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
  intro x hx
  rcases hx with ⟨k, rfl⟩
  fin_cases k
  · refine ⟨0, ?_⟩
    change Sum.inl (0 : Fin 2) = (σ⁻¹ * twoLeftPerm n i j) (Sum.inl 0)
    simp [h0]
  · refine ⟨1, ?_⟩
    change Sum.inl (1 : Fin 2) = (σ⁻¹ * twoLeftPerm n i j) (Sum.inl 1)
    simp [h1]

private theorem quotient_mk_twoLeftPerm_eq_of_images_swap (n : ℕ)
    (σ : Equiv.Perm (Fin 2 ⊕ Fin n)) (i j : Fin (n + 1))
    (h0 : twoLeftPerm n i j (Sum.inl (0 : Fin 2)) = σ (Sum.inl 1))
    (h1 : twoLeftPerm n i j (Sum.inl (1 : Fin 2)) = σ (Sum.inl 0)) :
    ((Quotient.mk'' (twoLeftPerm n i j)) : Equiv.Perm.ModSumCongr (Fin 2) (Fin n)) =
      Quotient.mk'' σ := by
  symm
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  refine Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
  intro x hx
  rcases hx with ⟨k, rfl⟩
  fin_cases k
  · refine ⟨1, ?_⟩
    change Sum.inl (1 : Fin 2) = (σ⁻¹ * twoLeftPerm n i j) (Sum.inl 0)
    simp [h0]
  · refine ⟨0, ?_⟩
    change Sum.inl (0 : Fin 2) = (σ⁻¹ * twoLeftPerm n i j) (Sum.inl 1)
    simp [h1]

private theorem orderedTwoLeftSlotsToModSumCongrTwo_rightInverse (n : ℕ) :
    Function.RightInverse
      (modSumCongrTwoToOrderedTwoLeftSlots n) (orderedTwoLeftSlotsToModSumCongrTwo n) := by
  intro σq
  induction σq using Quotient.inductionOn' with
  | h σ =>
      let a : Fin (n + 2) := twoFinEquiv n (σ (Sum.inl 0))
      let b : Fin (n + 2) := twoFinEquiv n (σ (Sum.inl 1))
      have hneq : a ≠ b := by
        intro hab
        apply (show (Sum.inl (0 : Fin 2)) ≠ Sum.inl (1 : Fin 2) by simp)
        apply σ.injective
        exact (twoFinEquiv n).injective hab
      by_cases hab : a < b
      · let i : Fin (n + 1) := a.castPred (Fin.ne_last_of_lt (lt_of_lt_of_le hab b.le_last))
        let j : Fin (n + 1) := b.pred (Fin.ne_zero_of_lt (lt_of_le_of_lt a.zero_le hab))
        have hij : i ≤ j := by
          have hab' : i.castSucc < j.succ := by
            simpa [i, j] using hab
          exact Fin.castSucc_lt_succ_iff.mp hab'
        have hstrict :
            modSumCongrTwoToStrictTwoLeftSlots n (Quotient.mk'' σ) = ⟨(a, b), hab⟩ := by
          simp [modSumCongrTwoToStrictTwoLeftSlots, modSumCongrTwoToStrictTwoLeftSlotsRaw,
            normalizeTwoLeftSlots, a, b, hab]
        have hpair :
            modSumCongrTwoToOrderedTwoLeftSlots n (Quotient.mk'' σ) = ⟨i, ⟨j, hij⟩⟩ := by
          rw [modSumCongrTwoToOrderedTwoLeftSlots, hstrict]
          simp [orderedTwoLeftSlotsEquiv, strictTwoLeftSlotsToOrdered, i, j]
        rw [hpair]
        change Quotient.mk'' (twoLeftPerm n i j) = Quotient.mk'' σ
        have ha : i.castSucc = a := by
          simp [i]
        have hb : j.succ = b := by
          simp [j]
        have himg0 : twoLeftPerm n i j (Sum.inl (0 : Fin 2)) = σ (Sum.inl 0) := by
          apply (twoFinEquiv n).injective
          rw [twoLeftPerm_apply_inl_zero, ha]
        have himg1 : twoLeftPerm n i j (Sum.inl (1 : Fin 2)) = σ (Sum.inl 1) := by
          apply (twoFinEquiv n).injective
          rw [twoLeftPerm_apply_inl_one (hij := hij), hb]
        exact quotient_mk_twoLeftPerm_eq_of_images n σ i j himg0 himg1
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) hneq.symm
        let i : Fin (n + 1) := b.castPred (Fin.ne_last_of_lt (lt_of_lt_of_le hba a.le_last))
        let j : Fin (n + 1) := a.pred (Fin.ne_zero_of_lt (lt_of_le_of_lt b.zero_le hba))
        have hij : i ≤ j := by
          have hba' : i.castSucc < j.succ := by
            simpa [i, j] using hba
          exact Fin.castSucc_lt_succ_iff.mp hba'
        have hstrict :
            modSumCongrTwoToStrictTwoLeftSlots n (Quotient.mk'' σ) = ⟨(b, a), hba⟩ := by
          simp [modSumCongrTwoToStrictTwoLeftSlots, modSumCongrTwoToStrictTwoLeftSlotsRaw,
            normalizeTwoLeftSlots, a, b, hab]
        have hpair :
            modSumCongrTwoToOrderedTwoLeftSlots n (Quotient.mk'' σ) = ⟨i, ⟨j, hij⟩⟩ := by
          rw [modSumCongrTwoToOrderedTwoLeftSlots, hstrict]
          simp [orderedTwoLeftSlotsEquiv, strictTwoLeftSlotsToOrdered, i, j]
        rw [hpair]
        change Quotient.mk'' (twoLeftPerm n i j) = Quotient.mk'' σ
        have hb : i.castSucc = b := by
          simp [i]
        have ha : j.succ = a := by
          simp [j]
        have himg0 : twoLeftPerm n i j (Sum.inl (0 : Fin 2)) = σ (Sum.inl 1) := by
          apply (twoFinEquiv n).injective
          rw [twoLeftPerm_apply_inl_zero, hb]
        have himg1 : twoLeftPerm n i j (Sum.inl (1 : Fin 2)) = σ (Sum.inl 0) := by
          apply (twoFinEquiv n).injective
          rw [twoLeftPerm_apply_inl_one (hij := hij), ha]
        exact quotient_mk_twoLeftPerm_eq_of_images_swap n σ i j himg0 himg1

private theorem finAssocSucc_twoFinEquiv_eq_cast_finSumFinEquiv
    (n : ℕ) (x : Fin 2 ⊕ Fin n) :
    finAssocSucc n (twoFinEquiv n x) =
      Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) (finSumFinEquiv x) := by
  rcases x with (i | i)
  · fin_cases i
    · apply Fin.ext
      simp [twoFinEquiv, finAssocSucc, twoAssocEquiv, onePlusOneFinEquiv, oneFinEquiv,
        finSumFinEquiv]
    · apply Fin.ext
      simp [twoFinEquiv, finAssocSucc, twoAssocEquiv, onePlusOneFinEquiv, oneFinEquiv,
        finSumFinEquiv]
  · apply Fin.ext
    simp [twoFinEquiv, finAssocSucc, twoAssocEquiv, onePlusOneFinEquiv, oneFinEquiv,
      finSumFinEquiv]
    omega

private theorem alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (1 + n + 1) → E) :
    ∑ x : Fin (1 + n + 1), ∑ x_1,
      (-1 : ℂ) ^ (x : ℕ) *
        (LinearMap.mul' ℝ ℂ)
          ((AlternatingMap.domCoprod.summand (u (v x)).toAlternatingMap b.toAlternatingMap x_1)
            (x.removeNth v ∘ ⇑finSumFinEquiv)) =
      ∑ x,
        (LinearMap.mul' ℝ ℂ)
          ((AlternatingMap.domCoprod.summand
              ((AlternatingMap.alternatizeUncurryFin
                  (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
                    (u : E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ))) :
                E [⋀^Fin 2]→ₗ[ℝ] ℂ)
              b.toAlternatingMap x)
            ((fun i => v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)) ∘
              ⇑finSumFinEquiv)) := by
  let v' : Fin ((n + 1) + 1) → E := fun i => v (finAssocSucc n i)
  let S : ℂ :=
    ∑ (i : Fin (n + 1)), ∑ j ≥ i,
      (-1 : ℂ) ^ (i + j : ℕ) *
        (((u (v' i.castSucc)) (fun _ ↦ v' j.succ) -
            (u (v' j.succ)) (fun _ ↦ v' i.castSucc)) *
          b (j.removeNth <| i.castSucc.removeNth v'))
  have hlhs :
      ∑ x : Fin (1 + n + 1), ∑ x_1,
        (-1 : ℂ) ^ (x : ℕ) *
          (LinearMap.mul' ℝ ℂ)
            ((AlternatingMap.domCoprod.summand (u (v x)).toAlternatingMap b.toAlternatingMap x_1)
              (x.removeNth v ∘ ⇑finSumFinEquiv)) = S := by
    have hdouble :=
      alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_lhs_eq_double_sum
        (u := u) (b := b) (v := v)
    have hdouble' :
        ∑ x : Fin (1 + n + 1), ∑ x_1,
          (-1 : ℂ) ^ (x : ℕ) *
            (LinearMap.mul' ℝ ℂ)
              ((AlternatingMap.domCoprod.summand (u (v x)).toAlternatingMap b.toAlternatingMap x_1)
                (x.removeNth v ∘ ⇑finSumFinEquiv)) =
          ∑ (i : Fin (n + 1)), ∑ j ≥ i,
            (-1 : ℂ) ^ (i + j : ℕ) *
              (b (j.removeNth <| i.castSucc.removeNth v') *
                (((u (v' i.castSucc)) (fun _ ↦ v' j.succ) -
                    (u (v' j.succ)) (fun _ ↦ v' i.castSucc)))) := by
      simpa [v', altWedgeAlg, AlternatingMap.domCoprod', MultilinearMap.domCoprod'_apply,
        Finset.smul_sum, MultilinearMap.sum_apply, map_sum, Units.smul_def, zsmul_eq_mul',
        Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul, mul_assoc, mul_left_comm,
        mul_comm] using hdouble
    refine hdouble'.trans ?_
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hrhs :
      ∑ x,
        (LinearMap.mul' ℝ ℂ)
          ((AlternatingMap.domCoprod.summand
              ((AlternatingMap.alternatizeUncurryFin
                  (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
                    (u : E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ))) :
                E [⋀^Fin 2]→ₗ[ℝ] ℂ)
              b.toAlternatingMap x)
            ((fun i => v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)) ∘
              ⇑finSumFinEquiv)) = S := by
    classical
    let e : Equiv.Perm.ModSumCongr (Fin 2) (Fin n) ≃ OrderedTwoLeftSlots n :=
      { toFun := modSumCongrTwoToOrderedTwoLeftSlots n
        invFun := orderedTwoLeftSlotsToModSumCongrTwo n
        left_inv := orderedTwoLeftSlotsToModSumCongrTwo_rightInverse n
        right_inv := modSumCongrTwoToOrderedTwoLeftSlots_leftInverse n }
    calc
      ∑ x,
        (LinearMap.mul' ℝ ℂ)
          ((AlternatingMap.domCoprod.summand
              ((AlternatingMap.alternatizeUncurryFin
                  (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
                    (u : E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ))) :
                E [⋀^Fin 2]→ₗ[ℝ] ℂ)
              b.toAlternatingMap x)
            ((fun i => v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)) ∘
              ⇑finSumFinEquiv)) =
          ∑ s : OrderedTwoLeftSlots n,
            let i := s.1
            let j := s.2.1
            let hij := s.2.2
            (-1 : ℂ) ^ (i + j : ℕ) *
              (((u (v' i.castSucc)) (fun _ ↦ v' j.succ) -
                  (u (v' j.succ)) (fun _ ↦ v' i.castSucc)) *
                b (j.removeNth <| i.castSucc.removeNth v')) := by
              refine Fintype.sum_equiv e
                (fun x : Equiv.Perm.ModSumCongr (Fin 2) (Fin n) =>
                  (LinearMap.mul' ℝ ℂ)
                    ((AlternatingMap.domCoprod.summand
                        ((AlternatingMap.alternatizeUncurryFin
                            (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
                              (u : E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ))) :
                          E [⋀^Fin 2]→ₗ[ℝ] ℂ)
                        b.toAlternatingMap x)
                      ((fun i => v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)) ∘
                        ⇑finSumFinEquiv)))
                (fun s : OrderedTwoLeftSlots n =>
                  let i := s.1
                  let j := s.2.1
                  let hij := s.2.2
                  (-1 : ℂ) ^ (i + j : ℕ) *
                    (((u (v' i.castSucc)) (fun _ ↦ v' j.succ) -
                        (u (v' j.succ)) (fun _ ↦ v' i.castSucc)) *
                      b (j.removeNth <| i.castSucc.removeNth v'))) ?_
              intro σq
              cases hpair : e σq with
              | mk i ij =>
                  cases ij with
                  | mk j hij =>
                      have hpair' : modSumCongrTwoToOrderedTwoLeftSlots n σq = ⟨i, ⟨j, hij⟩⟩ := by
                        simpa [e] using hpair
                      have hσq : Quotient.mk'' (twoLeftPerm n i j) = σq := by
                        calc
                          Quotient.mk'' (twoLeftPerm n i j)
                              = orderedTwoLeftSlotsToModSumCongrTwo n ⟨i, ⟨j, hij⟩⟩ := by
                                  rfl
                          _ = orderedTwoLeftSlotsToModSumCongrTwo n
                                (modSumCongrTwoToOrderedTwoLeftSlots n σq) := by
                                    rw [hpair']
                          _ = σq := by
                                exact e.left_inv σq
                      rw [← hσq]
                      have harg :
                          ((fun i => v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)) ∘
                              ⇑finSumFinEquiv) =
                            v' ∘ twoFinEquiv n := by
                        funext x
                        simp [v', finAssocSucc_twoFinEquiv_eq_cast_finSumFinEquiv]
                      rw [harg]
                      simpa [v'] using
                        domCoprod_summand_alternatizeUncurryFin_twoLeftPerm_apply
                          (u := u) (b := b) (i := i) (j := j) (hij := hij) (v := v')
      _ = S := by
            dsimp [S, OrderedTwoLeftSlots]
            rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
            refine Finset.sum_congr rfl ?_
            intro i hi
            let eIci : {x : Fin (n + 1) // i ≤ x} ≃ {x : Fin (n + 1) // x ∈ Finset.Ici i} :=
              { toFun := fun x => ⟨x.1, Finset.mem_Ici.mpr x.2⟩
                invFun := fun x => ⟨x.1, Finset.mem_Ici.mp x.2⟩
                left_inv := by intro x; cases x; rfl
                right_inv := by intro x; cases x; rfl }
            calc
              ∑ x : {x : Fin (n + 1) // i ≤ x},
                  (-1 : ℂ) ^ (i + x : ℕ) *
                    ((((u (v' i.castSucc)) fun _ ↦ v' x.1.succ) -
                        (u (v' x.1.succ)) fun _ ↦ v' i.castSucc) *
                      b (x.1.removeNth <| i.castSucc.removeNth v')) =
                  ∑ y : {x : Fin (n + 1) // x ∈ Finset.Ici i},
                    (-1 : ℂ) ^ (i + y : ℕ) *
                      ((((u (v' i.castSucc)) fun _ ↦ v' y.1.succ) -
                          (u (v' y.1.succ)) fun _ ↦ v' i.castSucc) *
                        b (y.1.removeNth <| i.castSucc.removeNth v')) := by
                    refine Fintype.sum_equiv eIci
                      (fun x : {x : Fin (n + 1) // i ≤ x} =>
                        (-1 : ℂ) ^ (i + x : ℕ) *
                          ((((u (v' i.castSucc)) fun _ ↦ v' x.1.succ) -
                              (u (v' x.1.succ)) fun _ ↦ v' i.castSucc) *
                            b (x.1.removeNth <| i.castSucc.removeNth v')))
                      (fun y : {x : Fin (n + 1) // x ∈ Finset.Ici i} =>
                        (-1 : ℂ) ^ (i + y : ℕ) *
                          ((((u (v' i.castSucc)) fun _ ↦ v' y.1.succ) -
                              (u (v' y.1.succ)) fun _ ↦ v' i.castSucc) *
                            b (y.1.removeNth <| i.castSucc.removeNth v'))) ?_
                    intro x
                    rfl
              _ = ∑ y ∈ (Finset.Ici i).attach,
                    (-1 : ℂ) ^ (i + y : ℕ) *
                      ((((u (v' i.castSucc)) fun _ ↦ v' y.1.succ) -
                          (u (v' y.1.succ)) fun _ ↦ v' i.castSucc) *
                        b (y.1.removeNth <| i.castSucc.removeNth v')) := by
                    simp [Finset.univ_eq_attach]
              _ = ∑ j ∈ Finset.Ici i,
                    (-1 : ℂ) ^ (i + j : ℕ) *
                      ((((u (v' i.castSucc)) fun _ ↦ v' j.succ) -
                          (u (v' j.succ)) fun _ ↦ v' i.castSucc) *
                        b (j.removeNth <| i.castSucc.removeNth v')) := by
                    simpa using (Finset.sum_attach (s := Finset.Ici i)
                      (f := fun x : Fin (n + 1) =>
                        (-1 : ℂ) ^ (i + x : ℕ) *
                          ((((u (v' i.castSucc)) fun _ ↦ v' x.succ) -
                              (u (v' x.succ)) fun _ ↦ v' i.castSucc) *
                            b (x.removeNth <| i.castSucc.removeNth v'))))
  exact hlhs.trans hrhs.symm


theorem alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (u : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        (ContinuousLinearMap.precompL E (formWedgeCLM (m := 1) (n := n)) u b) =
      Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge (ContinuousAlternatingMap.alternatizeUncurryFin u) b) := by
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [cast_form_apply (h := by simp [Nat.add_left_comm, Nat.add_comm])]
  simp only [ContinuousLinearMap.precompL_apply, formWedgeCLM_apply]
  simp_rw [formWedge_apply]
  rw [alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_lhs_eq_double_sum
    (u := u) (b := b) (v := v)]
  rw [← alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_lhs_eq_double_sum
    (u := u) (b := b) (v := v)]
  unfold altWedgeAlg
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply]
  rw [ContinuousAlternatingMap.toAlternatingMap_alternatizeUncurryFin]
  simp [AlternatingMap.alternatizeUncurryFin, Finset.smul_sum, MultilinearMap.sum_apply, map_sum]
  simpa [AlternatingMap.alternatizeUncurryFin] using
    alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_core
      (u := u) (b := b) (v := v)


theorem extDeriv_formWedge_const_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {β : E → E [⋀^Fin 1]→L[ℝ] ℂ} {B : E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) :
    extDeriv (fun x => formWedge (β x) B) =
      fun x => Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge (extDeriv β x) B) := by
  funext x
  have hβ' : HasFDerivAt β (fderiv ℝ β x) x :=
    (hβ.differentiable (by simp) x).hasFDerivAt
  have hfw : HasFDerivAt (fun y => formWedge (β y) B)
      ((formWedgeCLM (m := 1) (n := n)).precompL E (fderiv ℝ β x) B) x := by
    simpa using
      (formWedgeCLM (m := 1) (n := n)).hasFDerivAt_of_bilinear hβ'
        ((hasFDerivAt_const (x := x) (c := B)) : HasFDerivAt (fun _ : E => B) 0 x)
  rw [extDeriv, hfw.fderiv]
  simpa using
    alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge (u := fderiv ℝ β x) (b := B)

theorem formWedge_two_left_apply_eq_ordered_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 2]→L[ℝ] ℂ) (b : E [⋀^Fin n]→L[ℝ] ℂ)
    (v : Fin (n + 2) → E) :
    (Eq.mp
      (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 2)]→L[ℝ] ℂ by
        simp [Nat.add_comm])
      (formWedge a b)) v =
      ∑ (i : Fin (n + 1)), ∑ j ≥ i,
        (-1 : ℂ) ^ (i + j : ℕ) *
          a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
            b (j.removeNth <| i.castSucc.removeNth v) := by
  let u1 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ := a.curryLeft
  let v1 : Fin (1 + n + 1) → E := fun i =>
    v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)
  have hpre0 := congrArg
      (fun ω : E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ => ω v1)
      (alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge (u := u1) (b := b))
  have hpre :
      (2 : ℂ) *
          (∑ (i : Fin (n + 1)), ∑ j ≥ i,
            (-1 : ℂ) ^ (i + j : ℕ) *
              a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
                b (j.removeNth <| i.castSucc.removeNth v)) =
        (2 : ℂ) *
          ((Eq.mp
            (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 2)]→L[ℝ] ℂ by
              simp [Nat.add_comm])
            (formWedge a b)) v) := by
    have hleft_sum :
        (fun ω : E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ => ω v1)
            (ContinuousAlternatingMap.alternatizeUncurryFin
              (((ContinuousLinearMap.precompL E formWedgeCLM) u1) b)) =
          ∑ x : Fin (1 + n + 1),
            (-1 : ℤ) ^ (x : ℕ) • (altWedgeAlg (u1 (v1 x)) b) (x.removeNth v1) := by
      simpa [ContinuousLinearMap.precompL_apply, formWedgeCLM_apply, formWedge_apply] using
        (ContinuousAlternatingMap.alternatizeUncurryFin_apply
          ((((ContinuousLinearMap.precompL E formWedgeCLM) u1) b)) v1)
    have hpair (x y : E) :
        (u1 x) (fun _ => y) - (u1 y) (fun _ => x) =
          (2 : ℂ) * a (Matrix.vecCons x fun _ => y) := by
      calc
        (u1 x) (fun _ => y) - (u1 y) (fun _ => x)
            = ContinuousAlternatingMap.alternatizeUncurryFin u1 (Matrix.vecCons x fun _ => y) := by
                symm
                simpa using
                  (alternatizeUncurryFin_apply_fin_two (u := u1)
                    (v := Matrix.vecCons x fun _ => y))
        _ = ((2 : ℕ) • a) (Matrix.vecCons x fun _ => y) := by
              rw [ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
        _ = (2 : ℂ) * a (Matrix.vecCons x fun _ => y) := by simp
    have hsum_to_double :
        ∑ x : Fin (1 + n + 1),
          (-1 : ℤ) ^ (x : ℕ) • (altWedgeAlg (u1 (v1 x)) b) (x.removeNth v1) =
        ∑ (i : Fin (n + 1)), ∑ j ≥ i,
          ((2 : ℂ) *
            ((-1 : ℂ) ^ (i + j : ℕ) *
              a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
                b (j.removeNth <| i.castSucc.removeNth v))) := by
      calc
        ∑ x : Fin (1 + n + 1),
            (-1 : ℤ) ^ (x : ℕ) • (altWedgeAlg (u1 (v1 x)) b) (x.removeNth v1)
            =
            ∑ (i : Fin (n + 1)), ∑ j ≥ i,
              (-1 : ℂ) ^ (i + j : ℕ) *
                (((u1 (v i.castSucc)) (fun _ => v j.succ) -
                    (u1 (v j.succ)) (fun _ => v i.castSucc)) *
                  b (j.removeNth <| i.castSucc.removeNth v)) := by
              simpa [u1, v1, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge_lhs_eq_double_sum
                  (u := u1) (b := b) (v := v1)
        _ =
            ∑ (i : Fin (n + 1)), ∑ j ≥ i,
              ((2 : ℂ) *
                ((-1 : ℂ) ^ (i + j : ℕ) *
                  a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
                    b (j.removeNth <| i.castSucc.removeNth v))) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [hpair (v i.castSucc) (v j.succ)]
              ring
    have hdouble :
        (2 : ℂ) *
            (∑ (i : Fin (n + 1)), ∑ j ≥ i,
              (-1 : ℂ) ^ (i + j : ℕ) *
                a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
                  b (j.removeNth <| i.castSucc.removeNth v)) =
        ∑ x : Fin (1 + n + 1),
          (-1 : ℤ) ^ (x : ℕ) • (altWedgeAlg (u1 (v1 x)) b) (x.removeNth v1) := by
      rw [hsum_to_double]
      simp [Finset.mul_sum, mul_left_comm, mul_comm]
    have hright :
        (fun ω : E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ => ω v1)
            (Eq.mp
              (show E [⋀^Fin ((1 + 1) + n)]→L[ℝ] ℂ = E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ by
                simp [Nat.add_left_comm, Nat.add_comm])
              (formWedge (ContinuousAlternatingMap.alternatizeUncurryFin u1) b)) =
          (2 : ℂ) *
            ((Eq.mp
              (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 2)]→L[ℝ] ℂ by
                simp [Nat.add_comm])
              (formWedge a b)) v) := by
      change
        (Eq.mp
          (show E [⋀^Fin ((1 + 1) + n)]→L[ℝ] ℂ = E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ by
            simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge (ContinuousAlternatingMap.alternatizeUncurryFin u1) b)) v1 =
          (2 : ℂ) *
            ((Eq.mp
              (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 2)]→L[ℝ] ℂ by
                simp [Nat.add_comm])
              (formWedge a b)) v)
      rw [cast_form_apply (h := by simp [Nat.add_left_comm, Nat.add_comm])]
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
      have htwo : ((1 + 1 : ℕ) • a) = (2 : ℝ) • a := by
        ext w
        simp [two_smul]
      rw [htwo]
      rw [formWedge_smul_left]
      rw [cast_form_apply (h := by simp [Nat.add_comm])]
      simp [v1, two_smul, two_mul]
    calc
      (2 : ℂ) *
          (∑ (i : Fin (n + 1)), ∑ j ≥ i,
            (-1 : ℂ) ^ (i + j : ℕ) *
              a (Matrix.vecCons (v i.castSucc) fun _ => v j.succ) *
                b (j.removeNth <| i.castSucc.removeNth v))
          =
          ∑ x : Fin (1 + n + 1),
            (-1 : ℤ) ^ (x : ℕ) • (altWedgeAlg (u1 (v1 x)) b) (x.removeNth v1) := by
            exact hdouble
      _ =
          (fun ω : E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ => ω v1)
            (ContinuousAlternatingMap.alternatizeUncurryFin
              (((ContinuousLinearMap.precompL E formWedgeCLM) u1) b)) := by
            exact hleft_sum.symm
      _ =
          (fun ω : E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ => ω v1)
            (Eq.mp
              (show E [⋀^Fin ((1 + 1) + n)]→L[ℝ] ℂ = E [⋀^Fin (1 + n + 1)]→L[ℝ] ℂ by
                simp [Nat.add_left_comm, Nat.add_comm])
              (formWedge (ContinuousAlternatingMap.alternatizeUncurryFin u1) b)) := by
            exact hpre0
      _ =
          (2 : ℂ) *
            ((Eq.mp
              (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin (n + 2)]→L[ℝ] ℂ by
                simp [Nat.add_comm])
              (formWedge a b)) v) := by
            exact hright
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_left_cancel₀ h2 hpre).symm

private noncomputable def leftMulOneFormCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    E →L[ℝ] (E →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ)) := by
  let Tlin : E →ₗ[ℝ] (E →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ)) :=
    { toFun := fun x => (oneFormToCLM a x) • u
      map_add' := by
        intro x y
        ext z v
        change ((oneFormToCLM a) (x + y)) * ((u z) v) =
          ((oneFormToCLM a) x) * ((u z) v) + ((oneFormToCLM a) y) * ((u z) v)
        rw [map_add, add_mul]
      map_smul' := by
        intro r x
        ext z v
        change ((oneFormToCLM a) (r • x)) * ((u z) v) =
          r • (((oneFormToCLM a) x) * ((u z) v))
        rw [map_smul]
        simp
        ring }
  exact LinearMap.mkContinuous Tlin (‖u‖ * ‖oneFormToCLM a‖) (by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound (Tlin x)
      (show 0 ≤ (‖u‖ * ‖oneFormToCLM a‖) * ‖x‖ by positivity) ?_
    intro y
    calc
      ‖Tlin x y‖ = ‖(oneFormToCLM a x : ℂ) • u y‖ := by rfl
      _ = ‖oneFormToCLM a x‖ * ‖u y‖ := by simpa using norm_smul (oneFormToCLM a x) (u y)
      _ ≤ ‖oneFormToCLM a‖ * ‖x‖ * (‖u‖ * ‖y‖) := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm (oneFormToCLM a) x
        · exact ContinuousLinearMap.le_opNorm u y
      _ = ((‖u‖ * ‖oneFormToCLM a‖) * ‖x‖) * ‖y‖ := by ring)

@[simp] private theorem leftMulOneFormCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x : E) :
    leftMulOneFormCLM a u x = (oneFormToCLM a x) • u := by
  ext v
  simp [leftMulOneFormCLM]

private noncomputable def rightMulOneFormCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    E →L[ℝ] (E →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ)) := by
  let Tlin : E →ₗ[ℝ] (E →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ)) :=
    { toFun := fun x => ContinuousLinearMap.smulRight (oneFormToCLM a) (u x)
      map_add' := by
        intro x y
        ext z v
        simp
      map_smul' := by
        intro r x
        ext z v
        change ((oneFormToCLM a) z) * ((u (r • x)) v) =
          r • (((oneFormToCLM a) z) * ((u x) v))
        rw [map_smul]
        change ((oneFormToCLM a) z) * (((r : ℂ) * ((u x) v))) =
          (r : ℂ) * (((oneFormToCLM a) z) * ((u x) v))
        ring }
  exact LinearMap.mkContinuous Tlin (‖u‖ * ‖oneFormToCLM a‖) (by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound (Tlin x)
      (show 0 ≤ (‖u‖ * ‖oneFormToCLM a‖) * ‖x‖ by positivity) ?_
    intro y
    calc
      ‖Tlin x y‖ = ‖(oneFormToCLM a y : ℂ) • u x‖ := by rfl
      _ = ‖oneFormToCLM a y‖ * ‖u x‖ := by simpa using norm_smul (oneFormToCLM a y) (u x)
      _ ≤ ‖oneFormToCLM a‖ * ‖y‖ * (‖u‖ * ‖x‖) := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm (oneFormToCLM a) y
        · exact ContinuousLinearMap.le_opNorm u x
      _ = ((‖u‖ * ‖oneFormToCLM a‖) * ‖x‖) * ‖y‖ := by ring)

@[simp] private theorem rightMulOneFormCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x : E) :
    rightMulOneFormCLM a u x = ContinuousLinearMap.smulRight (oneFormToCLM a) (u x) := by
  ext v
  simp [rightMulOneFormCLM]

private noncomputable def symmOneFormInnerCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x : E) :
    E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ := by
  let Slin : E →ₗ[ℝ] E [⋀^Fin n]→L[ℝ] ℂ :=
    { toFun := fun y => (oneFormToCLM a x) • u y + (oneFormToCLM a y) • u x
      map_add' := by
        intro y z
        ext v
        rw [map_add, map_add]
        simp [smul_add, add_smul, add_assoc, add_left_comm]
      map_smul' := by
        intro r y
        ext v
        change
          ((oneFormToCLM a x : ℂ) * ((u (r • y)) v) + (oneFormToCLM a (r • y) : ℂ) * ((u x) v)) =
          r • (((oneFormToCLM a x : ℂ) * ((u y) v)) + ((oneFormToCLM a y : ℂ) * ((u x) v)))
        rw [map_smul, map_smul]
        change ((oneFormToCLM a x : ℂ) * (((r : ℂ) * ((u y) v))) +
            (((r : ℂ) * (oneFormToCLM a y : ℂ)) * ((u x) v))) =
          (r : ℂ) * (((oneFormToCLM a x : ℂ) * ((u y) v)) + ((oneFormToCLM a y : ℂ) * ((u x) v)))
        ring }
  exact LinearMap.mkContinuous Slin (2 * (‖oneFormToCLM a‖ * ‖u‖ * ‖x‖)) (by
    intro y
    calc
      ‖Slin y‖ = ‖(oneFormToCLM a x : ℂ) • u y + (oneFormToCLM a y : ℂ) • u x‖ := by rfl
      _ ≤ ‖(oneFormToCLM a x : ℂ) • u y‖ + ‖(oneFormToCLM a y : ℂ) • u x‖ := by
        exact norm_add_le _ _
      _ = ‖oneFormToCLM a x‖ * ‖u y‖ + ‖oneFormToCLM a y‖ * ‖u x‖ := by
        simp [norm_smul]
      _ ≤ (‖oneFormToCLM a‖ * ‖x‖) * (‖u‖ * ‖y‖) +
            (‖oneFormToCLM a‖ * ‖y‖) * (‖u‖ * ‖x‖) := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm (oneFormToCLM a) x
        · exact ContinuousLinearMap.le_opNorm u y
        · exact ContinuousLinearMap.le_opNorm (oneFormToCLM a) y
        · exact ContinuousLinearMap.le_opNorm u x
      _ = (2 * (‖oneFormToCLM a‖ * ‖u‖ * ‖x‖)) * ‖y‖ := by ring)

@[simp] private theorem symmOneFormInnerCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x y : E) :
    symmOneFormInnerCLM a u x y = (oneFormToCLM a x) • u y + (oneFormToCLM a y) • u x := by
  ext v
  simp [symmOneFormInnerCLM]

private noncomputable def symmOneFormCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    E →L[ℝ] (E →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ)) := by
  let Tlin : E →ₗ[ℝ] (E →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ)) :=
    { toFun := symmOneFormInnerCLM a u
      map_add' := by
        intro x z
        ext y v
        simp_rw [symmOneFormInnerCLM_apply]
        rw [map_add, map_add]
        simp [smul_add, add_smul, add_assoc, add_left_comm]
      map_smul' := by
        intro r x
        ext y v
        change
          ((oneFormToCLM a (r • x) : ℂ) * ((u y) v) + (oneFormToCLM a y : ℂ) * ((u (r • x)) v)) =
          r • (((oneFormToCLM a x : ℂ) * ((u y) v)) + ((oneFormToCLM a y : ℂ) * ((u x) v)))
        rw [map_smul, map_smul]
        change ((((r : ℂ) * (oneFormToCLM a x : ℂ)) * ((u y) v)) +
            ((oneFormToCLM a y : ℂ) * (((r : ℂ) * ((u x) v))))) =
          (r : ℂ) * (((oneFormToCLM a x : ℂ) * ((u y) v)) + ((oneFormToCLM a y : ℂ) * ((u x) v)))
        ring }
  exact LinearMap.mkContinuous Tlin (2 * (‖oneFormToCLM a‖ * ‖u‖)) (by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound (Tlin x)
      (show 0 ≤ (2 * (‖oneFormToCLM a‖ * ‖u‖)) * ‖x‖ by positivity) ?_
    intro y
    calc
      ‖Tlin x y‖ = ‖(oneFormToCLM a x : ℂ) • u y + (oneFormToCLM a y : ℂ) • u x‖ := by
        change
          ‖symmOneFormInnerCLM a u x y‖ =
            ‖(oneFormToCLM a x : ℂ) • u y + (oneFormToCLM a y : ℂ) • u x‖
        rw [symmOneFormInnerCLM_apply]
      _ ≤ ‖(oneFormToCLM a x : ℂ) • u y‖ + ‖(oneFormToCLM a y : ℂ) • u x‖ := by
        exact norm_add_le _ _
      _ = ‖oneFormToCLM a x‖ * ‖u y‖ + ‖oneFormToCLM a y‖ * ‖u x‖ := by
        simp [norm_smul]
      _ ≤ (‖oneFormToCLM a‖ * ‖x‖) * (‖u‖ * ‖y‖) +
            (‖oneFormToCLM a‖ * ‖y‖) * (‖u‖ * ‖x‖) := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm (oneFormToCLM a) x
        · exact ContinuousLinearMap.le_opNorm u y
        · exact ContinuousLinearMap.le_opNorm (oneFormToCLM a) y
        · exact ContinuousLinearMap.le_opNorm u x
      _ = ((2 * (‖oneFormToCLM a‖ * ‖u‖)) * ‖x‖) * ‖y‖ := by ring)

@[simp] private theorem symmOneFormCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x y : E) :
    symmOneFormCLM a u x y = (oneFormToCLM a x) • u y + (oneFormToCLM a y) • u x := by
  ext v
  simp [symmOneFormCLM, symmOneFormInnerCLM_apply]

private theorem cast_clm_apply_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n = m) (L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x : E) :
    (Eq.mp (show (E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) = (E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℂ) by
      cases h
      rfl) L) x =
      Eq.mp (show (E [⋀^Fin n]→L[ℝ] ℂ) = (E [⋀^Fin m]→L[ℝ] ℂ) by
        cases h
        rfl) (L x) := by
  cases h
  rfl

private theorem alternatizeUncurryFin_leftMulOneFormCLM_eq_formWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
  ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
        (leftMulOneFormCLM a u)) =
    Eq.mp
      (by simp [Nat.add_comm])
      (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) := by
  have hcomp :
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          (leftMulOneFormCLM a u)) =
        ContinuousLinearMap.smulRight (oneFormToCLM a)
          (ContinuousAlternatingMap.alternatizeUncurryFin u) := by
    ext x v
    simp [leftMulOneFormCLM_apply, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  rw [hcomp]
  exact alternatizeUncurryFin_smulRight_oneForm_eq_formWedge (a := a)
    (b := ContinuousAlternatingMap.alternatizeUncurryFin u)

private theorem alternatizeUncurryFin_rightMulOneFormCLM_eq_precompR {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp (rightMulOneFormCLM a u)) =
    ContinuousAlternatingMap.alternatizeUncurryFin
      (Eq.mp
        (show (E →L[ℝ] E [⋀^Fin (1 + n)]→L[ℝ] ℂ) = (E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℂ) by
          simpa using congrArg (fun k => E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ) (Nat.add_comm 1 n))
        (ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a u)) := by
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp_rw [ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    rightMulOneFormCLM_apply]
  simp_rw [alternatizeUncurryFin_smulRight_oneForm_eq_formWedge]
  simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply]
  refine Finset.sum_congr rfl ?_
  intro i hi
  congr 1
  rw [cast_clm_apply_nat (h := Nat.add_comm 1 n) ((formWedgeCLM a).comp u) (v i)]
  rw [cast_form_apply (h := Nat.add_comm 1 n)]
  rw [ContinuousLinearMap.comp_apply, formWedgeCLM_apply]
  rw [cast_form_apply (h := Nat.add_comm 1 n)]

private theorem alternatizeUncurryFin_precompR_formWedgeCLM_one_add_formWedge_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    Eq.mp
      (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
        simp [Nat.add_left_comm, Nat.add_comm])
      (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) +
    ContinuousAlternatingMap.alternatizeUncurryFin
      (Eq.mp
        (show (E →L[ℝ] E [⋀^Fin (1 + n)]→L[ℝ] ℂ) = (E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℂ) by
          simpa using congrArg (fun k => E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ) (Nat.add_comm 1 n))
        (ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a u)) = 0 := by
  have hsymm : ∀ x y, symmOneFormCLM a u x y = symmOneFormCLM a u y x := by
    intro x y
    ext v
    simp [symmOneFormCLM_apply, add_comm]
  have hzero :
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          (symmOneFormCLM a u)) = 0 := by
    exact ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      hsymm
  have hinner :
      ∀ x,
        ContinuousAlternatingMap.alternatizeUncurryFin ((symmOneFormCLM a u) x) =
          ContinuousAlternatingMap.alternatizeUncurryFin ((leftMulOneFormCLM a u) x) +
          ContinuousAlternatingMap.alternatizeUncurryFin ((rightMulOneFormCLM a u) x) := by
    intro x
    ext w
    change ContinuousAlternatingMap.alternatizeUncurryFin ((symmOneFormCLM a u) x) w =
      ContinuousAlternatingMap.alternatizeUncurryFin ((leftMulOneFormCLM a u) x) w +
        ContinuousAlternatingMap.alternatizeUncurryFin ((rightMulOneFormCLM a u) x) w
    repeat rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [symmOneFormCLM_apply, leftMulOneFormCLM_apply, rightMulOneFormCLM_apply,
      ContinuousLinearMap.smul_apply, Pi.smul_apply]
  have hsplit :
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp (symmOneFormCLM a u)) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp (leftMulOneFormCLM a u)) +
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          (rightMulOneFormCLM a u)) := by
    ext v
    change
      (ContinuousAlternatingMap.alternatizeUncurryFin
          ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp (symmOneFormCLM a u))) v =
        (ContinuousAlternatingMap.alternatizeUncurryFin
            ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
              (leftMulOneFormCLM a u))) v +
          (ContinuousAlternatingMap.alternatizeUncurryFin
            ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
              (rightMulOneFormCLM a u))) v
    repeat rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hi' := congrArg (fun F => F (i.removeNth v)) (hinner (v i))
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z => ((-1 : ℂ) ^ (i : ℕ)) * z) hi'
  have hsplit0 :
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp (leftMulOneFormCLM a u)) +
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).comp
          (rightMulOneFormCLM a u)) = 0 := by
    rw [← hsplit]
    exact hzero
  rw [alternatizeUncurryFin_leftMulOneFormCLM_eq_formWedge,
    alternatizeUncurryFin_rightMulOneFormCLM_eq_precompR] at hsplit0
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsplit0

private theorem alternatizeUncurryFin_precompR_formWedgeCLM_one_eq_neg_formWedge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    Eq.mp
      (show (E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
        simpa [Nat.add_assoc] using
          congrArg (fun k => E [⋀^Fin (k + 1)]→L[ℝ] ℂ) (Nat.add_comm 1 n))
      (ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a) u)) =
    -Eq.mp
      (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
        simp [Nat.add_left_comm, Nat.add_comm])
      (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) := by
  have hcastL :=
    alternatizeUncurryFin_cast (h := Nat.add_comm 1 n)
      ((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a) u)
  have hzero :=
    alternatizeUncurryFin_precompR_formWedgeCLM_one_add_formWedge_eq_zero (a := a) (u := u)
  have hzero' :
      Eq.mp
        (show (E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
          simpa [Nat.add_assoc] using
            congrArg (fun k => E [⋀^Fin (k + 1)]→L[ℝ] ℂ) (Nat.add_comm 1 n))
        (ContinuousAlternatingMap.alternatizeUncurryFin
          ((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a) u)) +
      Eq.mp
        (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
          simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) = 0 := by
    calc
      Eq.mp
          (show (E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
            simpa [Nat.add_assoc] using
              congrArg (fun k => E [⋀^Fin (k + 1)]→L[ℝ] ℂ) (Nat.add_comm 1 n))
          (ContinuousAlternatingMap.alternatizeUncurryFin
            ((ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a) u)) +
        Eq.mp
          (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
            simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) =
          ContinuousAlternatingMap.alternatizeUncurryFin
              (Eq.mp
                (show (E →L[ℝ] E [⋀^Fin (1 + n)]→L[ℝ] ℂ) =
                    (E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] ℂ) by
                  simpa using congrArg (fun k => E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ)
                    (Nat.add_comm 1 n))
                (ContinuousLinearMap.precompR E (formWedgeCLM (m := 1) (n := n)) a u)) +
            Eq.mp
              (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
                simp [Nat.add_left_comm, Nat.add_comm])
              (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) := by
        exact congrArg
          (fun z =>
            z +
              Eq.mp
                (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
                  simp [Nat.add_left_comm, Nat.add_comm])
                (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)))
          hcastL.symm
      _ = 0 := by
        simpa [add_comm] using hzero
  exact eq_neg_of_add_eq_zero_left hzero'

theorem extDeriv_formWedge_const_left_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {a : E [⋀^Fin 1]→L[ℝ] ℂ} {β : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) :
    extDeriv (fun x => formWedge a (β x)) =
      fun x => -Eq.mp (by simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge a (extDeriv β x)) := by
  funext x
  have hβ' : HasFDerivAt β (fderiv ℝ β x) x :=
    (hβ.differentiable (by simp) x).hasFDerivAt
  have hfw : HasFDerivAt (fun y => formWedge a (β y))
      ((formWedgeCLM (m := 1) (n := n)).precompR E a (fderiv ℝ β x)) x := by
    simpa using ((formWedgeCLM (m := 1) (n := n) a).hasFDerivAt.comp x hβ')
  ext v
  rw [extDeriv, hfw.fderiv]
  let w : Fin (n + 1 + 1) → E := fun i =>
    v (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i)
  have hnegEval := congrArg (fun ω => ω w)
    (alternatizeUncurryFin_precompR_formWedgeCLM_one_eq_neg_formWedge
      (a := a) (u := fderiv ℝ β x))
  have hwL :
      (Eq.mp
        (show (E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
          simpa [Nat.add_assoc] using
            congrArg (fun k => E [⋀^Fin (k + 1)]→L[ℝ] ℂ) (Nat.add_comm 1 n))
        (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompR E formWedgeCLM) a) (fderiv ℝ β x)))) w =
      (ContinuousAlternatingMap.alternatizeUncurryFin
        (((ContinuousLinearMap.precompR E formWedgeCLM) a) (fderiv ℝ β x))) v := by
    rw [cast_form_apply (h := by simp [Nat.add_left_comm, Nat.add_comm])]
    simp [w]
  have hwR :
      (Eq.mp
        (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
          simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ β x)))) w =
      (formWedge a (extDeriv β x)) v := by
    rw [cast_form_apply (h := by simp [Nat.add_left_comm, Nat.add_comm])]
    simp [w, extDeriv]
  calc
    (ContinuousAlternatingMap.alternatizeUncurryFin
        (((ContinuousLinearMap.precompR E formWedgeCLM) a) (fderiv ℝ β x))) v =
      (Eq.mp
        (show (E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
          simpa [Nat.add_assoc] using
            congrArg (fun k => E [⋀^Fin (k + 1)]→L[ℝ] ℂ) (Nat.add_comm 1 n))
        (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompR E formWedgeCLM) a) (fderiv ℝ β x)))) w := hwL.symm
    _ =
      (-Eq.mp
        (show (E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) = (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] ℂ) by
          simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ β x)))) w := hnegEval
    _ = -(formWedge a (extDeriv β x)) v := by
      simpa using congrArg Neg.neg hwR

private noncomputable abbrev formWedgeCurryLeftTwoTarget {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 2]→L[ℝ] ℂ) (β : E → E [⋀^Fin n]→L[ℝ] ℂ)
    (x : E) (v : Fin ((1 + n) + 1) → E) : ℂ :=
  (2 : ℂ) *
      (Eq.mp
        (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
          simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge a (β x))) v -
    (Eq.mp
      (show E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
        simp [Nat.add_left_comm, Nat.add_comm])
      (formWedge (a.curryLeft x) (extDeriv β x))) v

set_option maxHeartbeats 250000 in
-- The cast-heavy bilinear split below triggers expensive elaboration at the default heartbeat cap.
private theorem extDeriv_formWedge_curryLeft_two_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 2]→L[ℝ] ℂ) {β : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) (x : E) (v : Fin ((1 + n) + 1) → E) :
    extDeriv (fun y => formWedge (a.curryLeft y) (β y)) x v =
      formWedgeCurryLeftTwoTarget a β x v := by
  have hβ' : HasFDerivAt β (fderiv ℝ β x) x :=
    (hβ.differentiable (by simp) x).hasFDerivAt
  have ha' : HasFDerivAt (fun y => a.curryLeft y) a.curryLeft x := by
    simpa using a.curryLeft.hasFDerivAt
  have hfw : HasFDerivAt (fun y => formWedge (a.curryLeft y) (β y))
      ((((formWedgeCLM (m := 1) (n := n)).precompR E (a.curryLeft x)) (fderiv ℝ β x)) +
        (((formWedgeCLM (m := 1) (n := n)).precompL E a.curryLeft) (β x))) x := by
    simpa using
      (formWedgeCLM (m := 1) (n := n)).hasFDerivAt_of_bilinear ha' hβ'
  have hright :
      (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompR E formWedgeCLM) (a.curryLeft x)) (fderiv ℝ β x))) v =
        (-Eq.mp
          (show E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
            simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge (a.curryLeft x) (extDeriv β x))) v := by
    have hfwR : HasFDerivAt (fun y => formWedge (a.curryLeft x) (β y))
        (((formWedgeCLM (m := 1) (n := n)).precompR E (a.curryLeft x)) (fderiv ℝ β x)) x := by
      simpa using ((formWedgeCLM (m := 1) (n := n) (a.curryLeft x)).hasFDerivAt.comp x hβ')
    calc
      (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompR E formWedgeCLM) (a.curryLeft x)) (fderiv ℝ β x))) v =
        extDeriv (fun y => formWedge (a.curryLeft x) (β y)) x v := by
          rw [extDeriv, hfwR.fderiv]
      _ = (-Eq.mp
          (show E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
            simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge (a.curryLeft x) (extDeriv β x))) v := by
          simpa using
            congrArg (fun f => f x v)
              (extDeriv_formWedge_const_left_one (a := a.curryLeft x) (β := β) hβ)
  have htwo : ((1 + 1 : ℕ) • a) = (2 : ℝ) • a := by
    ext w
    simp [two_smul]
  have hdegN : 2 + n = (1 + n) + 1 := by
    simp [Nat.add_left_comm, Nat.add_comm]
  have hdeg :
      E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ := by
    simpa using congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ) hdegN
  have hleft0 :
      (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompL E formWedgeCLM) a.curryLeft) (β x))) v =
        (Eq.mp hdeg (formWedge ((1 + 1 : ℕ) • a) (β x))) v := by
    exact congrArg (fun ω => ω v)
      (by
        rw [alternatizeUncurryFin_precompL_formWedgeCLM_one_eq_formWedge]
        rw [ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft] :
          ContinuousAlternatingMap.alternatizeUncurryFin
              (((ContinuousLinearMap.precompL E formWedgeCLM) a.curryLeft) (β x)) =
            Eq.mp hdeg (formWedge ((1 + 1 : ℕ) • a) (β x)))
  have hleft1 :
      (Eq.mp
        (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
          simp [Nat.add_left_comm, Nat.add_comm])
        (formWedge ((1 + 1 : ℕ) • a) (β x))) v =
        (2 : ℂ) *
          (Eq.mp
            (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
              simp [Nat.add_left_comm, Nat.add_comm])
            (formWedge a (β x))) v := by
    have hscalarForm :
        Eq.mp
          (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
            simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge ((1 + 1 : ℕ) • a) (β x)) =
        (2 : ℂ) •
          Eq.mp
            (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
              simp [Nat.add_left_comm, Nat.add_comm])
            (formWedge a (β x)) := by
      rw [htwo, formWedge_smul_left]
      ext w
      rw [cast_form_apply (h := by simp [Nat.add_left_comm, Nat.add_comm])]
      change
        (2 : ℂ) •
            ((formWedge a (β x))
              (fun i => w (Fin.cast (by simp [Nat.add_left_comm, Nat.add_comm]) i))) =
          (2 : ℂ) •
            ((Eq.mp
              (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
                simp [Nat.add_left_comm, Nat.add_comm])
              (formWedge a (β x))) w)
      rw [cast_form_apply (h := by simp [Nat.add_left_comm, Nat.add_comm])]
    simpa [smul_eq_mul] using congrArg (fun ω => ω v) hscalarForm
  have hleft :
      (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompL E formWedgeCLM) a.curryLeft) (β x))) v =
        (2 : ℂ) *
          (Eq.mp
            (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
              simp [Nat.add_left_comm, Nat.add_comm])
            (formWedge a (β x))) v := by
    exact hleft0.trans hleft1
  rw [extDeriv, hfw.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_add]
  change
      (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompR E formWedgeCLM) (a.curryLeft x)) (fderiv ℝ β x))) v +
        (ContinuousAlternatingMap.alternatizeUncurryFin
          (((ContinuousLinearMap.precompL E formWedgeCLM) a.curryLeft) (β x))) v =
      formWedgeCurryLeftTwoTarget a β x v
  rw [hleft, hright]
  simp [formWedgeCurryLeftTwoTarget, sub_eq_add_neg, add_comm]

private theorem extDeriv_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ω : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hω : ContDiff ℝ ((⊤ : ℕ∞)) ω) :
    ContDiff ℝ ((⊤ : ℕ∞)) (extDeriv ω) := by
  unfold extDeriv
  simpa using
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp
      (hω.fderiv_right (m := ((⊤ : ℕ∞))) (by simp))

private theorem extDeriv_cast_fun {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n = m) (ω : E → E [⋀^Fin n]→L[ℝ] ℂ) :
    extDeriv
      (cast
        (by
          cases h
          rfl : (E → E [⋀^Fin n]→L[ℝ] ℂ) = (E → E [⋀^Fin m]→L[ℝ] ℂ))
        ω) =
      cast
        (by
          cases h
          rfl : (E → E [⋀^Fin (n + 1)]→L[ℝ] ℂ) =
            (E → E [⋀^Fin (m + 1)]→L[ℝ] ℂ))
        (extDeriv ω) := by
  funext x
  unfold extDeriv
  cases h
  rfl

private theorem extDeriv_clm_eq_alternatizeUncurryFin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) (x : E) :
    extDeriv (fun y => L y) x = ContinuousAlternatingMap.alternatizeUncurryFin L := by
  rw [extDeriv]
  exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin L.hasFDerivAt.fderiv

private theorem contDiff_cast_fun {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : WithTop ℕ∞} {n m : ℕ} (h : n = m)
    {ω : X → E [⋀^Fin n]→L[ℝ] ℂ} (hω : ContDiff ℝ s ω) :
    ContDiff ℝ s
      (cast
        (by
          cases h
          rfl : (X → E [⋀^Fin n]→L[ℝ] ℂ) = (X → E [⋀^Fin m]→L[ℝ] ℂ))
        ω) := by
  cases h
  simpa using hω

private theorem extDeriv_formWedge_curryLeft_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 2]→L[ℝ] ℂ) {β : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) :
    extDeriv (fun y => formWedge (a.curryLeft y) (β y)) =
      fun x =>
        (2 : ℝ) •
          Eq.mp
            (show E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
              simp [Nat.add_left_comm, Nat.add_comm])
            (formWedge a (β x)) -
        Eq.mp
          (show E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ by
            simp [Nat.add_left_comm, Nat.add_comm])
          (formWedge (a.curryLeft x) (extDeriv β x)) := by
  funext x
  ext v
  simpa [formWedgeCurryLeftTwoTarget, sub_eq_add_neg, smul_eq_mul] using
    extDeriv_formWedge_curryLeft_two_apply a hβ x v

theorem extDeriv_formWedge_const_left_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {a : E [⋀^Fin 2]→L[ℝ] ℂ} {β : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞)) β) :
    extDeriv
      (cast
        (by
          simp [Nat.add_left_comm, Nat.add_comm] :
            (E → E [⋀^Fin (2 + n)]→L[ℝ] ℂ) =
              (E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ))
        (fun x => formWedge a (β x))) =
      cast
        (by
          simp [Nat.add_left_comm, Nat.add_comm] :
            (E → E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ) =
              (E → E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ))
        (fun x => formWedge a (extDeriv β x)) := by
  let G :
      E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ :=
    cast
      (by
        simp [Nat.add_left_comm, Nat.add_comm] :
          (E → E [⋀^Fin (2 + n)]→L[ℝ] ℂ) = (E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ))
      (fun x => formWedge a (β x))
  let H :
      E → E [⋀^Fin (1 + n)]→L[ℝ] ℂ :=
    fun x => formWedge (m := 1) (n := n) (a.curryLeft x) (β x)
  let K :
      E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ :=
    cast
      (by
        simp [Nat.add_left_comm, Nat.add_comm] :
          (E → E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) =
            (E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ))
      (fun x => formWedge (m := 1) (n := n + 1) (a.curryLeft x) (extDeriv β x))
  let G' :
      E → E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ :=
    cast
      (by
        simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] :
          (E → E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ) =
            (E → E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ))
      (fun x => formWedge a (extDeriv β x))
  have hβd : ContDiff ℝ ((⊤ : ℕ∞)) (extDeriv β) := extDeriv_contDiff hβ
  have hH_smooth : ContDiff ℝ ((⊤ : ℕ∞)) H := by
    simpa [H] using
      (isBoundedBilinearMap_formWedge.contDiff.comp₂ a.curryLeft.contDiff hβ)
  have hG_smooth : ContDiff ℝ ((⊤ : ℕ∞)) G := by
    refine contDiff_cast_fun
      (h := by simp [Nat.add_left_comm, Nat.add_comm]) ?_
    simpa using
      (isBoundedBilinearMap_formWedge.contDiff.comp₂
        (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞)) fun _ : E => a) hβ)
  have hK0_smooth : ContDiff ℝ ((⊤ : ℕ∞)) (fun x => formWedge (a.curryLeft x) (extDeriv β x)) := by
    simpa using
      (isBoundedBilinearMap_formWedge.contDiff.comp₂ a.curryLeft.contDiff hβd)
  have hK_smooth : ContDiff ℝ ((⊤ : ℕ∞)) K := by
    exact contDiff_cast_fun
      (h := by simp [Nat.add_left_comm, Nat.add_comm]) hK0_smooth
  have hHsplit :
      extDeriv H = fun x => (2 : ℝ) • G x - cast
        (by
          cases Nat.add_assoc 1 n 1
          rfl :
            (E → E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℂ) =
              (E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ))
        (fun x => formWedge (a.curryLeft x) (extDeriv β x)) x := by
    funext x
    have hGx :
        G x =
          cast
            (by
              simp [Nat.add_left_comm, Nat.add_comm] :
                E [⋀^Fin (2 + n)]→L[ℝ] ℂ = E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ)
            (formWedge a (β x)) := by
      dsimp [G]
      rw [cast_form_fun_apply
        (h := by omega)
        (ω := fun x => formWedge a (β x)) (x := x)]
    rw [hGx, cast_form_fun_apply
      (h := by rw [Nat.add_assoc])
      (ω := fun x => formWedge (a.curryLeft x) (extDeriv β x)) (x := x)]
    simpa [H, sub_eq_add_neg] using
      congrArg (fun f => f x) (extDeriv_formWedge_curryLeft_two (a := a) hβ)
  have hHsplit' :
      extDeriv H = fun x => (2 : ℝ) • G x - K x := by
    simpa [K] using hHsplit
  have hddH : extDeriv (extDeriv H) = 0 := by
    simpa using
      (extDeriv_extDeriv hH_smooth (by
        have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
          exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
        simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
  have hβdd_zero : extDeriv (extDeriv β) = 0 := by
    simpa using
      (extDeriv_extDeriv hβ (by
        have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
          exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by simp)
        simpa using h : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
  have hKsplit :
      extDeriv (fun x => formWedge (a.curryLeft x) (extDeriv β x)) =
        fun x => (2 : ℝ) • G' x := by
    funext x
    have hzero : extDeriv (extDeriv β) x = 0 := by
      simpa using congrArg (fun f => f x) hβdd_zero
    have htmp := congrArg (fun f => f x) <|
      extDeriv_formWedge_curryLeft_two (a := a) (β := extDeriv β) hβd
    have hG'x :
        G' x =
          cast
            (by
              simp [Nat.add_left_comm, Nat.add_comm] :
                E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ = E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ)
            (formWedge a (extDeriv β x)) := by
      dsimp [G']
      rw [cast_form_fun_apply
        (h := by omega)
        (ω := fun x => formWedge a (extDeriv β x)) (x := x)]
    rw [hG'x]
    have hW0 :
        formWedge (a.curryLeft x)
          (0 : E [⋀^Fin (n + 2)]→L[ℝ] ℂ) = 0 := by
      rw [← zero_smul ℝ (0 : E [⋀^Fin (n + 2)]→L[ℝ] ℂ), formWedge_smul_right]
      simp
    simpa [sub_eq_add_neg, hzero, hW0] using htmp
  have hKcast :
      extDeriv K =
        cast
          (by
            simp [Nat.add_left_comm, Nat.add_comm] :
              (E → E [⋀^Fin ((1 + (n + 1)) + 1)]→L[ℝ] ℂ) =
                (E → E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ))
          (extDeriv (fun x => formWedge (a.curryLeft x) (extDeriv β x))) := by
    dsimp [K]
  have hKsplit' :
      extDeriv K = fun x => (2 : ℝ) • G' x := by
    rw [hKcast]
    simpa using hKsplit
  funext x
  have hx0 : extDeriv (extDeriv H) x = 0 := by
    simpa using congrArg (fun f => f x) hddH
  rw [hHsplit'] at hx0
  have hsum :
      extDeriv (fun y => (2 : ℝ) • G y - K y) x =
        (2 : ℝ) • extDeriv G x - extDeriv K x := by
    have hfun :
        (fun y => (2 : ℝ) • G y - K y) = fun y => (2 : ℝ) • G y + (-1 : ℝ) • K y := by
      funext y
      simp [sub_eq_add_neg]
    have hsmulG : extDeriv (fun y => (2 : ℝ) • G y) x = (2 : ℝ) • extDeriv G x := by
      simpa using (extDeriv_smul (x := x) (2 : ℝ) G)
    have hsmulK : extDeriv (fun y => (-1 : ℝ) • K y) x = (-1 : ℝ) • extDeriv K x := by
      simpa using (extDeriv_smul (x := x) (-1 : ℝ) K)
    rw [hfun]
    rw [extDeriv_fun_add ((hG_smooth.const_smul (2 : ℝ)).differentiable (by simp) x)
      ((hK_smooth.const_smul (-1 : ℝ)).differentiable (by simp) x)]
    rw [hsmulG, hsmulK]
    simp [sub_eq_add_neg]
  rw [hsum] at hx0
  rw [hKsplit'] at hx0
  have hz : (2 : ℝ) • (extDeriv G x - G' x) = 0 := by
    simpa [smul_sub, sub_eq_add_neg] using hx0
  have hEqG : extDeriv G x = G' x := by
    have hz' : extDeriv G x - G' x = 0 := by
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    exact sub_eq_zero.mp hz'
  simpa [G, G'] using hEqG

theorem alternatizeUncurryFin_precompR_formWedgeCLM_two_eq_formWedge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : E [⋀^Fin 2]→L[ℝ] ℂ) (u : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℂ) :
    Eq.mp
      (show E [⋀^Fin (2 + n + 1)]→L[ℝ] ℂ = E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ by
        simp [Nat.add_left_comm, Nat.add_comm])
      (ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousLinearMap.precompR E (formWedgeCLM (m := 2) (n := n)) a) u)) =
    cast
      (by
        simp [Nat.add_left_comm, Nat.add_comm])
      (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) := by
  let L : E →L[ℝ] E [⋀^Fin (2 + n)]→L[ℝ] ℂ :=
    (ContinuousLinearMap.precompR E (formWedgeCLM (m := 2) (n := n)) a) u
  have hmain :
      extDeriv
        (cast
          (by
            simp [Nat.add_left_comm, Nat.add_comm] :
              (E → E [⋀^Fin (2 + n)]→L[ℝ] ℂ) = (E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ))
          (fun x => L x))
        (0 : E) =
      (cast
        (by
          simp [Nat.add_left_comm, Nat.add_comm] :
            (E → E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ) =
              (E → E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ))
        (fun x => formWedge a (extDeriv (fun y => u y) x)))
        (0 : E) := by
    simpa [L, ContinuousLinearMap.precompR_apply, formWedgeCLM_apply] using
      congrArg (fun f => f (0 : E))
        (extDeriv_formWedge_const_left_two (a := a) (β := fun y => u y) u.contDiff)
  have hL :
      extDeriv
        (cast
          (by
            simp [Nat.add_left_comm, Nat.add_comm] :
              (E → E [⋀^Fin (2 + n)]→L[ℝ] ℂ) = (E → E [⋀^Fin ((1 + n) + 1)]→L[ℝ] ℂ))
          (fun x => L x))
        (0 : E) =
      cast
        (by
          simp [Nat.add_left_comm, Nat.add_comm] :
            E [⋀^Fin ((2 + n) + 1)]→L[ℝ] ℂ = E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ)
        (ContinuousAlternatingMap.alternatizeUncurryFin L) := by
    have hcast := congrArg (fun f => f (0 : E))
      (extDeriv_cast_fun
        (h := show 2 + n = ((1 + n) + 1) by simp [Nat.add_left_comm, Nat.add_comm])
        (ω := fun x => L x))
    simpa [cast_form_fun_apply, extDeriv_clm_eq_alternatizeUncurryFin,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcast
  have hdegR : 2 + (n + 1) = (((1 + n) + 1) + 1) := by
    calc
      2 + (n + 1) = (2 + n) + 1 := by rw [Nat.add_assoc]
      _ = (((1 + n) + 1) + 1) := by
        simp [Nat.add_left_comm, Nat.add_comm]
  have hEqRf :
      (E → E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ) =
        (E → E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ) :=
    congrArg (fun k => E → E [⋀^Fin k]→L[ℝ] ℂ) hdegR
  have hEqR :
      E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ =
        E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ :=
    congrArg (fun k => E [⋀^Fin k]→L[ℝ] ℂ) hdegR
  have hR :
      (cast
        hEqRf
        (fun x => formWedge a (extDeriv (fun y => u y) x)))
        (0 : E) =
      cast hEqR (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u)) := by
    have hcastR :
        (cast hEqRf (fun x => formWedge a (extDeriv (fun y => u y) x))) (0 : E) =
          cast hEqR (formWedge a (extDeriv (fun y => u y) (0 : E))) := by
      simpa [hEqRf, hEqR] using
        (cast_form_fun_apply (h := hdegR)
          (ω := fun x => formWedge a (extDeriv (fun y => u y) x)) (x := (0 : E)))
    rw [hcastR]
    exact congrArg (cast hEqR) <|
      congrArg (formWedge a)
        (extDeriv_clm_eq_alternatizeUncurryFin (L := u) (x := (0 : E)))
  rw [hL, hR] at hmain
  change
    Eq.mp
      (show E [⋀^Fin (2 + n + 1)]→L[ℝ] ℂ = E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ by
        simp [Nat.add_left_comm, Nat.add_comm])
      (ContinuousAlternatingMap.alternatizeUncurryFin L) =
    cast
      (by
        simp [Nat.add_left_comm, Nat.add_comm] :
          E [⋀^Fin (2 + (n + 1))]→L[ℝ] ℂ = E [⋀^Fin (((1 + n) + 1) + 1)]→L[ℝ] ℂ)
      (formWedge a (ContinuousAlternatingMap.alternatizeUncurryFin u))
  simpa [L, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmain


theorem ContDiff.formWedge {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {s : WithTop ℕ∞}
    {a : X → E [⋀^Fin m]→L[ℝ] ℂ} {b : X → E [⋀^Fin n]→L[ℝ] ℂ}
    (ha : ContDiff ℝ s a) (hb : ContDiff ℝ s b) :
    ContDiff ℝ s (fun x => formWedge (a x) (b x)) := by
  exact isBoundedBilinearMap_formWedge.contDiff.comp₂ ha hb

@[simp] theorem formWedge_zero_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    formWedge (0 : E [⋀^Fin m]→L[ℝ] ℂ) b = 0 := by
  rw [← zero_smul ℝ (0 : E [⋀^Fin m]→L[ℝ] ℂ), formWedge_smul_left]
  exact zero_smul ℝ (formWedge (0 : E [⋀^Fin m]→L[ℝ] ℂ) b)

@[simp] theorem formWedge_zero_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (a : E [⋀^Fin m]→L[ℝ] ℂ) :
    formWedge a (0 : E [⋀^Fin n]→L[ℝ] ℂ) = 0 := by
  rw [← zero_smul ℝ (0 : E [⋀^Fin n]→L[ℝ] ℂ), formWedge_smul_right]
  exact zero_smul ℝ (formWedge a (0 : E [⋀^Fin n]→L[ℝ] ℂ))

theorem IsZPhasePeriodicForm.formWedge {q m n : ℕ}
    {a : PhaseSlice q → PhaseSlice q [⋀^Fin m]→L[ℝ] ℂ}
    {b : PhaseSlice q → PhaseSlice q [⋀^Fin n]→L[ℝ] ℂ}
    (ha : IsZPhasePeriodicForm a) (hb : IsZPhasePeriodicForm b) :
    IsZPhasePeriodicForm (fun x => formWedge (a x) (b x)) := by
  intro n' m' p
  simp [ha n' m' p, hb n' m' p]

private noncomputable def stdSymplecticSeedPow (q : ℕ) :
    ∀ k : ℕ, MultilinearMap ℝ (fun _ : Fin (2 * k) => PhaseSlice q) ℂ
  | 0 => MultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => PhaseSlice q) (1 : ℂ)
  | k + 1 =>
      by
        simpa [Nat.mul_add, Nat.add_comm] using
          (LinearMap.mul' ℝ ℂ).compMultilinearMap
            (((stdSymplecticSeedPow q k).domCoprod
                (stdSymplecticMultilinear q).toMultilinearMap).domDomCongr
              (finSumFinEquiv : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * k + 2))
  )

@[simp] private theorem stdSymplecticSeedPow_apply (q : ℕ) :
    ∀ k : ℕ, ∀ v : Fin (2 * k) → PhaseSlice q,
      stdSymplecticSeedPow q k v =
        ∏ j : Fin k,
          stdSymplecticSeed q (v (phaseInterleavedIndexMap k (Sum.inl j)))
            (v (phaseInterleavedIndexMap k (Sum.inr j)))
  | 0, v => by
      rfl
  | k + 1, v => by
      rw [stdSymplecticSeedPow]
      simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
        MultilinearMap.domCoprod_apply]
      rw [stdSymplecticSeedPow_apply q k]
      rw [Fin.prod_univ_castSucc]
      rw [LinearMap.mul'_apply]
      have hlast :
          (stdSymplecticMultilinear q).toMultilinearMap
              (fun i₂ : Fin 2 => v (finSumFinEquiv (Sum.inr i₂))) =
            stdSymplecticSeed q
              (v (phaseInterleavedIndexMap (k + 1) (Sum.inl (Fin.last k))))
              (v (phaseInterleavedIndexMap (k + 1) (Sum.inr (Fin.last k)))) := by
        change
          stdSymplecticSeed q (v (Fin.natAdd (2 * k) 0))
            (v (Fin.natAdd (2 * k) 1)) =
              stdSymplecticSeed q
                (v (phaseInterleavedIndexMap (k + 1) (Sum.inl (Fin.last k))))
                (v (phaseInterleavedIndexMap (k + 1) (Sum.inr (Fin.last k)))) 
        congr 1
      rw [hlast]
      congr 1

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
  refine congrArg (fun z => Equiv.Perm.sign σ • z) ?_
  rw [MultilinearMap.domDomCongr_apply]
  refine congrArg m ?_
  funext i
  simp [Equiv.permCongr_apply]

private noncomputable def altPowTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℂ) : ∀ k : ℕ, E [⋀^Fin (2 * k)]→L[ℝ] ℂ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | k + 1 =>
      Eq.mp (by simp [Nat.mul_add, Nat.add_comm])
        (altWedge (altPowTwo ω k) ω)

/-- Public wrapper for the `k`-fold wedge power of a complex-valued `2`-form. -/
noncomputable def formPowTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) : E [⋀^Fin (2 * k)]→L[ℝ] ℂ :=
  altPowTwo ω k

@[simp] theorem formPowTwo_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℂ) :
    formPowTwo ω 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
  rfl

theorem formPowTwo_succ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    formPowTwo ω (k + 1) =
      Eq.mp (by simp [Nat.mul_add, Nat.add_comm]) (formWedge (formPowTwo ω k) ω) := by
  rfl

theorem ContDiff.formPowTwo {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : WithTop ℕ∞} {ω : X → E [⋀^Fin 2]→L[ℝ] ℂ}
    (hω : ContDiff ℝ s ω) :
    ∀ k : ℕ, ContDiff ℝ s (fun x => formPowTwo (ω x) k)
  | 0 => by
      simpa [formPowTwo, altPowTwo] using
        (contDiff_const :
          ContDiff ℝ s
            (fun _ : X => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)))
  | k + 1 => by
      simpa [formPowTwo, altPowTwo, Nat.mul_add, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using
        (ContDiff.formWedge (ContDiff.formPowTwo hω k) hω)

theorem IsZPhasePeriodicForm.formPowTwo {q : ℕ}
    {ω : PhaseSlice q → PhaseSlice q [⋀^Fin 2]→L[ℝ] ℂ}
    (hω : IsZPhasePeriodicForm ω) :
    ∀ k : ℕ, IsZPhasePeriodicForm (fun x => formPowTwo (ω x) k)
  | 0 => by
      intro n m p
      rfl
  | k + 1 => by
      simpa [formPowTwo, altPowTwo, Nat.mul_add, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using
        (IsZPhasePeriodicForm.formWedge (IsZPhasePeriodicForm.formPowTwo hω k) hω)

@[simp] theorem formPowTwo_compContinuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (ω : F [⋀^Fin 2]→L[ℝ] ℂ) :
    ∀ k : ℕ, formPowTwo (ω.compContinuousLinearMap L) k =
      (formPowTwo ω k).compContinuousLinearMap L
  | 0 => by
      ext v
      simp [formPowTwo, altPowTwo, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  | k + 1 => by
      simp only [formPowTwo, altPowTwo]
      have ih : altPowTwo (ω.compContinuousLinearMap L) k =
          (altPowTwo ω k).compContinuousLinearMap L := by
        simpa [formPowTwo] using formPowTwo_compContinuousLinearMap L ω k
      rw [ih]
      simpa [formWedge] using
        (formWedge_compContinuousLinearMap L (altPowTwo ω k) ω)

private theorem altPowTwo_stdSymplectic_eq_seedPow (q : ℕ) :
    ∀ k : ℕ,
      (altPowTwo (stdSymplecticForm q 0) k).toAlternatingMap =
        MultilinearMap.alternatization (stdSymplecticSeedPow q k)
  | 0 => by
      ext v
      rw [altPowTwo, stdSymplecticSeedPow, MultilinearMap.alternatization_apply]
      simp
  | k + 1 => by
      ext v
      change
        altWedgeAlg (altPowTwo (stdSymplecticForm q 0) k) (stdSymplecticForm q 0) v =
          (MultilinearMap.alternatization
              ((LinearMap.mul' ℝ ℂ).compMultilinearMap
                (MultilinearMap.domDomCongr finSumFinEquiv
                  ((stdSymplecticSeedPow q k).domCoprod
                    (stdSymplecticMultilinear q).toMultilinearMap)))) v
      rw [altWedgeAlg]
      rw [altPowTwo_stdSymplectic_eq_seedPow q k]
      have hω :
          (stdSymplecticForm q 0).toAlternatingMap =
            MultilinearMap.alternatization (stdSymplecticMultilinear q).toMultilinearMap := by
        simp [stdSymplecticForm]
      rw [hω]
      rw [← MultilinearMap.domCoprod_alternization]
      have hdom :
          AlternatingMap.domDomCongr
              (finSumFinEquiv : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1)))
              (MultilinearMap.alternatization
                ((stdSymplecticSeedPow q k).domCoprod
                  (stdSymplecticMultilinear q).toMultilinearMap)) =
            MultilinearMap.alternatization
              (MultilinearMap.domDomCongr
                (finSumFinEquiv : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1)))
                ((stdSymplecticSeedPow q k).domCoprod
                  (stdSymplecticMultilinear q).toMultilinearMap)) := by
        simpa using
          alternatization_domDomCongr
            (e := (finSumFinEquiv : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1))))
            (m := (stdSymplecticSeedPow q k).domCoprod
              (stdSymplecticMultilinear q).toMultilinearMap)
      rw [hdom]
      rw [← LinearMap.compMultilinearMap_alternatization]

private noncomputable def stdSymplecticSeedPowSum (q : ℕ) :
    MultilinearMap ℝ (fun _ : Fin q ⊕ Fin q => PhaseSlice q) ℂ :=
  (stdSymplecticSeedPow q q).domDomCongr (phaseInterleavedIndexEquiv q).symm

@[simp] private theorem stdSymplecticSeedPowSum_apply (q : ℕ)
    (v : Fin q ⊕ Fin q → PhaseSlice q) :
    stdSymplecticSeedPowSum q v =
      ∏ j : Fin q, stdSymplecticSeed q (v (Sum.inl j)) (v (Sum.inr j)) := by
  unfold stdSymplecticSeedPowSum
  rw [MultilinearMap.domDomCongr_apply, stdSymplecticSeedPow_apply]
  refine Finset.prod_congr rfl ?_
  intro j hj
  congr 1
  · congr 1
    change v (phaseInterleavedIndexInv q (phaseInterleavedIndexMap q (Sum.inl j))) = v (Sum.inl j)
    rw [phaseInterleavedIndex_left_inv q (Sum.inl j)]
  · change v (phaseInterleavedIndexInv q (phaseInterleavedIndexMap q (Sum.inr j))) = v (Sum.inr j)
    rw [phaseInterleavedIndex_left_inv q (Sum.inr j)]

noncomputable def stdSymplecticTopPow (q : ℕ) : PhaseTopForm q :=
  fun _ => altPowTwo (stdSymplecticForm q 0) q

private theorem stdSymplecticSeedPowSum_sumBasis_sumCongr {q : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin q)) :
    stdSymplecticSeedPowSum q (sumBasis q ∘ Equiv.Perm.sumCongr σ₁ σ₂) =
      if σ₁ = σ₂ then 1 else 0 := by
  rw [stdSymplecticSeedPowSum_apply]
  by_cases h : σ₁ = σ₂
  · subst h
    simp [Function.comp_apply, stdSymplecticSeed_sumBasis_inl_inr_same]
  · have hneq : ∃ j, σ₁ j ≠ σ₂ j := by
      by_contra hforall
      apply h
      ext j
      by_contra hj'
      exact hforall ⟨j, fun hEq => hj' (congrArg Fin.val hEq)⟩
    rcases hneq with ⟨j, hj⟩
    rw [if_neg h]
    rw [Finset.prod_eq_zero (Finset.mem_univ j)]
    simpa [Function.comp_apply] using
      stdSymplecticSeed_sumBasis_inl_inr_ne (j := σ₁ j) (k := σ₂ j) hj

private theorem stdSymplecticSeedPowSum_sumBasis_eq_zero_of_not_mem_range {q : ℕ}
    (σ : Equiv.Perm (Fin q ⊕ Fin q))
    (hσ : σ ∉ (Equiv.Perm.sumCongrHom (Fin q) (Fin q)).range) :
    stdSymplecticSeedPowSum q (sumBasis q ∘ σ) = 0 := by
  have hmaps : ¬∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
    simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
      mt Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hσ
  obtain ⟨a, ha⟩ := not_forall.mp hmaps
  rcases hσa : σ (Sum.inl a) with a' | b
  · exact False.elim ((not_exists.mp ha) a' hσa.symm)
  · rw [stdSymplecticSeedPowSum_apply, Finset.prod_eq_zero (Finset.mem_univ a)]
    rcases hσb : σ (Sum.inr a) with a'' | b'
    · simpa [Function.comp_apply, hσa, hσb] using stdSymplecticSeed_sumBasis_inr_inl q b a''
    · simpa [Function.comp_apply, hσa, hσb] using stdSymplecticSeed_sumBasis_inr_inr q b b'

private theorem alternatization_stdSymplecticSeedPowSum_sumBasis (q : ℕ) :
    MultilinearMap.alternatization (stdSymplecticSeedPowSum q) (sumBasis q) = q.factorial := by
  classical
  rw [MultilinearMap.alternatization_apply]
  let S : Finset (Equiv.Perm (Fin q ⊕ Fin q)) :=
    (((Equiv.Perm.sumCongrHom (Fin q) (Fin q)).range : Set (Equiv.Perm (Fin q ⊕ Fin q))).toFinset)
  let F : Equiv.Perm (Fin q ⊕ Fin q) → ℂ := fun σ =>
    Equiv.Perm.sign σ • (stdSymplecticSeedPowSum q) (sumBasis q ∘ σ)
  have hS :
      (∑ σ, F σ) = Finset.sum S F := by
    symm
    refine Finset.sum_subset ?_ ?_
    · exact Finset.subset_univ _
    · intro σ hσuniv hσnot
      have hzero := stdSymplecticSeedPowSum_sumBasis_eq_zero_of_not_mem_range (q := q) σ (by
        simpa [S, Finset.mem_coe, Set.mem_toFinset] using hσnot)
      simp [hzero]
  have hbij :
      Finset.sum S F =
        ∑ τ : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), F (τ.1.sumCongr τ.2) := by
    refine Eq.symm ?_
    refine Finset.sum_nbij (fun τ => τ.1.sumCongr τ.2) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp [S]
    · rintro ⟨σ₁, ρ₁⟩ h₁ ⟨σ₂, ρ₂⟩ h₂ h
      have hfun : ∀ x, Equiv.Perm.sumCongr σ₁ ρ₁ x = Equiv.Perm.sumCongr σ₂ ρ₂ x :=
        DFunLike.congr_fun h
      have hσ : σ₁ = σ₂ := by
        ext x
        exact congrArg Fin.val <|
          (by simpa [Equiv.Perm.sumCongr_apply] using hfun (Sum.inl x) : σ₁ x = σ₂ x)
      have hρ : ρ₁ = ρ₂ := by
        ext x
        exact congrArg Fin.val <|
          (by simpa [Equiv.Perm.sumCongr_apply] using hfun (Sum.inr x) : ρ₁ x = ρ₂ x)
      simp [hσ, hρ]
    · intro σ hσ
      rw [Finset.mem_coe, Set.mem_toFinset] at hσ
      rcases hσ with ⟨τ, rfl⟩
      exact ⟨τ, by simp⟩
    · intro τ hτ
      simp [F, Equiv.Perm.sign_sumCongr]
  have hdiag :
      (∑ τ : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), F (τ.1.sumCongr τ.2)) =
      ∑ τ : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), if τ.1 = τ.2 then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨σ₁, σ₂⟩ hτ
    by_cases h : σ₁ = σ₂
    · subst σ₂
      have hterm :
          (stdSymplecticSeedPowSum q) (sumBasis q ∘ Equiv.Perm.sumCongr σ₁ σ₁) = 1 := by
            simpa using stdSymplecticSeedPowSum_sumBasis_sumCongr (q := q) σ₁ σ₁
      have hprod :
          ∏ x, ((stdSymplecticSeed q) (sumBasis q (Sum.inl (σ₁ x))))
            (sumBasis q (Sum.inr (σ₁ x))) = 1 := by
              simpa [stdSymplecticSeedPowSum_apply] using hterm
      simp [F, Equiv.Perm.sign_sumCongr, hprod]
    · have hterm :
          (stdSymplecticSeedPowSum q) (sumBasis q ∘ Equiv.Perm.sumCongr σ₁ σ₂) = 0 := by
            simpa [h] using
              stdSymplecticSeedPowSum_sumBasis_sumCongr (q := q) σ₁ σ₂
      have hprod :
          ∏ x, ((stdSymplecticSeed q) (sumBasis q (Sum.inl (σ₁ x))))
            (sumBasis q (Sum.inr (σ₂ x))) = 0 := by
              simpa [stdSymplecticSeedPowSum_apply] using hterm
      simp [F, Equiv.Perm.sign_sumCongr, h, hprod]
  have hdouble :
      (∑ τ : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), if τ.1 = τ.2 then (1 : ℂ) else 0) =
        ∑ σ₁ : Equiv.Perm (Fin q), ∑ σ₂ : Equiv.Perm (Fin q), if σ₁ = σ₂ then (1 : ℂ) else 0 := by
    simpa [Finset.univ_product_univ] using
      (Finset.sum_product' (s := (Finset.univ : Finset (Equiv.Perm (Fin q))))
        (t := (Finset.univ : Finset (Equiv.Perm (Fin q))))
        (f := fun σ₁ σ₂ => if σ₁ = σ₂ then (1 : ℂ) else 0))
  calc
    ∑ σ, F σ = Finset.sum S F := hS
    _ = ∑ τ : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), F (τ.1.sumCongr τ.2) := hbij
    _ = ∑ τ : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), if τ.1 = τ.2 then (1 : ℂ) else 0 := hdiag
    _ =
        ∑ σ₁ : Equiv.Perm (Fin q),
          ∑ σ₂ : Equiv.Perm (Fin q), if σ₁ = σ₂ then (1 : ℂ) else 0 := hdouble
    _ = q.factorial := by
      simp [Fintype.card_perm]

private theorem stdSymplecticTopPow_coeff (q : ℕ) (p : PhaseSlice q) :
    topFormCoeff (stdSymplecticTopPow q) p = q.factorial := by
  let e : Fin q ⊕ Fin q ≃ Fin (2 * q) := phaseInterleavedIndexEquiv q
  have hseed :
      (MultilinearMap.alternatization (stdSymplecticSeedPowSum q)) (sumBasis q) = q.factorial :=
    alternatization_stdSymplecticSeedPowSum_sumBasis q
  have hsum : sumBasis q ∘ e.symm = interleavedBasis q := by
    funext i
    simpa [e] using congrFun (sumBasis_eq_interleavedBasis_comp q) (e.symm i)
  have hinter :
      (MultilinearMap.alternatization (stdSymplecticSeedPow q q)) (interleavedBasis q) =
        q.factorial := by
    have hdom :=
      congrArg (fun A => A (sumBasis q))
        (alternatization_domDomCongr (e := e.symm) (m := stdSymplecticSeedPow q q))
    dsimp [stdSymplecticSeedPowSum] at hdom
    simpa [AlternatingMap.domDomCongr_apply, hsum] using hdom.trans hseed
  have hpow :=
    congrArg (fun A => A (interleavedBasis q)) (altPowTwo_stdSymplectic_eq_seedPow q q)
  rw [topFormCoeff, stdSymplecticTopPow]
  exact hpow.trans hinter

private theorem volume_phaseCube (q : ℕ) : volume (phaseCube q) = 1 := by
  rw [phaseCube_eq_Icc]
  let e := phaseInterleavedLinearEquiv q
  have hmp := phaseInterleavedLinearEquiv_measurePreserving q
  have hpre := hmp.measure_preimage (s := Set.Icc (0 : RealCoord (2 * q)) 1)
    measurableSet_Icc.nullMeasurableSet
  have hset : e ⁻¹' Set.Icc (0 : RealCoord (2 * q)) 1 = Set.Icc (0 : PhaseSlice q) 1 := by
    ext x
    change
      (0 ≤ phaseInterleavedLinearEquiv q x ∧ phaseInterleavedLinearEquiv q x ≤ 1) ↔
        (0 ≤ x ∧ x ≤ 1)
    constructor
    · intro hx
      have hx0 :
          phaseInterleavedLinearEquiv q (0 : PhaseSlice q) ≤ phaseInterleavedLinearEquiv q x := by
        simpa [phaseInterleavedLinearEquiv_zero] using hx.1
      have hx1 :
          phaseInterleavedLinearEquiv q x ≤ phaseInterleavedLinearEquiv q (1 : PhaseSlice q) := by
        simpa [phaseInterleavedLinearEquiv_one] using hx.2
      exact ⟨(phaseInterleavedLinearEquiv_le_iff (x := 0) (y := x)).1 hx0,
        (phaseInterleavedLinearEquiv_le_iff (x := x) (y := 1)).1 hx1⟩
    · intro hx
      have hx0 :
          phaseInterleavedLinearEquiv q (0 : PhaseSlice q) ≤ phaseInterleavedLinearEquiv q x :=
        (phaseInterleavedLinearEquiv_le_iff (x := 0) (y := x)).2 hx.1
      have hx1 :
          phaseInterleavedLinearEquiv q x ≤ phaseInterleavedLinearEquiv q (1 : PhaseSlice q) :=
        (phaseInterleavedLinearEquiv_le_iff (x := x) (y := 1)).2 hx.2
      exact ⟨by simpa [phaseInterleavedLinearEquiv_zero] using hx0,
        by simpa [phaseInterleavedLinearEquiv_one] using hx1⟩
  have hvol :
      volume (Set.Icc (0 : PhaseSlice q) 1) = volume (Set.Icc (0 : RealCoord (2 * q)) 1) := by
    simpa [e, hset] using hpre
  rw [hvol, Real.volume_Icc_pi]
  simp

/-! ### Public theorem block E: top-power numerical integral -/

theorem integralPhaseCubeTopForm_stdSymplectic_pow (q : ℕ) :
    integralPhaseCubeTopForm (stdSymplecticTopPow q) = q.factorial := by
  rw [integralPhaseCubeTopForm]
  have hconst :
      (fun p => topFormCoeff (stdSymplecticTopPow q) p) =
        fun _ : PhaseSlice q => (q.factorial : ℂ) := by
    funext p
    exact stdSymplecticTopPow_coeff q p
  rw [hconst, MeasureTheory.integral_const]
  have hmeas : MeasurableSet (phaseCube q) := by
    rw [phaseCube_eq_Icc]
    exact measurableSet_Icc
  have hv : (volume.restrict (phaseCube q)).real Set.univ = 1 := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ]
    simp [volume_phaseCube]
  rw [hv]
  simp

end Common
end SchwartzGaborFrames
