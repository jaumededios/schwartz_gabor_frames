/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import Mathlib

/-!
# Project/MainDefinitions

This file contains the theorem-facing definitions used by the final counterexample statement.

The goal is readability: the final theorem can be read using only Mathlib plus the declarations in
this file. The deeper project-specific proof infrastructure lives elsewhere.

Mathematical correspondence with the sketch:

- `counterexampleLattice hq` is the lattice
  `Λ_q = ℤ^d × (ℤ^(d - 1) × q⁻¹ℤ)` from the sketch.
- `phaseDensity (counterexampleLattice hq)` is the sketch density `D(Λ_q)`.
- `counterexampleFamily hq g` is the one-window Gabor family `G(g, Λ_q)` with window `g`.
- `IsFrame (counterexampleFamily hq g)` is the Hilbert-space frame property for that family.
-/

namespace SchwartzGaborFrames
namespace Project

open scoped Real Complex MeasureTheory ENNReal

/-! ## Public Statement Surface -/

/-- Real `d`-dimensional coordinates, written directly as `Fin d → ℝ`. -/
abbrev RealCoord (d : ℕ) : Type := Fin d → ℝ

/-- Phase space `ℝ^d × ℝ^d`. -/
abbrev PhaseSpace (d : ℕ) : Type := RealCoord d × RealCoord d

/-- The ambient `L²` signal space. -/
abbrev SignalSpace (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (RealCoord d))

/-- Schwartz windows on `ℝ^d`. -/
abbrev SchwartzWindow (d : ℕ) : Type := SchwartzMap (RealCoord d) ℂ

noncomputable def dotProduct {d : ℕ} (x y : RealCoord d) : ℝ :=
  ∑ i, x i * y i

/-- The standard symplectic form on phase space, written as a finite coordinate sum. -/
noncomputable def symplecticForm {d : ℕ} (p q : PhaseSpace d) : ℝ :=
  dotProduct p.1 q.2 - dotProduct q.1 p.2

/-- A phase-space lattice is rational when the symplectic form takes rational values on it. -/
def IsRationalPhaseLattice {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d)) : Prop :=
  ∀ u v : Λ, ∃ r : ℚ, symplecticForm u.1 v.1 = (r : ℝ)

/-- Density of a phase-space lattice as reciprocal covolume. -/
noncomputable def phaseDensity {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d)) : ℝ :=
  (ZLattice.covolume Λ MeasureTheory.volume)⁻¹

/-- A family is a frame when it has some positive lower and finite upper frame bounds. -/
def IsFrame {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : ι → H) : Prop :=
  ∃ A B : ℝ,
    0 < A ∧ A ≤ B ∧
      ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑' i, ‖@inner ℂ _ _ x (v i)‖ ^ 2
        ∧ ∑' i, ‖@inner ℂ _ _ x (v i)‖ ^ 2 ≤ B * ‖x‖ ^ 2

/-
The rest of the file is an internal construction layer used only to define the concrete lattice and
Gabor family from the sketch. `MainTheorem.lean` never states results in terms of these helpers.
-/

/-- The index set `ℤ^d × ℤ^d` used to enumerate `Λ_q`. -/
abbrev CounterexampleIndex (d : ℕ) : Type := (Fin d → ℤ) × (Fin d → ℤ)

/-- The `q⁻¹`-scaled frequency coordinate used in the definition of `Λ_q`. -/
noncomputable def muOfInt {d q : ℕ} (_hq : 0 < q) (m : Fin d → ℤ) : RealCoord d :=
  fun i => if (i : ℕ) + 1 = d then ((q : ℝ))⁻¹ * (m i : ℝ) else (m i : ℝ)

/-- The lattice `Λ_q = ℤ^d × (ℤ^(d - 1) × q⁻¹ℤ)` as a bundled `ℤ`-submodule. -/
noncomputable def counterexampleLattice {d q : ℕ} (hq : 0 < q) : Submodule ℤ (PhaseSpace d) :=
  Submodule.span ℤ
    (Set.range fun a : CounterexampleIndex d =>
      (fun i => (a.1 i : ℝ), muOfInt hq a.2))

noncomputable def modulationPhase {d : ℕ} (ω : RealCoord d) : RealCoord d → ℂ :=
  fun t => Complex.exp (((2 * Real.pi * dotProduct ω t : ℝ) : ℂ) * Complex.I)

private lemma norm_iteratedFDeriv_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {i : ℕ} (hi : 1 ≤ i) (x : E) :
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

private lemma hasTemperateGrowth_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fun x => ((f x : ℝ) : ℂ)) := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasTemperateGrowth.comp hf

private lemma hasTemperateGrowth_sin_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : Function.HasTemperateGrowth (fun x : E => Real.sin (L x)) := by
  refine ⟨Real.contDiff_sin.comp L.contDiff, ?_⟩
  intro n
  refine ⟨0, (n.factorial : ℝ) * (max ‖L‖ 1) ^ n, ?_⟩
  intro x
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.sin (L x)‖ ≤ 1 := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one i (L x)
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i L x‖ ≤ (max ‖L‖ 1) ^ i := by
    intro i hi1 hi2
    exact norm_iteratedFDeriv_clm_le L hi1 x
  have hs : ContDiff ℝ (n : WithTop ℕ∞) Real.sin :=
    Real.contDiff_sin.of_le (by exact_mod_cast le_top)
  have hL : ContDiff ℝ (n : WithTop ℕ∞) L :=
    L.contDiff.of_le (by exact_mod_cast le_top)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (n : WithTop ℕ∞))
    (g := Real.sin) (f := L) hs hL le_rfl x hC hD
  simpa [pow_zero, mul_assoc, mul_left_comm, mul_comm] using h

private lemma hasTemperateGrowth_cos_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : Function.HasTemperateGrowth (fun x : E => Real.cos (L x)) := by
  refine ⟨Real.contDiff_cos.comp L.contDiff, ?_⟩
  intro n
  refine ⟨0, (n.factorial : ℝ) * (max ‖L‖ 1) ^ n, ?_⟩
  intro x
  have hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Real.cos (L x)‖ ≤ 1 := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa [Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one i (L x)
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i L x‖ ≤ (max ‖L‖ 1) ^ i := by
    intro i hi1 hi2
    exact norm_iteratedFDeriv_clm_le L hi1 x
  have hs : ContDiff ℝ (n : WithTop ℕ∞) Real.cos :=
    Real.contDiff_cos.of_le (by exact_mod_cast le_top)
  have hL : ContDiff ℝ (n : WithTop ℕ∞) L :=
    L.contDiff.of_le (by exact_mod_cast le_top)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (n : WithTop ℕ∞))
    (g := Real.cos) (f := L) hs hL le_rfl x hC hD
  simpa [pow_zero, mul_assoc, mul_left_comm, mul_comm] using h

private noncomputable def modulationLinear {d : ℕ} (ω : RealCoord d) :
    RealCoord d →L[ℝ] ℝ :=
  (2 * Real.pi) • ∑ i, (ω i) • (ContinuousLinearMap.proj i : RealCoord d →L[ℝ] ℝ)

@[simp] private lemma modulationLinear_apply {d : ℕ} (ω t : RealCoord d) :
    modulationLinear ω t = 2 * Real.pi * dotProduct ω t := by
  simp [modulationLinear, dotProduct, Finset.mul_sum, mul_assoc]

private lemma modulationPhase_eq_trig {d : ℕ} (ω : RealCoord d) :
    modulationPhase ω = fun t =>
      ((Real.cos (modulationLinear ω t) : ℝ) : ℂ) +
        (((Real.sin (modulationLinear ω t) : ℝ) : ℂ) * Complex.I) := by
  funext t
  rw [modulationLinear_apply, modulationPhase, Complex.exp_ofReal_mul_I]

private lemma modulationPhase_cos_part_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth
      (fun t : RealCoord d => ((Real.cos (modulationLinear ω t) : ℝ) : ℂ)) := by
  exact hasTemperateGrowth_ofReal_comp (hasTemperateGrowth_cos_clm (modulationLinear ω))

private lemma modulationPhase_sin_part_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth
      (fun t : RealCoord d => ((Real.sin (modulationLinear ω t) : ℝ) : ℂ)) := by
  exact hasTemperateGrowth_ofReal_comp (hasTemperateGrowth_sin_clm (modulationLinear ω))

private lemma modulationPhase_trig_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth
      (fun t : RealCoord d =>
        ((Real.cos (modulationLinear ω t) : ℝ) : ℂ) +
          (((Real.sin (modulationLinear ω t) : ℝ) : ℂ) * Complex.I)) := by
  have hcos := modulationPhase_cos_part_hasTemperateGrowth ω
  have hsin := modulationPhase_sin_part_hasTemperateGrowth ω
  have hI : Function.HasTemperateGrowth (fun _ : RealCoord d => (Complex.I : ℂ)) :=
    Function.HasTemperateGrowth.const Complex.I
  exact hcos.add (hsin.mul hI)

private theorem modulationPhase_hasTemperateGrowth {d : ℕ} (ω : RealCoord d) :
    Function.HasTemperateGrowth (modulationPhase ω) := by
  simpa [modulationPhase_eq_trig] using modulationPhase_trig_hasTemperateGrowth ω

noncomputable def translateSchwartz {d : ℕ} (x : RealCoord d)
    (g : SchwartzWindow d) : SchwartzWindow d :=
  (SchwartzMap.compSubConstCLM (𝕜 := ℂ) (F := ℂ) x) g

@[simp] theorem translateSchwartz_apply {d : ℕ} (x : RealCoord d)
    (g : SchwartzWindow d) (t : RealCoord d) :
    translateSchwartz x g t = g (t - x) := by
  exact SchwartzMap.compSubConstCLM_apply (𝕜 := ℂ) (F := ℂ) g x t

noncomputable def modulateSchwartz {d : ℕ} (ω : RealCoord d)
    (g : SchwartzWindow d) : SchwartzWindow d :=
  SchwartzMap.smulLeftCLM ℂ (modulationPhase ω) g

@[simp] theorem modulateSchwartz_apply {d : ℕ} (ω : RealCoord d)
    (g : SchwartzWindow d) (t : RealCoord d) :
    modulateSchwartz ω g t = modulationPhase ω t * g t := by
  simpa using
    (SchwartzMap.smulLeftCLM_apply_apply
      (F := ℂ) (g := modulationPhase ω)
      (hg := modulationPhase_hasTemperateGrowth ω) g t)

noncomputable def timeFreqShiftSchwartz {d : ℕ} (x ω : RealCoord d)
    (g : SchwartzWindow d) : SchwartzWindow d :=
  modulateSchwartz ω (translateSchwartz x g)

/-- The one-window Gabor family `G(g, Λ_q)` attached to the lattice `Λ_q`. -/
noncomputable def counterexampleFamily {d q : ℕ} (hq : 0 < q)
    (g : SchwartzWindow d) : CounterexampleIndex d → SignalSpace d :=
  fun a =>
    let x : RealCoord d := fun i => (a.1 i : ℝ)
    let ω : RealCoord d := muOfInt hq a.2
    (timeFreqShiftSchwartz x ω g).toLp 2 MeasureTheory.volume

end Project
end SchwartzGaborFrames
