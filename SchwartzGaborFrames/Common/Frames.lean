/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.ImportedMathlib

/-!
# Common/Frames

Minimal reusable frame API for countable families in complex Hilbert spaces.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex

/-! ### Definition block A: explicit frame bounds -/

/-- `HasFrameBounds v A B` packages both bound inequalities together with the
positivity constraint `0 < A ≤ B`. -/
def HasFrameBounds {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧
    ∀ x : H, A * ‖x‖^2 ≤ ∑' i, ‖@inner ℂ _ _ x (v i)‖^2
      ∧ ∑' i, ‖@inner ℂ _ _ x (v i)‖^2 ≤ B * ‖x‖^2

/-! ### Definition block B: existential frame property -/

def IsFrame {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : ι → H) : Prop :=
  ∃ A B : ℝ, HasFrameBounds v A B

def IsParsevalFrame {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : ι → H) : Prop :=
  HasFrameBounds v 1 1

theorem IsParsevalFrame.isFrame
    {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : ι → H} :
    IsParsevalFrame v → IsFrame v := by
  intro h
  exact ⟨1, 1, h⟩

/-! ### Public theorem block C: reindexing -/

theorem HasFrameBounds.reindex
    {ι ι' : Type*} [Countable ι] [Countable ι']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : ι ≃ ι') {v : ι → H} {A B : ℝ} :
    HasFrameBounds (v ∘ e.symm) A B ↔ HasFrameBounds v A B := by
  unfold HasFrameBounds
  constructor <;> intro h
  · rcases h with ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    intro x
    specialize hframe x
    have hsum :
        ∑' i : ι', ‖@inner ℂ _ _ x ((v ∘ e.symm) i)‖ ^ 2 =
          ∑' i : ι, ‖@inner ℂ _ _ x (v i)‖ ^ 2 := by
      simpa [Function.comp] using
        (Equiv.tsum_eq e.symm (fun i : ι => ‖@inner ℂ _ _ x (v i)‖ ^ 2))
    rcases hframe with ⟨hlower, hupper⟩
    rw [hsum] at hlower hupper
    refine ⟨?_, ?_⟩
    · simpa [Function.comp] using hlower
    · simpa [Function.comp] using hupper
  · rcases h with ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    intro x
    specialize hframe x
    have hsum :
        ∑' i : ι, ‖@inner ℂ _ _ x (v i)‖ ^ 2 =
          ∑' i : ι', ‖@inner ℂ _ _ x ((v ∘ e.symm) i)‖ ^ 2 := by
      simpa [Function.comp] using
        (Equiv.tsum_eq e (fun i : ι' => ‖@inner ℂ _ _ x ((v ∘ e.symm) i)‖ ^ 2))
    rcases hframe with ⟨hlower, hupper⟩
    rw [hsum] at hlower hupper
    refine ⟨?_, ?_⟩
    · simpa [Function.comp] using hlower
    · simpa [Function.comp] using hupper

theorem IsFrame.reindex
    {ι ι' : Type*} [Countable ι] [Countable ι']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : ι ≃ ι') {v : ι → H} :
    IsFrame (v ∘ e.symm) ↔ IsFrame v := by
  unfold IsFrame
  exact exists_congr fun A => exists_congr fun B => HasFrameBounds.reindex e

/-! ### Public theorem block D: unit scalar changes -/

theorem HasFrameBounds.unit_smul
    {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) {v : ι → H} {A B : ℝ} :
    HasFrameBounds (fun i => c i • v i) A B ↔ HasFrameBounds v A B := by
  have hsum :
      ∀ x : H,
        (∑' i : ι, ‖@inner ℂ _ _ x (c i • v i)‖ ^ 2) =
          ∑' i : ι, ‖@inner ℂ _ _ x (v i)‖ ^ 2 := by
    intro x
    apply tsum_congr
    intro i
    calc
      ‖@inner ℂ _ _ x (c i • v i)‖ ^ 2 =
          (‖c i‖ * ‖@inner ℂ _ _ x (v i)‖) ^ 2 := by
        simp
      _ = ‖@inner ℂ _ _ x (v i)‖ ^ 2 := by
        rw [hc i]
        ring
  unfold HasFrameBounds
  constructor <;> intro h
  · rcases h with ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    intro x
    specialize hframe x
    rw [hsum x] at hframe
    exact hframe
  · rcases h with ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    intro x
    specialize hframe x
    rw [hsum x]
    exact hframe

theorem IsFrame.unit_smul
    {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) {v : ι → H} :
    IsFrame (fun i => c i • v i) ↔ IsFrame v := by
  unfold IsFrame
  exact exists_congr fun A => exists_congr fun B => HasFrameBounds.unit_smul c hc

theorem IsParsevalFrame.unit_smul
    {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) {v : ι → H} :
    IsParsevalFrame (fun i => c i • v i) ↔ IsParsevalFrame v := by
  exact HasFrameBounds.unit_smul c hc

/-! ### Public theorem block D: unitary transport -/

theorem HasFrameBounds.unitary_iff
    {ι : Type*} [Countable ι]
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) {v : ι → H} {A B : ℝ} :
    HasFrameBounds (fun i => U (v i)) A B ↔ HasFrameBounds v A B := by
  unfold HasFrameBounds
  constructor <;> intro h
  · rcases h with ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    intro x
    specialize hframe (U x)
    simpa [LinearIsometryEquiv.inner_map_map, U.norm_map] using hframe
  · rcases h with ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    intro y
    specialize hframe (U.symm y)
    have hinner (i : ι) :
        @inner ℂ _ _ (U.symm y) (v i) = @inner ℂ _ _ y (U (v i)) := by
      rw [← LinearIsometryEquiv.inner_map_map U (U.symm y) (v i), U.apply_symm_apply]
    simpa [hinner, U.symm.norm_map] using hframe

theorem IsFrame.unitary_iff
    {ι : Type*} [Countable ι]
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) {v : ι → H} :
    IsFrame (fun i => U (v i)) ↔ IsFrame v := by
  unfold IsFrame
  exact exists_congr fun A => exists_congr fun B => HasFrameBounds.unitary_iff U

theorem IsParsevalFrame.unitary_iff
    {ι : Type*} [Countable ι]
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H ≃ₗᵢ[ℂ] K) {v : ι → H} :
    IsParsevalFrame (fun i => U (v i)) ↔ IsParsevalFrame v := by
  exact HasFrameBounds.unitary_iff U

end Common
end SchwartzGaborFrames
