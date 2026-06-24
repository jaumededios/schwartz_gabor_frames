/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.Targets

/-!
# Project/FiniteIndexCriterion/StandardCosetReduction

Proof of the finite-coset reduction target for the finite-index criterion scaffold.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

private def cosetPhase {d r N : ℕ} (P : StandardFiniteIndexProblem d r N)
    (i : FiniteIndexFamilyIndex d r N) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
    (Common.dotProduct (standardPhasePoint i.2.2).1 (P.lattice.reps i.2.1).2 : ℂ))

private theorem norm_cosetPhase {d r N : ℕ} (P : StandardFiniteIndexProblem d r N)
    (i : FiniteIndexFamilyIndex d r N) :
    ‖cosetPhase P i‖ = 1 := by
  let a : ℝ := Common.dotProduct (standardPhasePoint i.2.2).1 (P.lattice.reps i.2.1).2
  have harg :
      -2 * Real.pi * Complex.I * (a : ℂ) =
        (((-2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    simp [mul_assoc, mul_comm]
  unfold cosetPhase
  change ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ))‖ = 1
  rw [harg]
  simpa using Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * a)

private theorem shiftedStandard_eq_cosetPhase_smul_standard {d r N : ℕ}
    (P : StandardFiniteIndexProblem d r N) (shifted : Fin r × Fin N → CZWindow d)
    (hsignal : ShiftedCosetSignalFormula P shifted) :
    shiftedStandardCZMultiGaborFamily shifted =
      fun i : FiniteIndexFamilyIndex d r N => cosetPhase P i • standardProblemFamily P i := by
  funext i
  let h : PhaseSpace d := standardPhasePoint i.2.2
  let γ : PhaseSpace d := P.lattice.reps i.2.1
  have hcomp :
      timeFreqShiftL2 h.1 h.2
          (timeFreqShiftL2 γ.1 γ.2 (P.windows i.1).toSignal) =
        cosetPhase P i • timeFreqShiftL2 (γ + h).1 (γ + h).2 (P.windows i.1).toSignal := by
    have hbase :=
      timeFreqShiftL2_comp (x := h.1) (y := γ.1) (ω := h.2) (η := γ.2)
        (f := (P.windows i.1).toSignal)
    have hx : h.1 + γ.1 = (γ + h).1 := by
      ext j
      simp [add_comm]
    have hω : h.2 + γ.2 = (γ + h).2 := by
      ext j
      simp [add_comm]
    rw [hx, hω] at hbase
    simpa [cosetPhase, h, γ] using hbase
  unfold shiftedStandardCZMultiGaborFamily standardProblemFamily finiteIndexCZMultiGaborFamily
  dsimp only
  rw [hsignal (i.1, i.2.1)]
  simpa [FiniteIndexOverStandard.phasePoint, h, γ] using hcomp

/-- The standard finite-index family and the standard-lattice multiwindow family built from shifted
coset representatives have the same explicit frame bounds. -/
theorem standardCosetReduction_hasFrameBounds_iff {d r N : ℕ}
    (P : StandardFiniteIndexProblem d r N) (shifted : Fin r × Fin N → CZWindow d)
    (hsignal : ShiftedCosetSignalFormula P shifted) (A B : ℝ) :
    HasFrameBounds (shiftedStandardCZMultiGaborFamily shifted) A B ↔
      HasFrameBounds (standardProblemFamily P) A B := by
  have hEq :=
    shiftedStandard_eq_cosetPhase_smul_standard P shifted hsignal
  have hunit : ∀ i : FiniteIndexFamilyIndex d r N, ‖cosetPhase P i‖ = 1 :=
    norm_cosetPhase P
  have hiff :
      HasFrameBounds
          (fun i : FiniteIndexFamilyIndex d r N =>
            cosetPhase P i • standardProblemFamily P i) A B ↔
        HasFrameBounds (standardProblemFamily P) A B :=
    HasFrameBounds.unit_smul (cosetPhase P) hunit
  rw [hEq]
  exact hiff

/-- Parseval-frame version of the standard finite-coset reduction. -/
theorem standardCosetReduction_parseval_iff {d r N : ℕ}
    (P : StandardFiniteIndexProblem d r N) (shifted : Fin r × Fin N → CZWindow d)
    (hsignal : ShiftedCosetSignalFormula P shifted) :
    IsParsevalFrame (shiftedStandardCZMultiGaborFamily shifted) ↔
      IsParsevalFrame (standardProblemFamily P) := by
  exact standardCosetReduction_hasFrameBounds_iff P shifted hsignal 1 1

/-- The standard finite-index family and the standard-lattice multiwindow family built from shifted
coset representatives are frame-equivalent. -/
theorem standardCosetReductionTarget {d r N : ℕ} :
    StandardCosetReductionTarget d r N := by
  intro P shifted hsignal
  unfold IsFrame
  exact
    (exists_congr fun A =>
      exists_congr fun B =>
        (standardCosetReduction_hasFrameBounds_iff P shifted hsignal A B).symm)

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
