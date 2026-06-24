/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.RationalReduction
import SchwartzGaborFrames.Project.FiniteIndexCriterion.StandardFrameEnergy
import SchwartzGaborFrames.Project.FiniteIndexCriterion.StandardCosetReduction

/-!
# Project/FiniteIndexCriterion/MainAux

Assembly proofs for the finite-index criterion negative direction.

The proofs in this file are intentionally shallow: they combine the remaining named target from
`Targets.lean` with the proved `C_Z` shift closure, Zak frame criterion, finite-index coset
reduction, and rational dilation reduction.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Shift every input window by every coset representative. -/
def shiftedWindowsOfTarget {d r N : ℕ} (P : StandardFiniteIndexProblem d r N) :
    Fin r × Fin N → CZWindow d :=
  fun i => CZWindow.shift (P.lattice.reps i.2).1 (P.lattice.reps i.2).2 (P.windows i.1)

theorem shiftedWindowsOfTarget_formula {d r N : ℕ} (P : StandardFiniteIndexProblem d r N) :
    ∀ i : Fin r × Fin N,
      CZShiftFormula (P.lattice.reps i.2).1 (P.lattice.reps i.2).2
        (P.windows i.1) (shiftedWindowsOfTarget P i) := by
  intro i
  constructor <;> rfl

theorem shiftedWindowsOfTarget_signal_formula {d r N : ℕ}
    (P : StandardFiniteIndexProblem d r N) :
    ShiftedCosetSignalFormula P (shiftedWindowsOfTarget P) := by
  intro i
  exact (shiftedWindowsOfTarget_formula P i).1

/-- The core common-zero contradiction after the shifted standard-lattice family is available. -/
theorem no_standard_shifted_frame_of_targets {d r N : ℕ}
    (hzero : CommonZeroTarget d) (hd : 1 < d) (hcard : r * N ≤ d)
    (shifted : Fin r × Fin N → CZWindow d) :
    ¬ IsFrame (shiftedStandardCZMultiGaborFamily shifted) := by
  intro hFrame
  have hcard' : Fintype.card (Fin r × Fin N) ≤ d := by
    simpa using hcard
  have hcont : ∀ i : Fin r × Fin N, Continuous ((shifted i).Z) := by
    intro i
    exact (shifted i).continuous_Z
  have hquasi : ∀ i : Fin r × Fin N, IsZakQuasiperiodic ((shifted i).Z) := by
    intro i
    exact (shifted i).quasiperiodic_Z
  obtain ⟨p, hp⟩ :=
    hzero (ι := Fin r × Fin N) hcard' (fun i : Fin r × Fin N => (shifted i).Z)
      hcont hquasi
  have hpos : 0 < ∑ i : Fin r × Fin N, ‖(shifted i).Z p‖ ^ 2 :=
    standardFrameEnergyTarget d hd shifted hFrame p
  have hvanish : (∑ i : Fin r × Fin N, ‖(shifted i).Z p‖ ^ 2) = 0 := by
    simp [hp]
  exact (ne_of_gt hpos) hvanish

/-- Standard finite-index negative direction from the named finite-index criterion targets. -/
theorem no_standard_problem_frame_of_targets {d r N : ℕ}
    (hzero : CommonZeroTarget d) (hd : 1 < d) (hcard : r * N ≤ d)
    (P : StandardFiniteIndexProblem d r N) :
    ¬ IsFrame (standardProblemFamily P) := by
  let shifted := shiftedWindowsOfTarget P
  have hsignal : ShiftedCosetSignalFormula P shifted :=
    shiftedWindowsOfTarget_signal_formula P
  have hnoStandard : ¬ IsFrame (shiftedStandardCZMultiGaborFamily shifted) :=
    no_standard_shifted_frame_of_targets hzero hd hcard shifted
  intro hFrame
  exact hnoStandard ((standardCosetReductionTarget P shifted hsignal).mp hFrame)

/-- Rational finite-index negative direction from the named finite-index criterion targets. -/
theorem no_rational_problem_frame_of_targets {d r N : ℕ}
    (hzero : CommonZeroTarget d) (hd : 1 < d) (hcard : r * N ≤ d)
    (P : RationalFiniteIndexProblem d r N) :
    NegativeDirectionConclusion P := by
  intro hFrame
  have hStandardFrame : IsFrame (standardProblemFamily P.standardProblem) :=
    (rationalReduction P).mp hFrame
  exact no_standard_problem_frame_of_targets hzero hd hcard P.standardProblem hStandardFrame

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
