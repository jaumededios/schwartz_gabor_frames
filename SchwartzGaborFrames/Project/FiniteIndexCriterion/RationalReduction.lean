/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.MainDefinitions

/-!
# Project/FiniteIndexCriterion/RationalReduction

Frame equivalence for the rational coordinate-dilation layer of the finite-index criterion scaffold.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

theorem rationalProblemFamily_transport_eq_standardProblemFamily {d r N : ℕ}
    (P : RationalFiniteIndexProblem d r N) :
    (fun i : FiniteIndexFamilyIndex d r N =>
      P.dilation.dilationL2 (rationalProblemFamily P i)) =
        standardProblemFamily P.standardProblem := by
  funext i
  let p : PhaseSpace d := P.standardLattice.phasePoint i.2.1 i.2.2
  have h :=
    P.dilation.dilation_timeFreqShift_phaseMapInv p (P.sourceWindows i.1).toSignal
  unfold rationalProblemFamily RationalFiniteIndexProblem.sourcePhasePoint
    standardProblemFamily finiteIndexCZMultiGaborFamily RationalFiniteIndexProblem.standardProblem
  dsimp only
  rw [h]
  simp [p, CZWindow.dilation_toSignal]

/-- Applying the rational coordinate dilation transports exact frame bounds to the standard
finite-index Gabor family with dilated `C_Z` windows. -/
theorem rationalProblemFamily_hasFrameBounds_iff_standardProblemFamily {d r N : ℕ}
    (P : RationalFiniteIndexProblem d r N) (A B : ℝ) :
    HasFrameBounds (rationalProblemFamily P) A B ↔
      HasFrameBounds (standardProblemFamily P.standardProblem) A B := by
  have hiff :
      HasFrameBounds
          (fun i : FiniteIndexFamilyIndex d r N =>
            P.dilation.dilationL2 (rationalProblemFamily P i)) A B ↔
        HasFrameBounds (rationalProblemFamily P) A B :=
    HasFrameBounds.unitary_iff P.dilation.dilationL2
  rw [rationalProblemFamily_transport_eq_standardProblemFamily P] at hiff
  exact hiff.symm

/-- Applying the rational coordinate dilation transports the source Gabor family to the standard
finite-index Gabor family with dilated `C_Z` windows. -/
theorem rationalReduction {d r N : ℕ} (P : RationalFiniteIndexProblem d r N) :
    IsFrame (rationalProblemFamily P) ↔ IsFrame (standardProblemFamily P.standardProblem) := by
  have hiff :
      IsFrame
          (fun i : FiniteIndexFamilyIndex d r N =>
            P.dilation.dilationL2 (rationalProblemFamily P i)) ↔
        IsFrame (rationalProblemFamily P) :=
    IsFrame.unitary_iff P.dilation.dilationL2
  rw [rationalProblemFamily_transport_eq_standardProblemFamily P] at hiff
  exact hiff.symm

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
