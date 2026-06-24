/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.CoefficientSelection
import SchwartzGaborFrames.Project.FiniteIndexCriterion.RationalReduction

/-!
# Project/FiniteIndexCriterion/PositiveRationalConverse

The abstract rational `C_Z` positive direction.

This file proves M2a: once the rational coordinate-dilation layer is equipped with an equivalence
on `C_Z` windows, the standard finite-index Parseval construction from M1 transports back to the
source rational problem.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Window-free rational finite-index data for the positive direction. -/
structure RationalFiniteIndexLatticeProblem (d N : ℕ) where
  dilation : InvertibleRationalCoordinateDilation d
  standardData : StandardFiniteIndexConstructionData d N

namespace RationalFiniteIndexLatticeProblem

/-- Attach source-side windows to positive rational finite-index data, recovering the
negative-direction fixed-window rational problem. -/
def toRationalFiniteIndexProblem {d r N : ℕ}
    (P : RationalFiniteIndexLatticeProblem d N) (g : Fin r → CZWindow d) :
    RationalFiniteIndexProblem d r N where
  dilation := P.dilation.base
  sourceWindows := g
  standardLattice := P.standardData.finiteIndex

/-- The standard problem obtained by dilating the chosen source windows. -/
def standardProblemOfSourceWindows {d r N : ℕ}
    (P : RationalFiniteIndexLatticeProblem d N) (g : Fin r → CZWindow d) :
    StandardFiniteIndexProblem d r N :=
  P.standardData.toProblem fun l => P.dilation.dilationCZEquiv (g l)

/-- The represented source-side Gabor family. -/
def sourceFamily {d r N : ℕ}
    (P : RationalFiniteIndexLatticeProblem d N) (g : Fin r → CZWindow d) :
    FiniteIndexFamilyIndex d r N → SignalSpace d :=
  rationalProblemFamily (P.toRationalFiniteIndexProblem g)

theorem sourceFamily_eq_rationalProblemFamily {d r N : ℕ}
    (P : RationalFiniteIndexLatticeProblem d N) (g : Fin r → CZWindow d) :
    P.sourceFamily g = rationalProblemFamily (P.toRationalFiniteIndexProblem g) :=
  rfl

theorem standardProblemOfSourceWindows_eq_standardProblem {d r N : ℕ}
    (P : RationalFiniteIndexLatticeProblem d N) (g : Fin r → CZWindow d) :
    P.standardProblemOfSourceWindows g = (P.toRationalFiniteIndexProblem g).standardProblem := by
  unfold standardProblemOfSourceWindows toRationalFiniteIndexProblem
    RationalFiniteIndexProblem.standardProblem StandardFiniteIndexConstructionData.toProblem
  apply congrArg
    (fun windows : CZWindowFamily d r =>
      ({ lattice := P.standardData.finiteIndex, windows := windows } :
        StandardFiniteIndexProblem d r N))
  funext l
  simp [CZWindow.dilation, P.dilation.dilationCZEquiv_apply]

/-- Bounds-level transport for the window-free positive rational problem. -/
theorem sourceFamily_hasFrameBounds_iff_standard {d r N : ℕ}
    (P : RationalFiniteIndexLatticeProblem d N) (g : Fin r → CZWindow d) (A B : ℝ) :
    HasFrameBounds (P.sourceFamily g) A B ↔
      HasFrameBounds (standardProblemFamily (P.standardProblemOfSourceWindows g)) A B := by
  have h :=
    rationalProblemFamily_hasFrameBounds_iff_standardProblemFamily
      (P.toRationalFiniteIndexProblem g) A B
  simpa [sourceFamily_eq_rationalProblemFamily P g,
    standardProblemOfSourceWindows_eq_standardProblem P g] using h

end RationalFiniteIndexLatticeProblem

/-- M2a: the abstract rational `C_Z` positive direction. -/
theorem exists_rational_cz_parseval_frame_of_rank_index_gt
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (P : RationalFiniteIndexLatticeProblem d N) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (P.sourceFamily g) := by
  obtain ⟨h, hparseval⟩ :=
    exists_standard_cz_parseval_frame_of_rank_index_gt (Nat.zero_lt_one.trans hd) hgt
      P.standardData
  let g : Fin r → CZWindow d := fun l => P.dilation.dilationCZEquiv.symm (h l)
  refine ⟨g, ?_⟩
  have hstandardProblem :
      P.standardProblemOfSourceWindows g = P.standardData.toProblem h := by
    unfold RationalFiniteIndexLatticeProblem.standardProblemOfSourceWindows
      StandardFiniteIndexConstructionData.toProblem
    apply congrArg
      (fun windows : CZWindowFamily d r =>
        ({ lattice := P.standardData.finiteIndex, windows := windows } :
          StandardFiniteIndexProblem d r N))
    funext l
    simp [g]
  have hstandard :
      IsParsevalFrame (standardProblemFamily (P.standardProblemOfSourceWindows g)) := by
    simpa [hstandardProblem] using hparseval
  exact (P.sourceFamily_hasFrameBounds_iff_standard g 1 1).mpr hstandard

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
