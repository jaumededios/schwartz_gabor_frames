/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CZWindows
import SchwartzGaborFrames.Common.FiniteIndexPhaseLattices
import SchwartzGaborFrames.Common.Frames
import SchwartzGaborFrames.Common.RationalDilation
import SchwartzGaborFrames.Project.GeneralCosetReduction

/-!
# Project/FiniteIndexCriterion/MainDefinitions

The theorem-facing surface for the `C_Z` negative direction in
`SchwartzGaborFrames/ProofSketch/FiniteIndexCriterion.tex`.

This mirrors the existing `Project/MainDefinitions` / `Project/MainAux` / `Project/MainTheorem`
split, but keeps the finite-index criterion scaffold separate from the already proved Schwartz
counterexample.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

/-- A finite family of `C_Z` windows. -/
abbrev CZWindowFamily (d r : ℕ) : Type :=
  Fin r → CZWindow d

/-- The concrete index set obtained from `r` windows, `N` coset representatives, and the
standard lattice `ℤ^d × ℤ^d`. -/
abbrev FiniteIndexFamilyIndex (d r N : ℕ) : Type :=
  Fin r × Fin N × StandardPhaseIndex d

/-- The standard finite-index problem after reducing to `H = ℤ^d × ℤ^d`. -/
structure StandardFiniteIndexProblem (d r N : ℕ) where
  lattice : FiniteIndexOverStandard d N
  windows : CZWindowFamily d r

/-- The family over the finite-index lattice represented by `P`. -/
noncomputable def standardProblemFamily {d r N : ℕ}
    (P : StandardFiniteIndexProblem d r N) :
    FiniteIndexFamilyIndex d r N → SignalSpace d :=
  finiteIndexCZMultiGaborFamily P.lattice P.windows

/-- A rational finite-index problem before reducing by the rational coordinate dilation.

The source family is not arbitrary: its phase points are the inverse image, under the rational
phase map, of the standard finite-index phase points.  After applying `dilation.dilationL2`, the
atoms become exactly the standard problem attached to the dilated windows. -/
structure RationalFiniteIndexProblem (d r N : ℕ) where
  dilation : RationalCoordinateDilation d
  sourceWindows : CZWindowFamily d r
  standardLattice : FiniteIndexOverStandard d N

/-- The standard finite-index problem obtained after applying the rational coordinate dilation. -/
noncomputable def RationalFiniteIndexProblem.standardProblem {d r N : ℕ}
    (P : RationalFiniteIndexProblem d r N) : StandardFiniteIndexProblem d r N where
  lattice := P.standardLattice
  windows := fun i => CZWindow.dilation P.dilation (P.sourceWindows i)

/-- Source-side phase points, before rational coordinate dilation. -/
noncomputable def RationalFiniteIndexProblem.sourcePhasePoint {d r N : ℕ}
    (P : RationalFiniteIndexProblem d r N) (i : FiniteIndexFamilyIndex d r N) :
    PhaseSpace d :=
  P.dilation.phaseMapInv (P.standardLattice.phasePoint i.2.1 i.2.2)

/-- The pre-reduction Gabor family represented by `P`. -/
noncomputable def rationalProblemFamily {d r N : ℕ} (P : RationalFiniteIndexProblem d r N) :
    FiniteIndexFamilyIndex d r N → SignalSpace d :=
  fun i =>
    let p := P.sourcePhasePoint i
    timeFreqShiftL2 p.1 p.2 (P.sourceWindows i.1).toSignal

/-- The negative direction conclusion for a represented rational finite-index problem. -/
def NegativeDirectionConclusion {d r N : ℕ} (P : RationalFiniteIndexProblem d r N) : Prop :=
  ¬ IsFrame (rationalProblemFamily P)

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
