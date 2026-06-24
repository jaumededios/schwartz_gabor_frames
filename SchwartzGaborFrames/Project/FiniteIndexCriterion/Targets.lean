/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.MainDefinitions
import SchwartzGaborFrames.Project.QuasiperiodicCommonZero

/-!
# Project/FiniteIndexCriterion/Targets

Named proof targets for the finite-index criterion negative direction.

These declarations are propositions, not axioms. The scaffold proves the final assembly theorem from
the remaining targets; when a target is discharged, this file should expose the corresponding
theorem rather than leaving it as an assumption of the public result.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

/-- Target form of Theorem `thm:zak_zero`, restricted to the common-zero direction `N ≤ d`. -/
def CommonZeroTarget (d : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι],
    Fintype.card ι ≤ d →
      (s : ι → PhaseSpace d → ℂ) →
        (∀ i, Continuous (s i)) →
          (∀ i, IsZakQuasiperiodic (s i)) →
            ∃ p : PhaseSpace d, ∀ i, s i p = 0

theorem commonZeroTarget_of_commonZeroTheorem {d : ℕ}
    (hzero : CommonZeroTheorem d) : CommonZeroTarget d := by
  intro ι _ hcard s hcont hquasi
  exact hzero.exists_common_zero hcard s hcont hquasi

theorem commonZeroTheorem_of_commonZeroTarget {d : ℕ}
    (hzero : CommonZeroTarget d) : CommonZeroTheorem d where
  exists_common_zero := by
    intro ι _ hcard s hcont hquasi
    exact hzero hcard s hcont hquasi

theorem commonZeroTarget_iff_commonZeroTheorem {d : ℕ} :
    CommonZeroTarget d ↔ CommonZeroTheorem d :=
  ⟨commonZeroTheorem_of_commonZeroTarget, commonZeroTarget_of_commonZeroTheorem⟩

/-- The expected signal and Zak representatives for a shifted `C_Z` window. -/
def CZShiftFormula {d : ℕ} (x ω : RealCoord d) (g shifted : CZWindow d) : Prop :=
  shifted.toSignal = timeFreqShiftL2 x ω g.toSignal ∧
    shifted.Z =
      fun p : PhaseSpace d =>
        Complex.exp (((2 * Real.pi * Common.dotProduct ω p.1 : ℝ) : ℂ) * Complex.I) *
          g.Z (p.1 - x, p.2 - ω)

/-- Target that `C_Z(ℝ^d)` is closed under time-frequency shifts, with the expected formula. -/
def CZShiftClosureTarget (d : ℕ) : Prop :=
  ∀ (x ω : RealCoord d) (g : CZWindow d),
    ∃ shifted : CZWindow d, CZShiftFormula x ω g shifted

theorem czShiftClosureTarget (d : ℕ) : CZShiftClosureTarget d := by
  intro x ω g
  refine ⟨CZWindow.shift x ω g, ?_⟩
  constructor <;> rfl

/-- Target form of the standard-lattice frame criterion: a frame forces positive continuous Zak
energy everywhere. -/
def StandardFrameEnergyTarget (d : ℕ) : Prop :=
  1 < d →
    ∀ {r N : ℕ} (shifted : Fin r × Fin N → CZWindow d),
    IsFrame (shiftedStandardCZMultiGaborFamily shifted) →
      ∀ p : PhaseSpace d, 0 < ∑ i : Fin r × Fin N, ‖(shifted i).Z p‖ ^ 2

/-- The signal-level part of the shifted-coset formulas used by the standard reduction. -/
def ShiftedCosetSignalFormula {d r N : ℕ}
    (P : StandardFiniteIndexProblem d r N) (shifted : Fin r × Fin N → CZWindow d) :
    Prop :=
  ∀ i : Fin r × Fin N,
    (shifted i).toSignal =
      timeFreqShiftL2 (P.lattice.reps i.2).1 (P.lattice.reps i.2).2
        (P.windows i.1).toSignal

/-- Target that the finite-index family over `Λ` is frame-equivalent to the standard-lattice
multiwindow family built from the shifted representatives. -/
def StandardCosetReductionTarget (d r N : ℕ) : Prop :=
  ∀ (P : StandardFiniteIndexProblem d r N) (shifted : Fin r × Fin N → CZWindow d),
    ShiftedCosetSignalFormula P shifted →
      (IsFrame (standardProblemFamily P) ↔
        IsFrame (shiftedStandardCZMultiGaborFamily shifted))

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
