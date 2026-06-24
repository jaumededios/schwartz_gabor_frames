/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.RationalDilation
import SchwartzGaborFrames.Project.GeneralCosetReduction

/-!
# Project/GeneralNegativeTheorem

Axiom-free assembly wrappers for the negative direction of
`SchwartzGaborFrames/ProofSketch/FiniteIndexCriterion.tex`.

This file deliberately does not claim that the rational-dilation and finite-index reductions have
already been proved.  It packages the already formalized standard-lattice contradiction and exposes
the exact theorem shape needed by downstream files.
-/

namespace SchwartzGaborFrames
namespace Project

open Common
open scoped Real Complex MeasureTheory ENNReal

/-- A reduction from a rational finite-index lattice problem to a standard finite-index `C_Z`
system.

The fields here are not used as hidden axioms for the paper theorem.  They are the explicit
interface between this assembly theorem and the still-to-be-formalized rational reduction. -/
structure RationalDilationReduction (d N : ℕ) where
  sourceFamily :
    {r : ℕ} → (Fin r → CZWindow d) →
      Fin r × Fin N × StandardPhaseIndex d → SignalSpace d
  standardSystem :
    {r : ℕ} → (Fin r → CZWindow d) → FiniteIndexCZSystem d r N
  frame_iff_standard :
    ∀ {r : ℕ} (g : Fin r → CZWindow d),
      IsFrame (sourceFamily g) ↔
        IsFrame (shiftedStandardCZMultiGaborFamily (standardSystem g).shifted)

namespace RationalDilationReduction

/-- Negative direction after the rational-dilation reduction has been supplied. -/
theorem no_cz_multiwindow_frame_of_index_le {d r N : ℕ}
    (hzero : CommonZeroTheorem d) (hcard : r * N ≤ d)
    (R : RationalDilationReduction d N) :
    ∀ g : Fin r → CZWindow d, ¬ IsFrame (R.sourceFamily g) := by
  intro g hFrame
  have hStdFrame :
      IsFrame (shiftedStandardCZMultiGaborFamily (R.standardSystem g).shifted) :=
    (R.frame_iff_standard g).mp hFrame
  exact (R.standardSystem g).no_frame_of_card_le hzero hcard hStdFrame

end RationalDilationReduction

/-- Explicit `q = 2` one-window obstruction once the corresponding standard finite-index system
has been constructed. -/
theorem no_cz_onewindow_frame_lambdaQ_two_from_system {d : ℕ}
    (hzero : CommonZeroTheorem d) (hd : 1 < d) (S : FiniteIndexCZSystem d 1 2) :
    ¬ IsFrame (shiftedStandardCZMultiGaborFamily S.shifted) := by
  have hcard : 1 * 2 ≤ d := by omega
  exact S.no_frame_of_card_le hzero hcard

end Project
end SchwartzGaborFrames
