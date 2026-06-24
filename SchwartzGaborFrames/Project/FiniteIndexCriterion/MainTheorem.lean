/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.ContinuousCommonZero
import SchwartzGaborFrames.Project.FiniteIndexCriterion.MainAux

/-!
# Project/FiniteIndexCriterion/MainTheorem

Public theorem wrappers for the finite-index criterion scaffold.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

/-- Negative direction of the new theorem for represented rational finite-index `C_Z` systems. -/
theorem no_cz_frame_of_rank_index_le {d r N : ℕ}
    (hd : 1 < d) (hcard : r * N ≤ d)
    (P : RationalFiniteIndexProblem d r N) :
    NegativeDirectionConclusion P :=
  no_rational_problem_frame_of_targets
    (commonZeroTarget_of_positive_dim (Nat.zero_lt_one.trans hd)) hd hcard P

/-- The standard finite-index version, before the rational coordinate-dilation reduction. -/
theorem no_standard_cz_frame_of_rank_index_le {d r N : ℕ}
    (hd : 1 < d) (hcard : r * N ≤ d)
    (P : StandardFiniteIndexProblem d r N) :
    ¬ IsFrame (standardProblemFamily P) :=
  no_standard_problem_frame_of_targets
    (commonZeroTarget_of_positive_dim (Nat.zero_lt_one.trans hd)) hd hcard P

/-- The innermost contradiction, after the shifted standard-lattice representatives are already
available. -/
theorem no_shifted_standard_cz_frame_of_rank_index_le {d r N : ℕ}
    (hd : 1 < d) (hcard : r * N ≤ d)
    (shifted : Fin r × Fin N → CZWindow d) :
    ¬ IsFrame (shiftedStandardCZMultiGaborFamily shifted) :=
  no_standard_shifted_frame_of_targets
    (commonZeroTarget_of_positive_dim (Nat.zero_lt_one.trans hd)) hd hcard shifted

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
