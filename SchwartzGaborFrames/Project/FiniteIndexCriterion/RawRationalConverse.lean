/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.RationalLatticeConstructor
import SchwartzGaborFrames.Project.ContinuousCommonZero
import SchwartzGaborFrames.Project.FiniteIndexCriterion.MainAux

/-!
# Project/FiniteIndexCriterion/RawRationalConverse

Raw rational `C_Z` converse assembled from the abstract rational positive theorem and the explicit
raw/index constructor data.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

namespace RationalMatrixLatticeProblem

theorem rawGaborFamily_eq_reindexed_sourceFamily {d r : ℕ}
    (raw : RationalMatrixLatticeProblem d) (g : Fin r → CZWindow d) :
    raw.rawGaborFamily g =
      (raw.constructRationalFiniteIndexLatticeProblem.sourceFamily g) ∘
        (raw.rawFullIndexEquiv (r := r)).symm := by
  funext i
  let j : Fin raw.matrixIndex × StandardPhaseIndex d := (raw.rawPhaseIndexEquiv').symm i.2
  have hpoint :
      raw.rawPhasePoint i.2 =
        raw.imageProblem.dilation.base.phaseMapInv
          (raw.imageProblem.finiteIndex.phasePoint j.1 j.2) := by
    have h := raw.rawPhaseIndexEquiv'_phasePoint j
    simpa [j] using h
  simp [rawGaborFamily, RationalFiniteIndexLatticeProblem.sourceFamily, rationalProblemFamily,
    RationalFiniteIndexProblem.sourcePhasePoint,
    RationalFiniteIndexLatticeProblem.toRationalFiniteIndexProblem,
    constructRationalFiniteIndexLatticeProblem,
    RationalImageLatticeProblem.constructRationalFiniteIndexLatticeProblemFromImage,
    RationalImageLatticeProblem.standardConstructionData,
    RationalImageLatticeProblem.imageIndex,
    StandardFiniteIndexConstructionData.ofFiniteIndexOverStandard, rawFullIndexEquiv, j, hpoint]
  rfl

/-- Raw and represented source families have the same frame bounds after the stored reindexing. -/
theorem rawFamily_hasFrameBounds_iff_representedSourceFamily {d r : ℕ}
    (raw : RationalMatrixLatticeProblem d) (g : Fin r → CZWindow d) (A B : ℝ) :
    HasFrameBounds (raw.rawGaborFamily g) A B ↔
      HasFrameBounds (raw.constructRationalFiniteIndexLatticeProblem.sourceFamily g) A B := by
  rw [raw.rawGaborFamily_eq_reindexed_sourceFamily g]
  exact HasFrameBounds.reindex (raw.rawFullIndexEquiv (r := r))

end RationalMatrixLatticeProblem

/-- M2b: raw rational `C_Z` Parseval converse from explicit raw constructor data. -/
theorem exists_cz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (raw : RationalMatrixLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * raw.matrixIndex) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (raw.rawGaborFamily g) := by
  obtain ⟨g, hparseval⟩ :=
    exists_rational_cz_parseval_frame_of_rank_index_gt hd hgt
      raw.constructRationalFiniteIndexLatticeProblem
  refine ⟨g, ?_⟩
  exact (raw.rawFamily_hasFrameBounds_iff_representedSourceFamily g 1 1).mpr hparseval

namespace RationalMatrixLatticeProblem

/-- Raw rational `C_Z` negative direction for explicit matrix/lattice data. -/
theorem no_raw_cz_frame_of_index_le
    {d r : ℕ} (raw : RationalMatrixLatticeProblem d)
    (hd : 1 < d) (hcard : r * raw.matrixIndex ≤ d)
    (g : Fin r → CZWindow d) :
    ¬ IsFrame (raw.rawGaborFamily g) := by
  intro hraw
  let P := raw.constructRationalFiniteIndexLatticeProblem
  have hsource : IsFrame (P.sourceFamily g) := by
    have hraw' :
        IsFrame ((P.sourceFamily g) ∘ (raw.rawFullIndexEquiv (r := r)).symm) := by
      have hfamily := raw.rawGaborFamily_eq_reindexed_sourceFamily g
      simpa [P] using hfamily ▸ hraw
    exact (IsFrame.reindex (raw.rawFullIndexEquiv (r := r))).mp hraw'
  have hno : NegativeDirectionConclusion (P.toRationalFiniteIndexProblem g) :=
    no_rational_problem_frame_of_targets
      (commonZeroTarget_of_positive_dim (Nat.zero_lt_one.trans hd)) hd hcard
      (P.toRationalFiniteIndexProblem g)
  exact hno (by
    simpa [P, RationalFiniteIndexLatticeProblem.sourceFamily] using hsource)

end RationalMatrixLatticeProblem

/-- Top-level spelling of the raw rational `C_Z` negative direction. -/
theorem no_raw_cz_frame_of_rational_index_le
    {d r : ℕ} (raw : RationalMatrixLatticeProblem d)
    (hd : 1 < d) (hcard : r * raw.matrixIndex ≤ d)
    (g : Fin r → CZWindow d) :
    ¬ IsFrame (raw.rawGaborFamily g) :=
  raw.no_raw_cz_frame_of_index_le hd hcard g

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
