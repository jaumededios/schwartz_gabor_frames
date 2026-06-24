/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.AtomFrameBridge
import BridgeLemmas.FiniteIndexBridge
import SchwartzGaborFrames.Project.FiniteIndexCriterion.MainTheorem

/-!
# Standard-lattice assembly bridge

This file assembles the public comparator predicates with the internal theorem in the case where
the base phase lattice is the standard lattice.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

open SchwartzGaborFrames.Comparator

namespace CommonImpl

open SchwartzGaborFrames.Common
open SchwartzGaborFrames.Project.FiniteIndexCriterion

variable {d r : ℕ} {Λ : PhaseSubgroup d}
variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

private abbrev StandardFiniteIndex (h : standardPhaseLattice (d := d) ≤ Λ) : Type :=
  Fin r × Fin (LatticeIndex h) × StandardPhaseIndex d

private def standardDecomposition
    (h : standardPhaseLattice (d := d) ≤ Λ)
    (p : Λ) : Fin (LatticeIndex h) × StandardPhaseIndex d :=
  let hcomplete := (finiteIndexOverStandardOfLattice (d := d) h).coset_complete p p.2
  let j := Classical.choose hcomplete
  let htail := Classical.choose_spec hcomplete
  let hb := (Classical.choose_spec htail).1
  let a := Classical.choose (exists_standardPhaseIndex_of_mem_standardPhaseLattice hb)
  (j, a)

private theorem standardDecomposition_spec
    (h : standardPhaseLattice (d := d) ≤ Λ)
    (p : Λ) :
    p.1 =
      (finiteIndexOverStandardOfLattice (d := d) h).reps
          (standardDecomposition h p).1 +
        standardPhasePoint (standardDecomposition h p).2 := by
  unfold standardDecomposition
  dsimp only
  let hcomplete := (finiteIndexOverStandardOfLattice (d := d) h).coset_complete p p.2
  let j := Classical.choose hcomplete
  let htail := Classical.choose_spec hcomplete
  let b := Classical.choose htail
  have hb := (Classical.choose_spec htail).1
  have hp := (Classical.choose_spec htail).2
  have ha := Classical.choose_spec (exists_standardPhaseIndex_of_mem_standardPhaseLattice hb)
  let a := Classical.choose (exists_standardPhaseIndex_of_mem_standardPhaseLattice hb)
  calc
    p.1 = (finiteIndexOverStandardOfLattice (d := d) h).reps j + b := hp
    _ = (finiteIndexOverStandardOfLattice (d := d) h).reps j + standardPhasePoint a := by
          rw [ha]

private theorem standardDecomposition_index_unique
    (h : standardPhaseLattice (d := d) ≤ Λ)
    {j : Fin (LatticeIndex h)} {a : StandardPhaseIndex d} :
    (standardDecomposition h
        ⟨(finiteIndexOverStandardOfLattice (d := d) h).phasePoint j a,
          (finiteIndexOverStandardOfLattice (d := d) h).phasePoint_mem_lattice j a⟩).1 = j := by
  let P := finiteIndexOverStandardOfLattice (d := d) h
  let pΛ : Λ := ⟨P.phasePoint j a, P.phasePoint_mem_lattice j a⟩
  have hspec := standardDecomposition_spec h pΛ
  have huniq :=
    P.coset_unique
      (i := (standardDecomposition h pΛ).1) (j := j)
      (h := standardPhasePoint (standardDecomposition h pΛ).2)
      (h' := standardPhasePoint a)
      (by exact Submodule.subset_span ⟨(standardDecomposition h pΛ).2, rfl⟩)
      (by exact Submodule.subset_span ⟨a, rfl⟩)
      (by
        simpa [P, pΛ, FiniteIndexOverStandard.phasePoint] using hspec.symm)
  exact huniq

private theorem standardDecomposition_phase_unique
    (h : standardPhaseLattice (d := d) ≤ Λ)
    {j : Fin (LatticeIndex h)} {a : StandardPhaseIndex d} :
    (standardDecomposition h
        ⟨(finiteIndexOverStandardOfLattice (d := d) h).phasePoint j a,
          (finiteIndexOverStandardOfLattice (d := d) h).phasePoint_mem_lattice j a⟩).2 = a := by
  let P := finiteIndexOverStandardOfLattice (d := d) h
  let pΛ : Λ := ⟨P.phasePoint j a, P.phasePoint_mem_lattice j a⟩
  have hj : (standardDecomposition h pΛ).1 = j :=
    standardDecomposition_index_unique h
  have hspec := standardDecomposition_spec h pΛ
  apply standardPhasePoint_injective
  have hpoint :
      P.reps (standardDecomposition h pΛ).1 +
          standardPhasePoint (standardDecomposition h pΛ).2 =
        P.reps j + standardPhasePoint a := by
    simpa [P, pΛ, FiniteIndexOverStandard.phasePoint] using hspec.symm
  simpa [hj] using hpoint

private def finiteIndexGaborIndexEquiv
    (h : standardPhaseLattice (d := d) ≤ Λ) :
    StandardFiniteIndex (r := r) h ≃ GaborIndex r Λ where
  toFun i :=
    let P := finiteIndexOverStandardOfLattice (d := d) h
    (i.1, ⟨P.phasePoint i.2.1 i.2.2, P.phasePoint_mem_lattice i.2.1 i.2.2⟩)
  invFun i :=
    let decomp := standardDecomposition h i.2
    (i.1, decomp.1, decomp.2)
  left_inv := by
    intro i
    ext <;> simp [standardDecomposition_index_unique h, standardDecomposition_phase_unique h]
  right_inv := by
    intro i
    apply Prod.ext
    · simp
    · apply Subtype.ext
      exact (standardDecomposition_spec h i.2).symm

private theorem standardProblemFamily_eq_reindexed_publicCanonical
    (h : standardPhaseLattice (d := d) ≤ Λ)
    (g : Fin r → SchwartzGaborFrames.Comparator.SignalSpace d) (hg : ∀ j, g j ∈ CZSet d) :
    standardProblemFamily
        { lattice := finiteIndexOverStandardOfLattice (d := d) h
          windows := fun j => commonCZWindowOfMem (hg j) } =
      (fun i : GaborIndex r Λ =>
        SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
          (phasePointOfIndex i).2 (g i.1)) ∘ finiteIndexGaborIndexEquiv (r := r) h := by
  funext i
  simp [standardProblemFamily, SchwartzGaborFrames.Project.finiteIndexCZMultiGaborFamily,
    finiteIndexGaborIndexEquiv, phasePointOfIndex, FiniteIndexOverStandard.phasePoint,
    commonCZWindowOfMem_toSignal]

/-- Public theorem assembled in the standard-base case. -/
theorem rank_index_gt_of_standard_cz_gabor_frame {d r : ℕ}
    (hd : 1 < d)
    (Λ : PhaseSubgroup d)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : standardPhaseLattice (d := d) ≤ Λ)
    (g : Fin r → SchwartzGaborFrames.Comparator.SignalSpace d) (hg : ∀ j, g j ∈ CZSet d) :
    (∃ atoms ∈ GaborSystem Λ g, SchwartzGaborFrames.Comparator.IsFrame atoms) →
      d < r * LatticeIndex hBase := by
  intro hFrame
  by_contra hnot
  have hcard : r * LatticeIndex hBase ≤ d := by omega
  let P : StandardFiniteIndexProblem d r (LatticeIndex hBase) :=
    { lattice := finiteIndexOverStandardOfLattice (d := d) hBase
      windows := fun j => commonCZWindowOfMem (hg j) }
  obtain ⟨atoms, hatoms, hAtomsFrame⟩ := hFrame
  let canonical : GaborIndex r Λ → SchwartzGaborFrames.Comparator.SignalSpace d :=
    fun i =>
      SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
        (phasePointOfIndex i).2 (g i.1)
  have hatoms_eq : atoms = canonical :=
    atoms_eq_timeFreqShiftL2_of_mem_gaborSystem hatoms
  have hCanonicalPublic : SchwartzGaborFrames.Comparator.IsFrame canonical := by
    simpa [hatoms_eq] using hAtomsFrame
  have hCanonicalCommon : SchwartzGaborFrames.Common.IsFrame canonical :=
    (isFrame_iff_common canonical).mp hCanonicalPublic
  have hReindexed :
      SchwartzGaborFrames.Common.IsFrame
        (canonical ∘ finiteIndexGaborIndexEquiv (r := r) hBase) := by
    exact (SchwartzGaborFrames.Common.IsFrame.reindex
      (finiteIndexGaborIndexEquiv (r := r) hBase).symm).mpr hCanonicalCommon
  have hStandard :
      SchwartzGaborFrames.Common.IsFrame (standardProblemFamily P) := by
    rw [standardProblemFamily_eq_reindexed_publicCanonical hBase g hg]
    exact hReindexed
  exact SchwartzGaborFrames.Project.FiniteIndexCriterion.no_standard_cz_frame_of_rank_index_le
    hd hcard P hStandard

/-- Paper-shaped standard-base theorem: existence of `r` `C_Z` frame windows forces
`d < r * [Λ : ℤ^d × ℤ^d]`. -/
theorem rank_index_gt_of_standard_cz_gabor_frame_exists {d r : ℕ}
    (hd : 1 < d)
    (Λ : PhaseSubgroup d)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : standardPhaseLattice (d := d) ≤ Λ) :
    (∃ g : Fin r → SchwartzGaborFrames.Comparator.SignalSpace d,
      (∀ j, g j ∈ CZSet d) ∧
        ∃ atoms ∈ GaborSystem Λ g, SchwartzGaborFrames.Comparator.IsFrame atoms) →
      d < r * LatticeIndex hBase := by
  rintro ⟨g, hg, hFrame⟩
  exact rank_index_gt_of_standard_cz_gabor_frame hd Λ hBase g hg hFrame

end CommonImpl

end SchwartzGaborFrames.BridgeLemmas

end
