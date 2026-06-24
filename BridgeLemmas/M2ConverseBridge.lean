/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.AtomFrameBridge
import BridgeLemmas.PublicLatticeBridge
import SchwartzGaborFrames.Project.FiniteIndexCriterion.M2Converse

/-!
# Public bridge for the M2 converse endpoint

This file records small presentation-facing consequences of the subfolder M2 theorem without
changing the root comparator file.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

open SchwartzGaborFrames.Comparator

open SchwartzGaborFrames.Project.FiniteIndexCriterion

/-- Public bridge spelling of explicit frame bounds for root-comparator signal families. -/
def HasFrameBounds {ι : Type*} [Countable ι] {d : ℕ}
    (v : ι → SignalSpace d) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧
    ∀ x : SignalSpace d, A * ‖x‖ ^ 2 ≤ ∑' i, ‖@inner ℂ _ _ x (v i)‖ ^ 2 ∧
      ∑' i, ‖@inner ℂ _ _ x (v i)‖ ^ 2 ≤ B * ‖x‖ ^ 2

/-- Public bridge spelling of Parseval frame bounds. -/
def IsParsevalFrame {ι : Type*} [Countable ι] {d : ℕ}
    (v : ι → SignalSpace d) : Prop :=
  HasFrameBounds v 1 1

/-- The public bridge frame-bounds predicate is the internal generic predicate specialized to
`SignalSpace d`. -/
theorem hasFrameBounds_iff_common {ι : Type*} [Countable ι] {d : ℕ}
    (v : ι → SignalSpace d) (A B : ℝ) :
    HasFrameBounds v A B ↔ SchwartzGaborFrames.Common.HasFrameBounds v A B := by
  simp [HasFrameBounds, SchwartzGaborFrames.Common.HasFrameBounds, SignalSpace]

/-- The public bridge Parseval predicate is the internal generic predicate specialized to
`SignalSpace d`. -/
theorem isParsevalFrame_iff_common {ι : Type*} [Countable ι] {d : ℕ}
    (v : ι → SignalSpace d) :
    IsParsevalFrame v ↔ SchwartzGaborFrames.Common.IsParsevalFrame v := by
  exact hasFrameBounds_iff_common v 1 1

theorem IsParsevalFrame.isFrame {ι : Type*} [Countable ι] {d : ℕ}
    {v : ι → SignalSpace d} :
    IsParsevalFrame v → IsFrame v := by
  intro h
  have hcommon : SchwartzGaborFrames.Common.IsParsevalFrame v :=
    (isParsevalFrame_iff_common v).mp h
  exact (isFrame_iff_common v).mpr
    (SchwartzGaborFrames.Common.IsParsevalFrame.isFrame hcommon)

/-- A Schwartz window used by the implementation supplies a public `C_Z` signal. -/
theorem schwartz_toLp_mem_CZ {d : ℕ} (f : SchwartzMap (RealCoord d) ℂ) :
    (f.toLp 2 MeasureTheory.volume : SignalSpace d) ∈ CZSet d := by
  let g := SchwartzGaborFrames.Project.FiniteIndexCriterion.schwartzToCZWindow f
  simpa [schwartzToCZWindow_toSignal] using
    commonCZWindow_mem_CZ g

/-- Public-facing M2c consequence in the canonical `L = Aℤ^d` coordinates.

The conclusion is phrased with the bridge's public `IsParsevalFrame` plus the root comparator's
`CZ` and `GaborSystem` predicates. -/
theorem m2c_exists_public_canonical_dual_phase_product_relIndex_schwartz_gabor_parseval_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : PhaseSubgroup d)
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        (canonicalDualPhaseProductLattice A).toAddSubgroup.relIndex
          sourceLattice.toAddSubgroup) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      let signals : Fin r → SignalSpace d :=
        fun j => (g j).toLp 2 MeasureTheory.volume
      (∀ j, signals j ∈ CZSet d) ∧
        ∃ atoms : GaborIndex r sourceLattice → SignalSpace d,
          atoms ∈ GaborSystem sourceLattice signals ∧ IsParsevalFrame atoms := by
  obtain ⟨g, hparseval⟩ :=
    m2c_exists_canonical_dual_phase_product_relIndex_schwartz_raw_parseval_frame
      A sourceLattice base_le hd hgt
  refine ⟨g, ?_⟩
  dsimp only
  constructor
  · intro j
    exact schwartz_toLp_mem_CZ (g j)
  · let P :=
      CanonicalSchwartzRawLatticeProblem.ofCanonicalDualPhaseProductZLatticeMapStandardTranspose
        A sourceLattice base_le
    let atoms : GaborIndex r sourceLattice → SignalSpace d :=
      fun i =>
        let p : PhaseSpace d := i.2
        SchwartzGaborFrames.Common.timeFreqShiftL2 p.1 p.2
          ((g i.1).toLp 2 MeasureTheory.volume)
    refine ⟨atoms, ?_, ?_⟩
    · intro i
      dsimp only [atoms, phasePointOfIndex]
      exact isTimeFrequencyShiftOf_timeFreqShiftL2
        (i.2 : PhaseSpace d).1 (i.2 : PhaseSpace d).2
        ((g i.1).toLp 2 MeasureTheory.volume)
    · exact (isParsevalFrame_iff_common atoms).mpr (by
        simpa [P, atoms, CanonicalSchwartzRawLatticeProblem.rawFamilySchwartz,
          CanonicalSchwartzRawLatticeProblem.rawPhasePoint, schwartzToCZWindow_toSignal]
          using hparseval)

/-- Public-facing M2c consequence in the canonical `L = Aℤ^d` coordinates, with the numeric
condition stated using the root comparator's `LatticeIndex`. -/
theorem m2c_exists_public_canonical_dual_phase_product_latticeIndex_schwartz_gabor_parseval_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : PhaseSubgroup d)
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt : d < r * LatticeIndex base_le) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      let signals : Fin r → SignalSpace d :=
        fun j => (g j).toLp 2 MeasureTheory.volume
      (∀ j, signals j ∈ CZSet d) ∧
        ∃ atoms : GaborIndex r sourceLattice → SignalSpace d,
          atoms ∈ GaborSystem sourceLattice signals ∧ IsParsevalFrame atoms := by
  exact
    m2c_exists_public_canonical_dual_phase_product_relIndex_schwartz_gabor_parseval_frame
      A sourceLattice base_le hd
      (by simpa [latticeIndex_eq_relIndex base_le] using hgt)

/-- Public-facing M2c consequence in the canonical `L = Aℤ^d` coordinates, weakened to the root
comparator's existential `IsFrame` predicate. -/
theorem m2c_exists_public_canonical_dual_phase_product_relIndex_schwartz_gabor_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : PhaseSubgroup d)
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        (canonicalDualPhaseProductLattice A).toAddSubgroup.relIndex
          sourceLattice.toAddSubgroup) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      let signals : Fin r → SignalSpace d :=
        fun j => (g j).toLp 2 MeasureTheory.volume
      (∀ j, signals j ∈ CZSet d) ∧
        ∃ atoms : GaborIndex r sourceLattice → SignalSpace d,
          atoms ∈ GaborSystem sourceLattice signals ∧ IsFrame atoms := by
  obtain ⟨g, hg, atoms, hatoms, hparseval⟩ :=
    m2c_exists_public_canonical_dual_phase_product_relIndex_schwartz_gabor_parseval_frame
      A sourceLattice base_le hd hgt
  exact ⟨g, hg, atoms, hatoms, IsParsevalFrame.isFrame hparseval⟩

/-- Public-facing M2c consequence in the canonical `L = Aℤ^d` coordinates, stated with
`LatticeIndex` and weakened to the root comparator's existential `IsFrame` predicate. -/
theorem m2c_exists_public_canonical_dual_phase_product_latticeIndex_schwartz_gabor_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : PhaseSubgroup d)
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt : d < r * LatticeIndex base_le) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      let signals : Fin r → SignalSpace d :=
        fun j => (g j).toLp 2 MeasureTheory.volume
      (∀ j, signals j ∈ CZSet d) ∧
        ∃ atoms : GaborIndex r sourceLattice → SignalSpace d,
          atoms ∈ GaborSystem sourceLattice signals ∧ IsFrame atoms := by
  obtain ⟨g, hg, atoms, hatoms, hparseval⟩ :=
    m2c_exists_public_canonical_dual_phase_product_latticeIndex_schwartz_gabor_parseval_frame
      A sourceLattice base_le hd hgt
  exact ⟨g, hg, atoms, hatoms, IsParsevalFrame.isFrame hparseval⟩

end SchwartzGaborFrames.BridgeLemmas

end
