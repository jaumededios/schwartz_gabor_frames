import BridgeLemmas.M2ConverseBridge
import BridgeLemmas.RootNegativeBridge

/-!
# Comparator solution: the `C_Z` TFAE criterion

This module proves the project-backed solution for `CZChallenge.lean`.

It deliberately does not import the challenge module: comparator checks that this module provides
the same theorem surface without using the challenge's `sorry`.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.Comparator

open SchwartzGaborFrames.BridgeLemmas
open SchwartzGaborFrames.Project.FiniteIndexCriterion
open List

/-- A unitary proof-side `CZSet` witness gives a public `CZ` window. -/
private def czOfCZSet {d : ℕ} {f : SignalSpace d} (hf : f ∈ CZSet d) : CZ d :=
  let Z : PhaseSpace d → ℂ := Classical.choose hf
  let hZ := Classical.choose_spec hf
  let ZL2 : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d := Classical.choose hZ.2.2
  let hZL2 := (Classical.choose_spec hZ.2.2).1
  let hZae := (Classical.choose_spec hZ.2.2).2
  let ZL2C : 0 < d → C(SignalSpace d, ZakCodomain d) := fun hd => ⟨ZL2 hd, (ZL2 hd).continuous⟩
  ⟨f, Z, hZ.1, hZ.2.1, ZL2C, by simpa [ZL2C] using hZL2, by simpa [ZL2C] using hZae⟩

/-- A continuous public `CZ` window recovers the canonical unitary proof-side witness. -/
private theorem cz_mem_CZSet {d : ℕ} (f : CZ d) : (f : SignalSpace d) ∈ CZSet d := by
  rcases f.2 with ⟨Z, hZ_cont, hZ_quasi, ZL2, hZL2, hZae⟩
  refine ⟨Z, hZ_cont, hZ_quasi, commonZakL2Public, common_zakL2_isUnitaryZakTransform, ?_⟩
  intro hd
  have hZeq : commonZakL2Public hd (f : SignalSpace d) = ZL2 hd (f : SignalSpace d) := by
    let p : SignalSpace d → Prop := fun f => commonZakL2Public hd f = ZL2 hd f
    apply DenseRange.induction_on (p := p)
      (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
        (p := 2) ENNReal.ofNat_ne_top) (f : SignalSpace d)
    · exact isClosed_eq (commonZakL2Public hd).continuous (ZL2 hd).continuous
    · intro φ
      dsimp [p]
      apply MeasureTheory.Lp.ext
      exact (common_zakL2_isUnitaryZakTransform hd φ).trans (hZL2 hd φ).symm
  rw [hZeq]
  exact hZae hd

/-- The atom subtype is exactly the old proof-side `GaborSystem` predicate after forgetting the
subtype wrapper on the windows. -/
private theorem gaborAtoms_mem_gaborSystem {d r : ℕ}
    {windows : (CZ d)^[r]} {Λ : PhaseSubgroup d} (atoms : GaborAtoms windows Λ) :
    atoms.1 ∈ GaborSystem Λ (fun j => (windows j : SignalSpace d)) := by
  intro i
  simpa [GaborSystem, IsTimeFrequencyShiftOf, timeFrequencyShiftFunction, phasePointOfIndex,
    SignalSpace] using atoms.2 i

private def gaborAtoms_of_mem_gaborSystem {d r : ℕ}
    {signals : Fin r → SignalSpace d} (hCZ : ∀ j, signals j ∈ CZSet d)
    {Λ : PhaseSubgroup d} {atoms : GaborIndex r Λ → SignalSpace d}
    (hatoms : atoms ∈ GaborSystem Λ signals) :
    GaborAtoms (fun j => czOfCZSet (hCZ j)) Λ :=
  ⟨atoms, by
    intro i
    have hi := hatoms i
    simpa [GaborSystem, IsTimeFrequencyShiftOf, timeFrequencyShiftFunction, phasePointOfIndex,
      czOfCZSet, SignalSpace] using hi⟩

private theorem parseval_exact_of_bounds {ι : Type*} [Countable ι] {d : ℕ}
    {atoms : ι → SignalSpace d} :
    SchwartzGaborFrames.BridgeLemmas.IsParsevalFrame atoms →
      SchwartzGaborFrames.Comparator.IsParsevalFrame atoms := by
  intro h f
  rcases h with ⟨_hpos, _hle, hbounds⟩
  rcases hbounds f with ⟨hlower, hupper⟩
  linarith

private theorem isFrame_of_isParsevalFrame {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (atoms : ι → H) :
    SchwartzGaborFrames.Comparator.IsParsevalFrame atoms →
      SchwartzGaborFrames.Comparator.IsFrame atoms := by
  intro h
  refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
  intro f
  have hf := h f
  constructor <;> nlinarith

/--
Negative direction for rational finite-index `C_Z` multiwindow Gabor systems.

If `g₁, ..., gᵣ ∈ C_Z(ℝ^d)` generate a multiwindow Gabor frame over a phase lattice `Λ`
containing `L × L*`, then `d < r * N`, where `N = [Λ : L × L*]`.
-/
private theorem rank_index_gt_of_cz_gabor_frame {d r : ℕ}
    (hd : 1 < d)
    (L : TimeLattice d)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hRational : IsRationalTimeLattice L)
    (Λ : PhaseSubgroup d)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : L.prod (DualLattice L) ≤ Λ) :
    (∃ windows : (CZ d)^[r], ∃ atoms : GaborAtoms windows Λ,
      SchwartzGaborFrames.Comparator.IsFrame atoms) →
      d < r * LatticeIndex hBase := by
  rintro ⟨windows, atoms, hframe⟩
  let signals : Fin r → SignalSpace d := fun j => (windows j : SignalSpace d)
  have hCZ : ∀ j, signals j ∈ CZSet d := fun j => cz_mem_CZSet (windows j)
  have hatoms : atoms.1 ∈ GaborSystem Λ signals := by
    simp [signals, gaborAtoms_mem_gaborSystem atoms]
  have hframe' : SchwartzGaborFrames.Comparator.IsFrame atoms.1 := by
    simpa using hframe
  exact RootNegativeBridge.comparator_rank_index_gt_of_cz_gabor_frame
    hd L hRational Λ hBase ⟨signals, hCZ, atoms.1, hatoms, hframe'⟩

/-- Realize the product `L × Lᵛ` as a canonical dual phase product lattice. -/
private theorem exists_canonicalDualPhaseProduct_eq_base {d : ℕ}
    (L : TimeLattice d) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A : RealCoord d ≃L[ℝ] RealCoord d,
      canonicalDualPhaseProductLattice A = L.prod (DualLattice L) := by
  let bZ : Module.Basis (Fin d) ℤ L := IsZLattice.basis L
  let b : Module.Basis (Fin d) ℝ (RealCoord d) := bZ.ofZLatticeBasis ℝ L
  let A : RealCoord d ≃L[ℝ] RealCoord d := b.equivFun.symm.toContinuousLinearEquiv
  have htime : canonicalTimeLattice A = L := by
    change Submodule.map (coordinateMapIntLinear A)
      (SchwartzGaborFrames.Common.integerLattice (d := d)) = L
    rw [SchwartzGaborFrames.Common.integerLattice]
    rw [Submodule.map_span]
    have hsingle : ∀ i : Fin d,
        coordinateMapIntLinear A (Pi.single i (1 : ℝ)) = b i := by
      intro i
      change A (Pi.single i (1 : ℝ)) = b i
      simp [A, Module.Basis.equivFun_symm_apply]
    have hrange :
        coordinateMapIntLinear A '' Set.range (fun i : Fin d => Pi.single i (1 : ℝ)) =
          Set.range b := by
      ext x
      constructor
      · rintro ⟨_y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hsingle i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Pi.single i (1 : ℝ), ⟨i, rfl⟩, hsingle i⟩
    rw [hrange]
    exact bZ.ofZLatticeBasis_span ℝ L
  refine ⟨A, ?_⟩
  rw [canonicalDualPhaseProductLattice, htime]
  rfl

/-- The positive `C_Z` Parseval-frame direction, in arbitrary rational lattice coordinates. -/
private theorem exists_cz_parseval_gabor_frame_of_rank_index_gt {d r : ℕ}
    (hd : 1 < d)
    (L : TimeLattice d) [DiscreteTopology L] [IsZLattice ℝ L]
    (_hL_rational : IsRationalTimeLattice L)
    (Λ : PhaseSubgroup d) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ_larger : Λ ≥ L.prod (DualLattice L))
    (hgt : d < r * LatticeIndex hΛ_larger) :
    ∃ windows : (CZ d)^[r], ∃ atoms : GaborAtoms windows Λ,
      SchwartzGaborFrames.Comparator.IsParsevalFrame atoms := by
  obtain ⟨A, hbase_eq⟩ := exists_canonicalDualPhaseProduct_eq_base L
  have base_le : canonicalDualPhaseProductLattice A ≤ Λ := by
    rw [hbase_eq]
    exact hΛ_larger
  have hindex : LatticeIndex base_le = LatticeIndex hΛ_larger := by
    rw [latticeIndex_eq_relIndex base_le, latticeIndex_eq_relIndex hΛ_larger]
    rw [hbase_eq]
  have hgt_root : d < r * LatticeIndex base_le := by
    rwa [hindex]
  obtain ⟨g, hgCZ, atoms, hatoms, hparseval⟩ :=
    m2c_exists_public_canonical_dual_phase_product_latticeIndex_schwartz_gabor_parseval_frame
      A Λ base_le hd hgt_root
  let signals : Fin r → SignalSpace d := fun j => (g j).toLp 2 MeasureTheory.volume
  let windows : (CZ d)^[r] := fun j => czOfCZSet (by simpa [signals] using hgCZ j)
  let publicAtoms : GaborAtoms windows Λ :=
    gaborAtoms_of_mem_gaborSystem (signals := signals)
      (by simpa [signals] using hgCZ) (by simpa [signals] using hatoms)
  refine ⟨windows, publicAtoms, ?_⟩
  have hparseval' : SchwartzGaborFrames.Comparator.IsParsevalFrame atoms :=
    parseval_exact_of_bounds hparseval
  simpa using hparseval'

/-- Continuous-Zak Gabor frame criterion over a finite-index phase over-lattice. -/
theorem cz_gabor_frame_tfae {d r : ℕ} (hd : 1 < d)
    (L : Submodule ℤ (ℝ^[d])) [DiscreteTopology L] [IsZLattice ℝ L]
    (Λ : Submodule ℤ (ℝ^[d] × ℝ^[d])) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hL_rational : isRational L) (hΛ_larger : Λ ≥ L.prod (Lᵛ)) :
    TFAE
      [d < r * LatticeIndex hΛ_larger,
       ∃ windows : (CZ d)^[r], ∃ atoms : GaborAtoms windows Λ,
          SchwartzGaborFrames.Comparator.IsFrame atoms,
       ∃ windows : (CZ d)^[r], ∃ atoms : GaborAtoms windows Λ,
          SchwartzGaborFrames.Comparator.IsParsevalFrame atoms] := by
  tfae_have 1 → 3 :=
    exists_cz_parseval_gabor_frame_of_rank_index_gt hd L hL_rational Λ hΛ_larger
  tfae_have 3 → 2 := by
    rintro ⟨windows, atoms, hparseval⟩
    exact ⟨windows, atoms, isFrame_of_isParsevalFrame atoms hparseval⟩
  tfae_have 2 → 1 :=
    rank_index_gt_of_cz_gabor_frame hd L hL_rational Λ hΛ_larger
  tfae_finish

end SchwartzGaborFrames.Comparator

end
