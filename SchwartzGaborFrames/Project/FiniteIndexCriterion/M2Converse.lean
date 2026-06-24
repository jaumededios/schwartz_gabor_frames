/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.RawRationalConverse
import SchwartzGaborFrames.Project.FiniteIndexCriterion.SchwartzRationalDilation

/-!
# Project/FiniteIndexCriterion/M2Converse

Milestone M2 assembly surface.

This module collects the positive rational converse endpoints proved in the subfolder
development:

* M2a: abstract rational `C_Z` Parseval construction;
* M2b: raw rational `C_Z` Parseval construction from explicit matrix/lattice data;
* M2c: Schwartz Parseval strengthening, with the standard inverse-Zak theorem discharged.

The declarations below are thin aliases.  They are meant to make the milestone status easy to audit
without changing the underlying theorem statements.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- M2a endpoint: abstract rational `C_Z` positive direction. -/
theorem m2a_exists_rational_cz_parseval_frame_of_rank_index_gt
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (P : RationalFiniteIndexLatticeProblem d N) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (P.sourceFamily g) :=
  exists_rational_cz_parseval_frame_of_rank_index_gt hd hgt P

/-- M2b endpoint: raw rational `C_Z` positive direction. -/
theorem m2b_exists_raw_cz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (raw : RationalMatrixLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * raw.matrixIndex) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (raw.rawGaborFamily g) :=
  exists_cz_parseval_frame_of_rational_index_gt raw hd hgt

/-- M2c endpoint: abstract rational Schwartz positive direction. -/
theorem m2c_exists_rational_schwartz_parseval_frame_of_rank_index_gt
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (P : SchwartzRationalFiniteIndexLatticeProblem d N) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.sourceFamilySchwartz g) :=
  exists_rational_schwartz_parseval_frame_of_rank_index_gt hd hgt P

/-- M2c endpoint: raw rational Schwartz positive direction. -/
theorem m2c_exists_raw_schwartz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (raw : SchwartzRawRationalLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * raw.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (raw.rawFamilySchwartz g) :=
  exists_raw_schwartz_parseval_frame_of_rational_index_gt raw hd hgt

/-- M2c endpoint in the canonical L² case: raw rational Schwartz positive direction from raw
matrix/lattice data plus proof that its stored L² dilation is determinant-normalized
precomposition. -/
theorem m2c_exists_raw_schwartz_parseval_frame_of_rational_index_gt_of_canonical_l2
    {d r : ℕ} (raw : RationalMatrixLatticeProblem d)
    (hL2 : raw.matrixDilation.matrixDilationL2 =
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv
        raw.matrixDilation.A)
    (hd : 1 < d) (hgt : d < r * raw.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (raw.rawGaborFamily fun l => schwartzToCZWindow (g l)) :=
  exists_raw_schwartz_parseval_frame_of_rational_index_gt_of_canonical_l2 raw hL2 hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction for canonical-L² raw data. -/
theorem m2c_exists_canonical_l2_raw_schwartz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (P : CanonicalL2RawRationalLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * P.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.rawFamilySchwartz g) :=
  P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from explicit canonical-L² raw
matrix/lattice data. -/
theorem m2c_exists_explicit_canonical_l2_raw_schwartz_parseval_frame_of_rational_index_gt
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (dilationCZEquiv : CZWindow d ≃ CZWindow d)
    (hdilationCZEquiv_toSignal : ∀ g : CZWindow d,
      (dilationCZEquiv g).toSignal =
        MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A
          g.toSignal)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d,
      phaseMapLinear p =
        (MatrixBackedRationalDilation.canonicalBase A dualTranspose hpairing
          dilationCZEquiv hdilationCZEquiv_toSignal).phaseMap p)
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (imageLattice_eq : finiteIndex.lattice = Submodule.map phaseMapLinear sourceLattice)
    (rawPhaseIndexEquiv :
      Fin index × StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ sourceLattice})
    (rawPhaseIndexEquiv_phasePoint :
      ∀ i : Fin index × StandardPhaseIndex d,
        (rawPhaseIndexEquiv i).1 =
          (MatrixBackedRationalDilation.canonicalBase A dualTranspose hpairing
            dilationCZEquiv hdilationCZEquiv_toSignal).phaseMapInv
            (finiteIndex.phasePoint i.1 i.2))
    (hd : 1 < d) (hgt : d < r * index) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalL2RawRationalLatticeProblem.ofCanonicalL2
          A dualTranspose hpairing dilationCZEquiv hdilationCZEquiv_toSignal
          sourceLattice phaseMapLinear phaseMapLinear_apply index finiteIndex imageLattice_eq
          rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint).rawFamilySchwartz g) :=
  CanonicalL2RawRationalLatticeProblem.exists_schwartz_parseval_frame_of_canonical_l2_data
    A dualTranspose hpairing dilationCZEquiv hdilationCZEquiv_toSignal sourceLattice
    phaseMapLinear phaseMapLinear_apply index finiteIndex imageLattice_eq rawPhaseIndexEquiv
    rawPhaseIndexEquiv_phasePoint hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction for canonical raw lattice data,
without requiring a global `C_Z` dilation equivalence. -/
theorem m2c_exists_canonical_schwartz_raw_parseval_frame_of_rational_index_gt
    {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * P.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.rawFamilySchwartz g) :=
  P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from explicit canonical phase-map data,
without requiring a global `C_Z` dilation equivalence or a separately supplied phase-map
linearization. -/
theorem m2c_exists_explicit_canonical_phase_map_schwartz_raw_parseval_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (imageLattice_eq :
      finiteIndex.lattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice)
    (rawPhaseIndexEquiv :
      Fin index × StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ sourceLattice})
    (rawPhaseIndexEquiv_phasePoint :
      ∀ i : Fin index × StandardPhaseIndex d,
        (rawPhaseIndexEquiv i).1 =
          canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2))
    (hd : 1 < d) (hgt : d < r * index) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalPhaseMap
          A dualTranspose hpairing sourceLattice index finiteIndex imageLattice_eq
          rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint).rawFamilySchwartz g) :=
  CanonicalSchwartzRawLatticeProblem.exists_schwartz_parseval_frame_of_canonical_phase_map_data
    A dualTranspose hpairing sourceLattice index finiteIndex imageLattice_eq rawPhaseIndexEquiv
    rawPhaseIndexEquiv_phasePoint hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from canonical image-lattice data. -/
theorem m2c_exists_canonical_image_lattice_schwartz_raw_parseval_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (rawPhaseIndexEquiv :
      Fin index × StandardPhaseIndex d ≃
        {p : PhaseSpace d // p ∈ canonicalSourceLatticeOfImage A dualTranspose finiteIndex})
    (rawPhaseIndexEquiv_phasePoint :
      ∀ i : Fin index × StandardPhaseIndex d,
        (rawPhaseIndexEquiv i).1 =
          canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2))
    (hd : 1 < d) (hgt : d < r * index) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalImageLattice
          A dualTranspose hpairing index finiteIndex rawPhaseIndexEquiv
          rawPhaseIndexEquiv_phasePoint).rawFamilySchwartz g) :=
  CanonicalSchwartzRawLatticeProblem.exists_schwartz_parseval_frame_of_canonical_image_lattice_data
    A dualTranspose hpairing index finiteIndex rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint
    hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from canonical image-lattice data with
the canonical finite-index source enumeration. -/
theorem m2c_exists_canonical_image_lattice_schwartz_raw_parseval_frame_canonical_index
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (hd : 1 < d) (hgt : d < r * index) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalImageLatticeCanonicalIndex
          A dualTranspose hpairing index finiteIndex).rawFamilySchwartz g) :=
  CanonicalSchwartzRawLatticeProblem.exists_schwartz_parseval_frame_of_canonical_image_lattice
    A dualTranspose hpairing index finiteIndex hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from canonical image-lattice data,
using the standard-coordinate transpose of `A` as the contragredient frequency map. -/
theorem m2c_exists_canonical_image_lattice_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (hd : 1 < d) (hgt : d < r * index) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalImageLatticeStandardTranspose
          A index finiteIndex).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_image_lattice_standard_transpose
    A index finiteIndex hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full discrete canonical image
lattice, using the standard-coordinate transpose of `A` as the contragredient frequency map. -/
theorem m2c_exists_canonical_zlattice_image_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice)
    (hd : 1 < d)
    (hgt : d < r * Nat.card (StandardQuotientImage imageLattice)) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalZLatticeImageStandardTranspose
          A imageLattice standard_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_zlattice_image_standard_transpose
    A imageLattice standard_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from mapped source/image lattice data,
using the standard-coordinate transpose of `A` as the contragredient frequency map. -/
theorem m2c_exists_canonical_zlattice_map_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (imageLattice_eq :
      imageLattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
          sourceLattice)
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice)
    (hd : 1 < d)
    (hgt : d < r * Nat.card (StandardQuotientImage imageLattice)) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalZLatticeMapStandardTranspose
          A sourceLattice imageLattice imageLattice_eq standard_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_zlattice_map_standard_transpose
    A sourceLattice imageLattice imageLattice_eq standard_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full source lattice whose
canonical image contains the standard lattice, using the standard-coordinate transpose of `A`. -/
theorem m2c_exists_canonical_source_zlattice_map_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (standard_le :
      standardPhaseLattice (d := d) ≤
        Submodule.map
          (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
          sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map
            (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
            sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalSourceZLatticeMapStandardTranspose
          A sourceLattice standard_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_standard_transpose
    A sourceLattice standard_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full source lattice containing
the canonical source-side copy of the standard lattice, using the standard-coordinate transpose of
`A`. -/
theorem m2c_exists_canonical_source_zlattice_base_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le :
      canonicalSourceStandardLattice A (standardTransposeContinuousLinearEquiv A) ≤
        sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map
            (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
            sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalSourceZLatticeMapStandardTransposeOfBaseLe
          A sourceLattice base_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_standard_transpose_of_base_le
    A sourceLattice base_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full source lattice containing
the explicit canonical product lattice `Aℤ^d × (Aᵀ)⁻¹ℤ^d`, using the standard-coordinate
transpose of `A`. -/
theorem m2c_exists_canonical_phase_product_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le :
      canonicalPhaseProductLattice A (standardTransposeContinuousLinearEquiv A) ≤
        sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map
            (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
            sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_phase_product_zlattice_map_standard_transpose
    A sourceLattice base_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full source lattice containing
`L × L*`, where `L = Aℤ^d`. -/
theorem m2c_exists_canonical_dual_phase_product_schwartz_raw_parseval_frame_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map
            (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
            sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalDualPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_dual_phase_product_zlattice_map_standard_transpose
    A sourceLattice base_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full source lattice containing
`L × L*`, with numeric condition stated as `d < r * [Λ : L × L*]`. -/
theorem m2c_exists_canonical_dual_phase_product_index_schwartz_raw_parseval_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt : d < r * canonicalDualPhaseProductIndex A sourceLattice) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalDualPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) :=
  open CanonicalSchwartzRawLatticeProblem in
  exists_schwartz_parseval_frame_of_canonical_dual_phase_product_index_standard_transpose
    A sourceLattice base_le hd hgt

/-- M2c endpoint: raw rational Schwartz positive direction from a full source lattice containing
`L × L*`, with the numeric condition stated directly using the relative index `[Λ : L × L*]`. -/
theorem m2c_exists_canonical_dual_phase_product_relIndex_schwartz_raw_parseval_frame
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        (canonicalDualPhaseProductLattice A).toAddSubgroup.relIndex
          sourceLattice.toAddSubgroup) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((CanonicalSchwartzRawLatticeProblem.ofCanonicalDualPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) :=
  m2c_exists_canonical_dual_phase_product_index_schwartz_raw_parseval_frame
    A sourceLattice base_le hd
    (by
      simpa [canonicalDualPhaseProductIndex_eq_relIndex A sourceLattice base_le] using hgt)

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
