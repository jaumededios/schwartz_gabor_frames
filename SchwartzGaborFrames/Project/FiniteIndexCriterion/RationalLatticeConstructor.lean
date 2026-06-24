/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.MatrixBackedRationalDilation
import SchwartzGaborFrames.Project.FiniteIndexCriterion.PositiveRationalConverse

/-!
# Project/FiniteIndexCriterion/RationalLatticeConstructor

Constructor layer for M2b.

The first constructor is intentionally explicit: it stores the image finite-index lattice data
already in the standard coordinates, together with the `ℤ`-linear phase map relating it to the
source lattice.  Later raw matrix constructors can prove and populate these fields.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Image-lattice data after applying an invertible rational coordinate dilation. -/
structure RationalImageLatticeProblem (d : ℕ) where
  dilation : InvertibleRationalCoordinateDilation d
  sourceLattice : Submodule ℤ (PhaseSpace d)
  phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d
  phaseMapLinear_apply : ∀ p : PhaseSpace d, phaseMapLinear p = dilation.base.phaseMap p
  index : ℕ
  finiteIndex : FiniteIndexOverStandard d index
  imageLattice_eq : finiteIndex.lattice = Submodule.map phaseMapLinear sourceLattice

namespace RationalImageLatticeProblem

/-- The finite index carried by explicit image-lattice data. -/
def imageIndex {d : ℕ} (_raw : RationalImageLatticeProblem d) : ℕ :=
  _raw.index

/-- The image lattice in standard coordinates. -/
def imageLattice {d : ℕ} (raw : RationalImageLatticeProblem d) :
    Submodule ℤ (PhaseSpace d) :=
  raw.finiteIndex.lattice

theorem imageLattice_eq_map {d : ℕ} (raw : RationalImageLatticeProblem d) :
    raw.imageLattice = Submodule.map raw.phaseMapLinear raw.sourceLattice :=
  raw.imageLattice_eq

/-- Build image-lattice data from a chosen invertible rational dilation and explicit
finite-index image data. -/
def ofDilation {d : ℕ}
    (dilation : InvertibleRationalCoordinateDilation d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d, phaseMapLinear p = dilation.base.phaseMap p)
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (imageLattice_eq : finiteIndex.lattice = Submodule.map phaseMapLinear sourceLattice) :
    RationalImageLatticeProblem d where
  dilation := dilation
  sourceLattice := sourceLattice
  phaseMapLinear := phaseMapLinear
  phaseMapLinear_apply := phaseMapLinear_apply
  index := index
  finiteIndex := finiteIndex
  imageLattice_eq := imageLattice_eq

/-- Build image-lattice data when the image lattice has finite quotient over the standard phase
lattice. -/
def ofFiniteQuotientImage {d : ℕ}
    (dilation : InvertibleRationalCoordinateDilation d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d, phaseMapLinear p = dilation.base.phaseMap p)
    (imageLattice : Submodule ℤ (PhaseSpace d))
    (imageLattice_eq : imageLattice = Submodule.map phaseMapLinear sourceLattice)
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice)
    [Finite (StandardQuotientImage imageLattice)] :
    RationalImageLatticeProblem d :=
  let finiteIndex := finiteIndexOverStandardOfFiniteQuotient imageLattice standard_le
  ofDilation dilation sourceLattice phaseMapLinear phaseMapLinear_apply
    (Nat.card (StandardQuotientImage imageLattice)) finiteIndex (by
      change imageLattice = Submodule.map phaseMapLinear sourceLattice
      exact imageLattice_eq)

/-- Build image-lattice data from the mapped source lattice, once the standard phase lattice is
known to lie in the image and the quotient image is finite. -/
def ofFiniteQuotientMap {d : ℕ}
    (dilation : InvertibleRationalCoordinateDilation d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d, phaseMapLinear p = dilation.base.phaseMap p)
    (standard_le :
      standardPhaseLattice (d := d) ≤ Submodule.map phaseMapLinear sourceLattice)
    [Finite (StandardQuotientImage (Submodule.map phaseMapLinear sourceLattice))] :
    RationalImageLatticeProblem d :=
  ofFiniteQuotientImage dilation sourceLattice phaseMapLinear phaseMapLinear_apply
    (Submodule.map phaseMapLinear sourceLattice) rfl standard_le

/-- Build image-lattice data when the image lattice is a full discrete `ℤ`-lattice containing the
standard phase lattice. -/
def ofZLatticeImage {d : ℕ}
    (dilation : InvertibleRationalCoordinateDilation d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d, phaseMapLinear p = dilation.base.phaseMap p)
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (imageLattice_eq : imageLattice = Submodule.map phaseMapLinear sourceLattice)
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice) :
    RationalImageLatticeProblem d :=
  let finiteIndex := finiteIndexOverStandardOfZLattice imageLattice standard_le
  ofDilation dilation sourceLattice phaseMapLinear phaseMapLinear_apply
    (Nat.card (StandardQuotientImage imageLattice)) finiteIndex (by
      change imageLattice = Submodule.map phaseMapLinear sourceLattice
      exact imageLattice_eq)

/-- Build image-lattice data from the mapped source lattice when that image is a full discrete
`ℤ`-lattice containing the standard phase lattice. -/
def ofZLatticeMap {d : ℕ}
    (dilation : InvertibleRationalCoordinateDilation d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d, phaseMapLinear p = dilation.base.phaseMap p)
    [DiscreteTopology (Submodule.map phaseMapLinear sourceLattice)]
    [IsZLattice ℝ (Submodule.map phaseMapLinear sourceLattice)]
    (standard_le :
      standardPhaseLattice (d := d) ≤ Submodule.map phaseMapLinear sourceLattice) :
    RationalImageLatticeProblem d :=
  ofZLatticeImage dilation sourceLattice phaseMapLinear phaseMapLinear_apply
    (Submodule.map phaseMapLinear sourceLattice) rfl standard_le

/-- The standard finite-index construction data attached to the image lattice. -/
def standardConstructionData {d : ℕ} (raw : RationalImageLatticeProblem d) :
    StandardFiniteIndexConstructionData d (raw.imageIndex) :=
  StandardFiniteIndexConstructionData.ofFiniteIndexOverStandard raw.finiteIndex

/-- Build the abstract rational finite-index problem consumed by M2a. -/
def constructRationalFiniteIndexLatticeProblemFromImage {d : ℕ}
    (raw : RationalImageLatticeProblem d) :
    RationalFiniteIndexLatticeProblem d (raw.imageIndex) where
  dilation := raw.dilation
  standardData := raw.standardConstructionData

theorem construct_standardData {d : ℕ} (raw : RationalImageLatticeProblem d) :
    (raw.constructRationalFiniteIndexLatticeProblemFromImage).standardData =
      raw.standardConstructionData :=
  rfl

end RationalImageLatticeProblem

/-- Raw rational matrix/lattice data after the matrix-backed dilation has been chosen.

The raw source lattice is the source lattice of the associated image-lattice problem.  The
phase-index equivalence is stored explicitly so the final frame comparison is a named reindexing
step rather than an implicit quotient argument.
-/
structure RationalMatrixLatticeProblem (d : ℕ) where
  matrixDilation : MatrixBackedRationalDilation d
  imageProblem : RationalImageLatticeProblem d
  imageProblem_dilation :
    imageProblem.dilation = matrixDilation.toInvertibleRationalCoordinateDilation
  rawPhaseIndexEquiv :
    Fin imageProblem.imageIndex × StandardPhaseIndex d ≃
      {p : PhaseSpace d // p ∈ imageProblem.sourceLattice}
  rawPhaseIndexEquiv_phasePoint :
    ∀ i : Fin imageProblem.imageIndex × StandardPhaseIndex d,
      (rawPhaseIndexEquiv i).1 =
        imageProblem.dilation.base.phaseMapInv (imageProblem.finiteIndex.phasePoint i.1 i.2)

namespace RationalMatrixLatticeProblem

/-- The raw source phase lattice. -/
def phaseLattice {d : ℕ} (raw : RationalMatrixLatticeProblem d) :
    Submodule ℤ (PhaseSpace d) :=
  raw.imageProblem.sourceLattice

/-- The finite index carried by the image problem. -/
def matrixIndex {d : ℕ} (raw : RationalMatrixLatticeProblem d) : ℕ :=
  raw.imageProblem.imageIndex

/-- The raw phase-index type. -/
abbrev RawPhaseIndex {d : ℕ} (raw : RationalMatrixLatticeProblem d) : Type :=
  {p : PhaseSpace d // p ∈ raw.phaseLattice}

instance rawPhaseIndex_countable {d : ℕ} (raw : RationalMatrixLatticeProblem d) :
    Countable (RawPhaseIndex raw) :=
  Countable.of_equiv (Fin raw.matrixIndex × StandardPhaseIndex d) raw.rawPhaseIndexEquiv

/-- Read the phase-space point represented by a raw index. -/
def rawPhasePoint {d : ℕ} (_raw : RationalMatrixLatticeProblem d)
    (i : RawPhaseIndex _raw) : PhaseSpace d :=
  i.1

/-- The source-side raw Gabor family over the raw phase lattice. -/
def rawGaborFamily {d r : ℕ} (raw : RationalMatrixLatticeProblem d)
    (g : Fin r → CZWindow d) : Fin r × RawPhaseIndex raw → SignalSpace d :=
  fun i =>
    let p := raw.rawPhasePoint i.2
    timeFreqShiftL2 p.1 p.2 (g i.1).toSignal

/-- Build the abstract rational finite-index problem from the raw data. -/
def constructRationalFiniteIndexLatticeProblem {d : ℕ}
    (raw : RationalMatrixLatticeProblem d) :
    RationalFiniteIndexLatticeProblem d (raw.matrixIndex) :=
  raw.imageProblem.constructRationalFiniteIndexLatticeProblemFromImage

/-- Phase-index equivalence between represented standard-image coordinates and raw source points. -/
def rawPhaseIndexEquiv' {d : ℕ} (raw : RationalMatrixLatticeProblem d) :
    Fin raw.matrixIndex × StandardPhaseIndex d ≃ RawPhaseIndex raw :=
  raw.rawPhaseIndexEquiv

theorem rawPhaseIndexEquiv'_phasePoint {d : ℕ} (raw : RationalMatrixLatticeProblem d)
    (i : Fin raw.matrixIndex × StandardPhaseIndex d) :
    raw.rawPhasePoint (raw.rawPhaseIndexEquiv' i) =
      raw.imageProblem.dilation.base.phaseMapInv
        (raw.imageProblem.finiteIndex.phasePoint i.1 i.2) :=
  raw.rawPhaseIndexEquiv_phasePoint i

/-- Full index equivalence, including the window axis. -/
def rawFullIndexEquiv {d r : ℕ} (raw : RationalMatrixLatticeProblem d) :
    FiniteIndexFamilyIndex d r raw.matrixIndex ≃ Fin r × RawPhaseIndex raw where
  toFun i := (i.1, raw.rawPhaseIndexEquiv' (i.2.1, i.2.2))
  invFun i :=
    let j := (raw.rawPhaseIndexEquiv').symm i.2
    (i.1, j.1, j.2)
  left_inv := by
    intro i
    simp [rawPhaseIndexEquiv']
  right_inv := by
    intro i
    change (i.1, raw.rawPhaseIndexEquiv' ((raw.rawPhaseIndexEquiv').symm i.2)) = i
    rw [Equiv.apply_symm_apply]

/-- Build raw matrix/lattice data from a chosen matrix-backed dilation and explicit source/image
lattice fields.  This is the main constructor for M2b/M2c before specializing the analytic L²
operator. -/
def ofMatrixDilation {d : ℕ}
    (matrixDilation : MatrixBackedRationalDilation d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d)
    (phaseMapLinear_apply : ∀ p : PhaseSpace d,
      phaseMapLinear p =
        matrixDilation.toInvertibleRationalCoordinateDilation.base.phaseMap p)
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (imageLattice_eq : finiteIndex.lattice = Submodule.map phaseMapLinear sourceLattice)
    (rawPhaseIndexEquiv :
      Fin index × StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ sourceLattice})
    (rawPhaseIndexEquiv_phasePoint :
      ∀ i : Fin index × StandardPhaseIndex d,
        (rawPhaseIndexEquiv i).1 =
          matrixDilation.toInvertibleRationalCoordinateDilation.base.phaseMapInv
            (finiteIndex.phasePoint i.1 i.2)) :
    RationalMatrixLatticeProblem d :=
  let imageProblem :=
    RationalImageLatticeProblem.ofDilation
      matrixDilation.toInvertibleRationalCoordinateDilation
      sourceLattice phaseMapLinear phaseMapLinear_apply index finiteIndex imageLattice_eq
  { matrixDilation := matrixDilation
    imageProblem := imageProblem
    imageProblem_dilation := rfl
    rawPhaseIndexEquiv := by
      change Fin index × StandardPhaseIndex d ≃
        {p : PhaseSpace d // p ∈ sourceLattice}
      exact rawPhaseIndexEquiv
    rawPhaseIndexEquiv_phasePoint := by
      intro i
      change (rawPhaseIndexEquiv i).1 =
        matrixDilation.toInvertibleRationalCoordinateDilation.base.phaseMapInv
          (finiteIndex.phasePoint i.1 i.2)
      exact rawPhaseIndexEquiv_phasePoint i }

/-- Build raw matrix/lattice data in the canonical determinant-normalized L² case.  The remaining
inputs are the `C_Z` equivalence compatibility and the explicit source/image lattice data. -/
def ofCanonicalL2 {d : ℕ}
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
            (finiteIndex.phasePoint i.1 i.2)) :
    RationalMatrixLatticeProblem d :=
  ofMatrixDilation
    (MatrixBackedRationalDilation.ofCanonicalL2 A dualTranspose hpairing
      dilationCZEquiv hdilationCZEquiv_toSignal)
    sourceLattice phaseMapLinear phaseMapLinear_apply index finiteIndex imageLattice_eq
    rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint

end RationalMatrixLatticeProblem

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
