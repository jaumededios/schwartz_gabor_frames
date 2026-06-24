/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.MatrixBackedRationalDilation
import SchwartzGaborFrames.Project.FiniteIndexCriterion.PositiveRationalConverse
import SchwartzGaborFrames.Project.FiniteIndexCriterion.RawRationalConverse
import SchwartzGaborFrames.Project.FiniteIndexCriterion.StandardSchwartzConstruction

/-!
# Project/FiniteIndexCriterion/SchwartzRationalDilation

Schwartz-facing rational dilation interface for M2c.

This file does not prove that a concrete rational matrix preserves Schwartz functions.  It records
the exact fields such a construction must provide and connects Schwartz source families to the
already proved abstract rational `C_Z` source family.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Matrix-backed rational dilation data upgraded with Schwartz preservation. -/
structure SchwartzMatrixBackedRationalDilation (d : ℕ) where
  matrixDilation : MatrixBackedRationalDilation d
  dilationSchwartzEquiv :
    SchwartzMap (RealCoord d) ℂ ≃ SchwartzMap (RealCoord d) ℂ
  dilationSchwartz_toLp :
    ∀ f : SchwartzMap (RealCoord d) ℂ,
      (dilationSchwartzEquiv f).toLp 2 MeasureTheory.volume =
        matrixDilation.matrixDilationL2 (f.toLp 2 MeasureTheory.volume)
  dilationSchwartz_timeFreqShift :
    ∀ (x ω : RealCoord d) (f : SchwartzMap (RealCoord d) ℂ),
      dilationSchwartzEquiv (timeFreqShiftSchwartz x ω f) =
        timeFreqShiftSchwartz (matrixDilation.A.symm x) (matrixDilation.dualTranspose ω)
          (dilationSchwartzEquiv f)

namespace SchwartzMatrixBackedRationalDilation

variable {d : ℕ} (D : SchwartzMatrixBackedRationalDilation d)

/-- Build Schwartz matrix-backed dilation data from the canonical scaled precomposition operator,
once its `toLp` image has been identified with the stored L² dilation. -/
def ofSchwartzScalePrecomp
    (M : MatrixBackedRationalDilation d) (c : ℂˣ)
    (htoLp : ∀ f : SchwartzMap (RealCoord d) ℂ,
      (MatrixBackedRationalDilation.schwartzScalePrecompEquiv M.A c f).toLp 2
          MeasureTheory.volume =
        M.matrixDilationL2 (f.toLp 2 MeasureTheory.volume)) :
    SchwartzMatrixBackedRationalDilation d where
  matrixDilation := M
  dilationSchwartzEquiv := MatrixBackedRationalDilation.schwartzScalePrecompEquiv M.A c
  dilationSchwartz_toLp := htoLp
  dilationSchwartz_timeFreqShift := by
    intro x ω f
    exact M.schwartzScalePrecompEquiv_timeFreqShift c x ω f

/-- Canonical matrix-backed Schwartz dilation constructor using the determinant-normalizing
scalar `|det A|^{1/2}`.  The remaining input is exactly the `toLp` compatibility of this concrete
Schwartz operator with the stored L² dilation. -/
def ofCanonicalSchwartzPrecomp
    (M : MatrixBackedRationalDilation d)
    (htoLp : ∀ f : SchwartzMap (RealCoord d) ℂ,
      (MatrixBackedRationalDilation.schwartzScalePrecompEquiv M.A
          (MatrixBackedRationalDilation.schwartzDilationScaleUnit M.A) f).toLp 2
          MeasureTheory.volume =
        M.matrixDilationL2 (f.toLp 2 MeasureTheory.volume)) :
    SchwartzMatrixBackedRationalDilation d :=
  ofSchwartzScalePrecomp M (MatrixBackedRationalDilation.schwartzDilationScaleUnit M.A) htoLp

/-- Canonical matrix-backed Schwartz dilation constructor when the stored L² dilation is already
the determinant-normalized precomposition equivalence. -/
def ofCanonicalSchwartzPrecompFromL2Eq
    (M : MatrixBackedRationalDilation d)
    (hL2 : M.matrixDilationL2 =
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv M.A) :
    SchwartzMatrixBackedRationalDilation d :=
  ofCanonicalSchwartzPrecomp M (by
    intro f
    rw [MatrixBackedRationalDilation.schwartzScalePrecompEquiv_toLp_canonical]
    rw [hL2])

/-- Build Schwartz matrix-backed dilation data directly from the canonical determinant-normalized
L² matrix-backed constructor. -/
def ofCanonicalL2
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (dilationCZEquiv : CZWindow d ≃ CZWindow d)
    (hdilationCZEquiv_toSignal : ∀ g : CZWindow d,
      (dilationCZEquiv g).toSignal =
        MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A
          g.toSignal) :
    SchwartzMatrixBackedRationalDilation d :=
  let M := MatrixBackedRationalDilation.ofCanonicalL2 A dualTranspose hpairing
    dilationCZEquiv hdilationCZEquiv_toSignal
  ofCanonicalSchwartzPrecompFromL2Eq M (by
    change MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A =
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A
    rfl)

/-- Forget Schwartz data and retain the abstract `C_Z` rational dilation. -/
def toInvertibleRationalCoordinateDilation : InvertibleRationalCoordinateDilation d :=
  D.matrixDilation.toInvertibleRationalCoordinateDilation

end SchwartzMatrixBackedRationalDilation

/-- Window-free rational finite-index data with matrix-backed Schwartz preservation. -/
structure SchwartzRationalFiniteIndexLatticeProblem (d N : ℕ) where
  dilation : SchwartzMatrixBackedRationalDilation d
  standardData : StandardFiniteIndexConstructionData d N

namespace SchwartzRationalFiniteIndexLatticeProblem

/-- The underlying abstract rational `C_Z` problem. -/
def toCZProblem {d N : ℕ} (P : SchwartzRationalFiniteIndexLatticeProblem d N) :
    RationalFiniteIndexLatticeProblem d N where
  dilation := P.dilation.toInvertibleRationalCoordinateDilation
  standardData := P.standardData

/-- Source-side signal family attached to Schwartz windows. -/
def sourceFamilySchwartz {d r N : ℕ}
    (P : SchwartzRationalFiniteIndexLatticeProblem d N)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    FiniteIndexFamilyIndex d r N → SignalSpace d :=
  P.toCZProblem.sourceFamily fun l => schwartzToCZWindow (g l)

theorem sourceFamilySchwartz_to_sourceFamily {d r N : ℕ}
    (P : SchwartzRationalFiniteIndexLatticeProblem d N)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    P.sourceFamilySchwartz g =
      P.toCZProblem.sourceFamily (fun l => schwartzToCZWindow (g l)) :=
  rfl

private theorem standardProblemFamily_eq_of_schwartz_pullback {d r N : ℕ}
    (P : SchwartzRationalFiniteIndexLatticeProblem d N)
    (h : Fin r → SchwartzMap (RealCoord d) ℂ)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ)
    (hg : ∀ l, g l = P.dilation.dilationSchwartzEquiv.symm (h l)) :
    standardProblemFamily
        (P.toCZProblem.standardProblemOfSourceWindows fun l => schwartzToCZWindow (g l)) =
      standardProblemFamily
        (P.standardData.toProblem fun l => schwartzToCZWindow (h l)) := by
  funext i
  have hsignal :
      (P.dilation.toInvertibleRationalCoordinateDilation.dilationCZEquiv
          (schwartzToCZWindow (g i.1))).toSignal =
        (schwartzToCZWindow (h i.1)).toSignal := by
    calc
      (P.dilation.toInvertibleRationalCoordinateDilation.dilationCZEquiv
          (schwartzToCZWindow (g i.1))).toSignal =
          P.dilation.matrixDilation.matrixDilationL2
            (schwartzToCZWindow (g i.1)).toSignal := by
            exact P.dilation.toInvertibleRationalCoordinateDilation.dilationCZEquiv_toSignal
              (schwartzToCZWindow (g i.1))
      _ = P.dilation.matrixDilation.matrixDilationL2
            ((g i.1).toLp 2 MeasureTheory.volume) := by
            rw [schwartzToCZWindow_toSignal]
      _ = (P.dilation.dilationSchwartzEquiv (g i.1)).toLp 2 MeasureTheory.volume := by
            rw [P.dilation.dilationSchwartz_toLp]
      _ = (h i.1).toLp 2 MeasureTheory.volume := by
            rw [hg i.1]
            simp
      _ = (schwartzToCZWindow (h i.1)).toSignal := by
            rw [schwartzToCZWindow_toSignal]
  simp [standardProblemFamily, finiteIndexCZMultiGaborFamily,
    RationalFiniteIndexLatticeProblem.standardProblemOfSourceWindows,
    StandardFiniteIndexConstructionData.toProblem,
    SchwartzRationalFiniteIndexLatticeProblem.toCZProblem, hsignal]

end SchwartzRationalFiniteIndexLatticeProblem

/-- M2c rational Schwartz positive direction, conditional on the standard inverse-Zak theorem for
smooth quasiperiodic sections and on the stored matrix-backed Schwartz dilation data. -/
theorem exists_rational_schwartz_parseval_frame_of_rank_index_gt_of_inverse_zak
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (P : SchwartzRationalFiniteIndexLatticeProblem d N)
    (hinv : StandardInverseZakTheorem d) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.sourceFamilySchwartz g) := by
  obtain ⟨h, hparseval⟩ :=
    exists_standard_schwartz_parseval_frame_of_rank_index_gt_of_inverse_zak hd hgt
      P.standardData hinv
  let g : Fin r → SchwartzMap (RealCoord d) ℂ :=
    fun l => P.dilation.dilationSchwartzEquiv.symm (h l)
  refine ⟨g, ?_⟩
  have hstandard :
      IsParsevalFrame
        (standardProblemFamily
          (P.toCZProblem.standardProblemOfSourceWindows fun l => schwartzToCZWindow (g l))) := by
    rw [SchwartzRationalFiniteIndexLatticeProblem.standardProblemFamily_eq_of_schwartz_pullback
      P h g (fun _ => rfl)]
    exact hparseval
  have hsource :
      IsParsevalFrame
        (P.toCZProblem.sourceFamily fun l => schwartzToCZWindow (g l)) :=
    (P.toCZProblem.sourceFamily_hasFrameBounds_iff_standard
      (fun l => schwartzToCZWindow (g l)) 1 1).mpr hstandard
  simpa [SchwartzRationalFiniteIndexLatticeProblem.sourceFamilySchwartz] using hsource

/-- M2c rational Schwartz positive direction with the standard inverse-Zak theorem discharged. -/
theorem exists_rational_schwartz_parseval_frame_of_rank_index_gt
    {d r N : ℕ} (hd : 1 < d) (hgt : d < r * N)
    (P : SchwartzRationalFiniteIndexLatticeProblem d N) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.sourceFamilySchwartz g) :=
  exists_rational_schwartz_parseval_frame_of_rank_index_gt_of_inverse_zak hd hgt P
    standardInverseZakTheorem

/-- Raw rational matrix/lattice data upgraded with Schwartz-preserving dilation data. -/
structure SchwartzRawRationalLatticeProblem (d : ℕ) where
  raw : RationalMatrixLatticeProblem d
  dilation : SchwartzMatrixBackedRationalDilation d
  dilation_eq :
    raw.constructRationalFiniteIndexLatticeProblem.dilation =
      dilation.toInvertibleRationalCoordinateDilation

namespace SchwartzRawRationalLatticeProblem

/-- The finite index carried by the raw rational lattice data. -/
def matrixIndex {d : ℕ} (raw : SchwartzRawRationalLatticeProblem d) : ℕ :=
  raw.raw.matrixIndex

/-- Build raw Schwartz-rational data when the raw matrix-backed L² dilation is the canonical
determinant-normalized precomposition equivalence. -/
def ofCanonicalSchwartzPrecompFromL2Eq {d : ℕ}
    (raw : RationalMatrixLatticeProblem d)
    (hL2 : raw.matrixDilation.matrixDilationL2 =
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv
        raw.matrixDilation.A) :
    SchwartzRawRationalLatticeProblem d where
  raw := raw
  dilation :=
    SchwartzMatrixBackedRationalDilation.ofCanonicalSchwartzPrecompFromL2Eq
      raw.matrixDilation hL2
  dilation_eq := by
    exact raw.imageProblem_dilation

/-- The raw source-side Gabor family generated by Schwartz windows. -/
def rawFamilySchwartz {d r : ℕ} (raw : SchwartzRawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    Fin r × RationalMatrixLatticeProblem.RawPhaseIndex raw.raw → SignalSpace d :=
  raw.raw.rawGaborFamily fun l => schwartzToCZWindow (g l)

/-- The represented rational finite-index Schwartz problem attached to the raw data. -/
def constructSchwartzRationalFiniteIndexLatticeProblem {d : ℕ}
    (raw : SchwartzRawRationalLatticeProblem d) :
    SchwartzRationalFiniteIndexLatticeProblem d raw.matrixIndex where
  dilation := raw.dilation
  standardData := raw.raw.constructRationalFiniteIndexLatticeProblem.standardData

theorem representedSourceFamily_eq_rawConstruct {d r : ℕ}
    (raw : SchwartzRawRationalLatticeProblem d)
    (g : Fin r → CZWindow d) :
    (raw.constructSchwartzRationalFiniteIndexLatticeProblem.toCZProblem.sourceFamily g) =
      raw.raw.constructRationalFiniteIndexLatticeProblem.sourceFamily g := by
  unfold constructSchwartzRationalFiniteIndexLatticeProblem
    SchwartzRationalFiniteIndexLatticeProblem.toCZProblem
  unfold RationalFiniteIndexLatticeProblem.sourceFamily
    RationalFiniteIndexLatticeProblem.toRationalFiniteIndexProblem
  unfold rationalProblemFamily RationalFiniteIndexProblem.sourcePhasePoint
  funext i
  simp only [RationalCoordinateDilation.phaseMapInv]
  have hbase :
      raw.dilation.toInvertibleRationalCoordinateDilation.base =
        raw.raw.constructRationalFiniteIndexLatticeProblem.dilation.base := by
    exact congrArg InvertibleRationalCoordinateDilation.base raw.dilation_eq.symm
  rw [hbase]
  rfl

theorem rawFamilySchwartz_eq_reindexed_sourceFamily {d r : ℕ}
    (raw : SchwartzRawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    raw.rawFamilySchwartz g =
      (raw.constructSchwartzRationalFiniteIndexLatticeProblem.sourceFamilySchwartz g) ∘
        (raw.raw.rawFullIndexEquiv (r := r)).symm := by
  have hraw :=
    raw.raw.rawGaborFamily_eq_reindexed_sourceFamily (fun l => schwartzToCZWindow (g l))
  unfold rawFamilySchwartz
  rw [hraw]
  rw [SchwartzRationalFiniteIndexLatticeProblem.sourceFamilySchwartz]
  rw [representedSourceFamily_eq_rawConstruct raw (fun l => schwartzToCZWindow (g l))]
  rfl

theorem rawFamilySchwartz_hasFrameBounds_iff_representedSourceFamily {d r : ℕ}
    (raw : SchwartzRawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) (A B : ℝ) :
    HasFrameBounds (raw.rawFamilySchwartz g) A B ↔
      HasFrameBounds (raw.constructSchwartzRationalFiniteIndexLatticeProblem.sourceFamilySchwartz g)
        A B := by
  rw [raw.rawFamilySchwartz_eq_reindexed_sourceFamily g]
  exact HasFrameBounds.reindex (raw.raw.rawFullIndexEquiv (r := r))

end SchwartzRawRationalLatticeProblem

/-- Raw M2c Schwartz Parseval theorem, conditional on the standard inverse-Zak theorem and explicit
raw/matrix constructor data. -/
theorem exists_raw_schwartz_parseval_frame_of_rational_index_gt_of_inverse_zak
    {d r : ℕ} (raw : SchwartzRawRationalLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * raw.matrixIndex)
    (hinv : StandardInverseZakTheorem d) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (raw.rawFamilySchwartz g) := by
  obtain ⟨g, hparseval⟩ :=
    exists_rational_schwartz_parseval_frame_of_rank_index_gt_of_inverse_zak hd hgt
      raw.constructSchwartzRationalFiniteIndexLatticeProblem hinv
  refine ⟨g, ?_⟩
  exact (raw.rawFamilySchwartz_hasFrameBounds_iff_representedSourceFamily g 1 1).mpr hparseval

/-- Raw M2c Schwartz Parseval theorem with the standard inverse-Zak theorem discharged. -/
theorem exists_raw_schwartz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (raw : SchwartzRawRationalLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * raw.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (raw.rawFamilySchwartz g) :=
  exists_raw_schwartz_parseval_frame_of_rational_index_gt_of_inverse_zak raw hd hgt
    standardInverseZakTheorem

/-- Raw M2c Schwartz Parseval theorem in the canonical L² case.  The remaining raw input is the
matrix/lattice data plus proof that its stored L² dilation is the determinant-normalized
precomposition equivalence. -/
theorem exists_raw_schwartz_parseval_frame_of_rational_index_gt_of_canonical_l2
    {d r : ℕ} (raw : RationalMatrixLatticeProblem d)
    (hL2 : raw.matrixDilation.matrixDilationL2 =
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv
        raw.matrixDilation.A)
    (hd : 1 < d) (hgt : d < r * raw.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (raw.rawGaborFamily fun l => schwartzToCZWindow (g l)) := by
  let sraw := SchwartzRawRationalLatticeProblem.ofCanonicalSchwartzPrecompFromL2Eq raw hL2
  obtain ⟨g, hg⟩ := exists_raw_schwartz_parseval_frame_of_rational_index_gt sraw hd hgt
  exact ⟨g, hg⟩

/-- Raw rational matrix/lattice data whose L² dilation is the canonical determinant-normalized
precomposition equivalence.  This is the remaining raw-data surface for M2c after the analytic
Schwartz/L² compatibility has been proved. -/
structure CanonicalL2RawRationalLatticeProblem (d : ℕ) where
  raw : RationalMatrixLatticeProblem d
  canonical_l2 :
    raw.matrixDilation.matrixDilationL2 =
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv
        raw.matrixDilation.A

namespace CanonicalL2RawRationalLatticeProblem

/-- The finite index carried by canonical-L² raw rational data. -/
def matrixIndex {d : ℕ} (P : CanonicalL2RawRationalLatticeProblem d) : ℕ :=
  P.raw.matrixIndex

/-- Build canonical-L² raw rational data directly from the canonical determinant-normalized
matrix-backed dilation constructor and explicit source/image lattice data. -/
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
    CanonicalL2RawRationalLatticeProblem d where
  raw :=
    RationalMatrixLatticeProblem.ofCanonicalL2 A dualTranspose hpairing
      dilationCZEquiv hdilationCZEquiv_toSignal sourceLattice phaseMapLinear
      phaseMapLinear_apply index finiteIndex imageLattice_eq rawPhaseIndexEquiv
      rawPhaseIndexEquiv_phasePoint
  canonical_l2 := by
    change
      (MatrixBackedRationalDilation.ofCanonicalL2 A dualTranspose hpairing
        dilationCZEquiv hdilationCZEquiv_toSignal).matrixDilationL2 =
        MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A
    exact MatrixBackedRationalDilation.ofCanonicalL2_matrixDilationL2
      A dualTranspose hpairing dilationCZEquiv hdilationCZEquiv_toSignal

/-- The raw source-side Gabor family generated by Schwartz windows. -/
def rawFamilySchwartz {d r : ℕ} (P : CanonicalL2RawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    Fin r × RationalMatrixLatticeProblem.RawPhaseIndex P.raw → SignalSpace d :=
  P.raw.rawGaborFamily fun l => schwartzToCZWindow (g l)

/-- Standard-side Schwartz family obtained by applying the canonical determinant-normalized
Schwartz dilation to source Schwartz windows. -/
def standardFamilySchwartzImage {d r : ℕ} (P : CanonicalL2RawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    FiniteIndexFamilyIndex d r P.matrixIndex → SignalSpace d :=
  standardProblemFamily
    (P.raw.imageProblem.standardConstructionData.toProblem fun l =>
      schwartzToCZWindow
        (MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.raw.matrixDilation.A
          (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.raw.matrixDilation.A)
          (g l)))

/-- Applying the canonical L² dilation to the raw source Schwartz family gives the represented
standard-side Schwartz family, up to the stored raw phase-index reindexing. -/
theorem matrixDilationL2_rawFamilySchwartz_eq_reindexed_standardFamilySchwartzImage
    {d r : ℕ} (P : CanonicalL2RawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    (fun i =>
      P.raw.matrixDilation.matrixDilationL2 (P.rawFamilySchwartz g i)) =
      (P.standardFamilySchwartzImage g) ∘ (P.raw.rawFullIndexEquiv (r := r)).symm := by
  funext i
  let j : FiniteIndexFamilyIndex d r P.matrixIndex :=
    (P.raw.rawFullIndexEquiv (r := r)).symm i
  let pImage : PhaseSpace d := P.raw.imageProblem.finiteIndex.phasePoint j.2.1 j.2.2
  have hpoint :
      (i.2 : PhaseSpace d) = P.raw.matrixDilation.base.phaseMapInv pImage := by
    have h := P.raw.rawPhaseIndexEquiv'_phasePoint ((P.raw.rawPhaseIndexEquiv').symm i.2)
    have hdilation := P.raw.imageProblem_dilation
    rw [hdilation] at h
    simpa [j, pImage, RationalMatrixLatticeProblem.rawFullIndexEquiv,
      RationalMatrixLatticeProblem.rawPhasePoint] using h
  have hwindow :
      P.raw.matrixDilation.matrixDilationL2
          ((schwartzToCZWindow (g i.1)).toSignal) =
        (schwartzToCZWindow
          (MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.raw.matrixDilation.A
            (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.raw.matrixDilation.A)
            (g i.1))).toSignal := by
    rw [schwartzToCZWindow_toSignal, schwartzToCZWindow_toSignal]
    rw [P.canonical_l2]
    rw [MatrixBackedRationalDilation.schwartzScalePrecompEquiv_toLp_canonical]
  calc
    P.raw.matrixDilation.matrixDilationL2 (P.rawFamilySchwartz g i) =
        P.raw.matrixDilation.matrixDilationL2
          (timeFreqShiftL2 (P.raw.matrixDilation.base.phaseMapInv pImage).1
            (P.raw.matrixDilation.base.phaseMapInv pImage).2
            (schwartzToCZWindow (g i.1)).toSignal) := by
          unfold rawFamilySchwartz RationalMatrixLatticeProblem.rawGaborFamily
            RationalMatrixLatticeProblem.rawPhasePoint
          rw [hpoint]
    _ = timeFreqShiftL2 pImage.1 pImage.2
          (P.raw.matrixDilation.matrixDilationL2
            (schwartzToCZWindow (g i.1)).toSignal) := by
          exact P.raw.matrixDilation.matrixDilationL2_timeFreqShift_phaseMapInv pImage
            (schwartzToCZWindow (g i.1)).toSignal
    _ = timeFreqShiftL2 pImage.1 pImage.2
          (schwartzToCZWindow
            (MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.raw.matrixDilation.A
              (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.raw.matrixDilation.A)
              (g i.1))).toSignal := by
          rw [hwindow]
    _ = ((P.standardFamilySchwartzImage g) ∘
          (P.raw.rawFullIndexEquiv (r := r)).symm) i := by
          simp [standardFamilySchwartzImage, standardProblemFamily,
            finiteIndexCZMultiGaborFamily, StandardFiniteIndexConstructionData.toProblem,
            RationalImageLatticeProblem.standardConstructionData, pImage, j,
            RationalMatrixLatticeProblem.rawFullIndexEquiv,
            StandardFiniteIndexConstructionData.ofFiniteIndexOverStandard]
          rfl

/-- The raw canonical-L² Schwartz family has frame bounds exactly when its represented
standard-side Schwartz image family has those frame bounds. -/
theorem rawFamilySchwartz_hasFrameBounds_iff_standardFamilySchwartzImage
    {d r : ℕ} (P : CanonicalL2RawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) (A B : ℝ) :
    HasFrameBounds (P.rawFamilySchwartz g) A B ↔
      HasFrameBounds (P.standardFamilySchwartzImage g) A B := by
  let U := P.raw.matrixDilation.matrixDilationL2
  let e := P.raw.rawFullIndexEquiv (r := r)
  have htransport :
      HasFrameBounds (fun i => U (P.rawFamilySchwartz g i)) A B ↔
        HasFrameBounds (P.rawFamilySchwartz g) A B :=
    HasFrameBounds.unitary_iff U
  have hreindex :
      HasFrameBounds ((P.standardFamilySchwartzImage g) ∘ e.symm) A B ↔
        HasFrameBounds (P.standardFamilySchwartzImage g) A B :=
    HasFrameBounds.reindex e
  have hfamily :
      (fun i => U (P.rawFamilySchwartz g i)) =
        (P.standardFamilySchwartzImage g) ∘ e.symm := by
    simpa [U, e] using
      P.matrixDilationL2_rawFamilySchwartz_eq_reindexed_standardFamilySchwartzImage g
  rw [← htransport, hfamily]
  exact hreindex

/-- Forget the canonical-L² wrapper and build the existing raw Schwartz-rational data. -/
def toSchwartzRawRationalLatticeProblem {d : ℕ}
    (P : CanonicalL2RawRationalLatticeProblem d) :
    SchwartzRawRationalLatticeProblem d :=
  SchwartzRawRationalLatticeProblem.ofCanonicalSchwartzPrecompFromL2Eq P.raw P.canonical_l2

theorem rawFamilySchwartz_eq_toSchwartzRaw {d r : ℕ}
    (P : CanonicalL2RawRationalLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    P.rawFamilySchwartz g =
      P.toSchwartzRawRationalLatticeProblem.rawFamilySchwartz g :=
  rfl

/-- M2c raw Schwartz Parseval theorem for canonical-L² raw rational data. -/
theorem exists_schwartz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (P : CanonicalL2RawRationalLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * P.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.rawFamilySchwartz g) := by
  obtain ⟨h, hparseval⟩ :=
    exists_standard_schwartz_parseval_frame_of_rank_index_gt hd hgt
      P.raw.imageProblem.standardConstructionData
  let DSchwartz :=
    MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.raw.matrixDilation.A
      (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.raw.matrixDilation.A)
  let g : Fin r → SchwartzMap (RealCoord d) ℂ := fun l => DSchwartz.symm (h l)
  refine ⟨g, ?_⟩
  have hstandardImage : IsParsevalFrame (P.standardFamilySchwartzImage g) := by
    simpa [standardFamilySchwartzImage, DSchwartz, g] using hparseval
  exact (P.rawFamilySchwartz_hasFrameBounds_iff_standardFamilySchwartzImage g 1 1).mpr
    hstandardImage

/-- M2c raw Schwartz Parseval theorem directly from explicit canonical-L² raw lattice data. -/
theorem exists_schwartz_parseval_frame_of_canonical_l2_data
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
        ((ofCanonicalL2 A dualTranspose hpairing dilationCZEquiv
          hdilationCZEquiv_toSignal sourceLattice phaseMapLinear phaseMapLinear_apply
          index finiteIndex imageLattice_eq rawPhaseIndexEquiv
          rawPhaseIndexEquiv_phasePoint).rawFamilySchwartz g) := by
  let P :=
    ofCanonicalL2 A dualTranspose hpairing dilationCZEquiv
      hdilationCZEquiv_toSignal sourceLattice phaseMapLinear phaseMapLinear_apply
      index finiteIndex imageLattice_eq rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint
  change ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
    IsParsevalFrame (P.rawFamilySchwartz g)
  have hgtP : d < r * P.matrixIndex := by
    change d < r * index
    exact hgt
  exact P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgtP

end CanonicalL2RawRationalLatticeProblem

/-- Standard coordinate vector in `RealCoord d`. -/
def standardCoordinateBasisVector {d : ℕ} (i : Fin d) : RealCoord d :=
  Pi.single i (1 : ℝ)

/-- Standard-coordinate matrix of a continuous linear equivalence on `RealCoord d`. -/
def standardCoordinateMatrix {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) A.toLinearMap

theorem standardCoordinateMatrix_mul_symm {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    standardCoordinateMatrix A * standardCoordinateMatrix A.symm = 1 := by
  rw [standardCoordinateMatrix, standardCoordinateMatrix, ← LinearMap.toMatrix_mul]
  rw [show A.toLinearMap * A.symm.toLinearMap =
    (1 : RealCoord d →ₗ[ℝ] RealCoord d) by
      ext x i
      simp]
  exact LinearMap.toMatrix_one (v₁ := Pi.basisFun ℝ (Fin d))

theorem standardCoordinateMatrix_symm_mul {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    standardCoordinateMatrix A.symm * standardCoordinateMatrix A = 1 := by
  rw [standardCoordinateMatrix, standardCoordinateMatrix, ← LinearMap.toMatrix_mul]
  rw [show A.symm.toLinearMap * A.toLinearMap =
    (1 : RealCoord d →ₗ[ℝ] RealCoord d) by
      ext x i
      simp]
  exact LinearMap.toMatrix_one (v₁ := Pi.basisFun ℝ (Fin d))

theorem standardCoordinateMatrix_transpose_mul_symm_transpose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    (standardCoordinateMatrix A).transpose *
      (standardCoordinateMatrix A.symm).transpose = 1 := by
  have h := congrArg Matrix.transpose (standardCoordinateMatrix_symm_mul A)
  simpa [Matrix.transpose_mul] using h

theorem standardCoordinateMatrix_symm_transpose_mul_transpose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    (standardCoordinateMatrix A.symm).transpose *
      (standardCoordinateMatrix A).transpose = 1 := by
  have h := congrArg Matrix.transpose (standardCoordinateMatrix_mul_symm A)
  simpa [Matrix.transpose_mul] using h

/-- The transpose of a coordinate dilation as a linear equivalence on standard coordinates. -/
def standardTransposeLinearEquiv {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : RealCoord d ≃ₗ[ℝ] RealCoord d :=
  Matrix.toLinOfInv (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
    (M := (standardCoordinateMatrix A).transpose)
    (M' := (standardCoordinateMatrix A.symm).transpose)
    (standardCoordinateMatrix_transpose_mul_symm_transpose A)
    (standardCoordinateMatrix_symm_transpose_mul_transpose A)

/-- The transpose of a coordinate dilation as a continuous linear equivalence. -/
def standardTransposeContinuousLinearEquiv {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : RealCoord d ≃L[ℝ] RealCoord d :=
  ContinuousLinearEquiv.mk (standardTransposeLinearEquiv A)
    (LinearMap.continuous_of_finiteDimensional (standardTransposeLinearEquiv A).toLinearMap)
    (LinearMap.continuous_of_finiteDimensional
      (standardTransposeLinearEquiv A).symm.toLinearMap)

theorem standardTransposeLinearEquiv_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (ω : RealCoord d) (i : Fin d) :
    standardTransposeLinearEquiv A ω i =
      ∑ j, A (standardCoordinateBasisVector i) j * ω j := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin d))
    (Pi.basisFun ℝ (Fin d))
    ((Matrix.toLin (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
      (standardCoordinateMatrix A).transpose)) ω) i
  simpa [standardTransposeLinearEquiv, standardCoordinateMatrix, standardCoordinateBasisVector,
    Pi.basisFun_repr, LinearMap.toMatrix_toLin] using h.symm

theorem standardTransposeContinuousLinearEquiv_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (ω : RealCoord d) (i : Fin d) :
    standardTransposeContinuousLinearEquiv A ω i =
      ∑ j, A (standardCoordinateBasisVector i) j * ω j :=
  standardTransposeLinearEquiv_apply A ω i

theorem continuousLinearEquiv_apply_eq_sum_basisVector {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (t : RealCoord d) (j : Fin d) :
    A t j = ∑ i, t i * A (standardCoordinateBasisVector i) j := by
  have ht : t = ∑ i, t i • standardCoordinateBasisVector i := by
    have h := (Module.Basis.sum_repr (Pi.basisFun ℝ (Fin d)) t).symm
    simpa [Pi.basisFun_repr, standardCoordinateBasisVector] using h
  calc
    A t j = A (∑ i, t i • standardCoordinateBasisVector i) j :=
      congrArg (fun u : RealCoord d => A u j) ht
    _ = (∑ i, t i • A (standardCoordinateBasisVector i)) j := by simp [map_sum]
    _ = ∑ i, t i * A (standardCoordinateBasisVector i) j := by
      simp [Finset.sum_apply]

/-- The standard-coordinate transpose is the contragredient map for the project dot product. -/
theorem standardTransposeContinuousLinearEquiv_pairing {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    ∀ (ω t : RealCoord d), Common.dotProduct (standardTransposeContinuousLinearEquiv A ω) t =
      Common.dotProduct ω (A t) := by
  intro ω t
  change (∑ x, standardTransposeContinuousLinearEquiv A ω x * t x) =
    ∑ x, ω x * A t x
  calc
    (∑ x, standardTransposeContinuousLinearEquiv A ω x * t x) =
        ∑ x, (∑ j, A (standardCoordinateBasisVector x) j * ω j) * t x := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [standardTransposeContinuousLinearEquiv_apply]
    _ = ∑ x, ∑ j, (A (standardCoordinateBasisVector x) j * ω j) * t x := by
      simp [Finset.sum_mul]
    _ = ∑ j, ∑ x, (A (standardCoordinateBasisVector x) j * ω j) * t x := by
      rw [Finset.sum_comm]
    _ = ∑ j, ω j * ∑ x, t x * A (standardCoordinateBasisVector x) j := by
      congr 1
      ext j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _hx
      ring
    _ = ∑ x, ω x * A t x := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [← continuousLinearEquiv_apply_eq_sum_basisVector A t j]

/-- Canonical phase map attached to a determinant-normalized linear coordinate dilation. -/
def canonicalMatrixPhaseMap {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    PhaseSpace d → PhaseSpace d :=
  fun p => (A.symm p.1, dualTranspose p.2)

/-- The canonical phase map as a `ℤ`-linear map on phase space. -/
def canonicalMatrixPhaseMapLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    PhaseSpace d →ₗ[ℤ] PhaseSpace d where
  toFun := canonicalMatrixPhaseMap A dualTranspose
  map_add' := by
    intro p q
    ext i <;> simp [canonicalMatrixPhaseMap, map_add]
  map_smul' := by
    intro n p
    ext i
    · simpa [canonicalMatrixPhaseMap] using congrFun (map_zsmul A.symm n p.1) i
    · simpa [canonicalMatrixPhaseMap] using congrFun (map_zsmul dualTranspose n p.2) i

theorem canonicalMatrixPhaseMapLinear_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapLinear A dualTranspose p =
      canonicalMatrixPhaseMap A dualTranspose p :=
  rfl

/-- The canonical phase map as an `ℝ`-linear map on phase space. -/
def canonicalMatrixPhaseMapRealLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    PhaseSpace d →ₗ[ℝ] PhaseSpace d where
  toFun := canonicalMatrixPhaseMap A dualTranspose
  map_add' := by
    intro p q
    ext i <;> simp [canonicalMatrixPhaseMap, map_add]
  map_smul' := by
    intro c p
    ext i <;> simp [canonicalMatrixPhaseMap]

theorem canonicalMatrixPhaseMapRealLinear_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapRealLinear A dualTranspose p =
      canonicalMatrixPhaseMap A dualTranspose p :=
  rfl

/-- Inverse canonical phase map attached to a determinant-normalized linear coordinate dilation. -/
def canonicalMatrixPhaseMapInv {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    PhaseSpace d → PhaseSpace d :=
  fun p => (A p.1, dualTranspose.symm p.2)

/-- The inverse canonical phase map as a `ℤ`-linear map on phase space. -/
def canonicalMatrixPhaseMapInvLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    PhaseSpace d →ₗ[ℤ] PhaseSpace d where
  toFun := canonicalMatrixPhaseMapInv A dualTranspose
  map_add' := by
    intro p q
    ext i <;> simp [canonicalMatrixPhaseMapInv, map_add]
  map_smul' := by
    intro n p
    ext i
    · simpa [canonicalMatrixPhaseMapInv] using congrFun (map_zsmul A n p.1) i
    · simpa [canonicalMatrixPhaseMapInv] using congrFun (map_zsmul dualTranspose.symm n p.2) i

theorem canonicalMatrixPhaseMapInvLinear_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapInvLinear A dualTranspose p =
      canonicalMatrixPhaseMapInv A dualTranspose p :=
  rfl

/-- The inverse canonical phase map as an `ℝ`-linear map on phase space. -/
def canonicalMatrixPhaseMapInvRealLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    PhaseSpace d →ₗ[ℝ] PhaseSpace d where
  toFun := canonicalMatrixPhaseMapInv A dualTranspose
  map_add' := by
    intro p q
    ext i <;> simp [canonicalMatrixPhaseMapInv, map_add]
  map_smul' := by
    intro c p
    ext i <;> simp [canonicalMatrixPhaseMapInv]

theorem canonicalMatrixPhaseMapInvRealLinear_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapInvRealLinear A dualTranspose p =
      canonicalMatrixPhaseMapInv A dualTranspose p :=
  rfl

theorem canonicalMatrixPhaseMapLinear_invLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapLinear A dualTranspose
        (canonicalMatrixPhaseMapInvLinear A dualTranspose p) = p := by
  ext i <;> simp [canonicalMatrixPhaseMapLinear, canonicalMatrixPhaseMapInvLinear,
    canonicalMatrixPhaseMap, canonicalMatrixPhaseMapInv]

theorem canonicalMatrixPhaseMapInvLinear_linear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapInvLinear A dualTranspose
        (canonicalMatrixPhaseMapLinear A dualTranspose p) = p := by
  ext i <;> simp [canonicalMatrixPhaseMapLinear, canonicalMatrixPhaseMapInvLinear,
    canonicalMatrixPhaseMap, canonicalMatrixPhaseMapInv]

theorem canonicalMatrixPhaseMapLinear_injective {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Function.Injective (canonicalMatrixPhaseMapLinear A dualTranspose) := by
  intro p q hpq
  have h := congrArg (canonicalMatrixPhaseMapInvLinear A dualTranspose) hpq
  simpa [canonicalMatrixPhaseMapInvLinear_linear A dualTranspose] using h

theorem canonicalMatrixPhaseMapRealLinear_invRealLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapRealLinear A dualTranspose
        (canonicalMatrixPhaseMapInvRealLinear A dualTranspose p) = p := by
  exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p

theorem canonicalMatrixPhaseMapInvRealLinear_realLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) (p : PhaseSpace d) :
    canonicalMatrixPhaseMapInvRealLinear A dualTranspose
        (canonicalMatrixPhaseMapRealLinear A dualTranspose p) = p := by
  exact canonicalMatrixPhaseMapInvLinear_linear A dualTranspose p

theorem canonicalMatrixPhaseMapInvRealLinear_injective {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Function.Injective (canonicalMatrixPhaseMapInvRealLinear A dualTranspose) := by
  intro p q hpq
  have h := congrArg (canonicalMatrixPhaseMapRealLinear A dualTranspose) hpq
  simpa [canonicalMatrixPhaseMapRealLinear_invRealLinear A dualTranspose] using h

theorem canonicalMatrixPhaseMapInvRealLinear_surjective {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Function.Surjective (canonicalMatrixPhaseMapInvRealLinear A dualTranspose) := by
  intro p
  exact ⟨canonicalMatrixPhaseMapRealLinear A dualTranspose p,
    canonicalMatrixPhaseMapInvRealLinear_realLinear A dualTranspose p⟩

theorem canonicalMatrixPhaseMapLinear_map_eq_comap_invRealLinear {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d)) :
    Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice =
      ZLattice.comap ℝ sourceLattice
        (canonicalMatrixPhaseMapInvRealLinear A dualTranspose) := by
  ext p
  constructor
  · intro hp
    rcases hp with ⟨u, hu, hup⟩
    change canonicalMatrixPhaseMapInvRealLinear A dualTranspose p ∈ sourceLattice
    have hinv : canonicalMatrixPhaseMapInvRealLinear A dualTranspose p = u := by
      change canonicalMatrixPhaseMapInv A dualTranspose p = u
      rw [← hup]
      exact canonicalMatrixPhaseMapInvLinear_linear A dualTranspose u
    rw [hinv]
    exact hu
  · intro hp
    change canonicalMatrixPhaseMapInvRealLinear A dualTranspose p ∈ sourceLattice at hp
    refine ⟨canonicalMatrixPhaseMapInvRealLinear A dualTranspose p, hp, ?_⟩
    change canonicalMatrixPhaseMap A dualTranspose
      (canonicalMatrixPhaseMapInv A dualTranspose p) = p
    exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p

theorem canonicalMatrixPhaseMapLinear_map_discreteTopology {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d)) [DiscreteTopology sourceLattice] :
    DiscreteTopology
      (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) := by
  rw [canonicalMatrixPhaseMapLinear_map_eq_comap_invRealLinear A dualTranspose sourceLattice]
  exact ZLattice.comap_discreteTopology ℝ sourceLattice
    (LinearMap.continuous_of_finiteDimensional
      (canonicalMatrixPhaseMapInvRealLinear A dualTranspose))
    (canonicalMatrixPhaseMapInvRealLinear_injective A dualTranspose)

theorem canonicalMatrixPhaseMapLinear_map_isZLattice {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice] :
    letI : DiscreteTopology
        (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) :=
      canonicalMatrixPhaseMapLinear_map_discreteTopology A dualTranspose sourceLattice
    IsZLattice ℝ
      (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) := by
  letI : DiscreteTopology
      (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) :=
    canonicalMatrixPhaseMapLinear_map_discreteTopology A dualTranspose sourceLattice
  refine ⟨?_⟩
  rw [canonicalMatrixPhaseMapLinear_map_eq_comap_invRealLinear A dualTranspose sourceLattice]
  exact ZLattice.comap_span_top ℝ sourceLattice (IsZLattice.span_top (K := ℝ)) (by
    intro p _hp
    exact ⟨canonicalMatrixPhaseMapRealLinear A dualTranspose p,
      canonicalMatrixPhaseMapInvRealLinear_realLinear A dualTranspose p⟩)

/-- The Euclidean bilinear form on project coordinates. -/
abbrev euclideanBilinForm (d : ℕ) : LinearMap.BilinForm ℝ (RealCoord d) :=
  Matrix.toBilin' (1 : Matrix (Fin d) (Fin d) ℝ)

theorem euclideanBilinForm_apply {d : ℕ} (x y : RealCoord d) :
    euclideanBilinForm d x y = Common.dotProduct x y := by
  simp [euclideanBilinForm, Common.dotProduct, Matrix.toBilin'_apply, Matrix.one_apply]

/-- Dual lattice with respect to the Euclidean pairing. -/
def dualCoordinateLattice {d : ℕ}
    (L : Submodule ℤ (RealCoord d)) : Submodule ℤ (RealCoord d) :=
  (euclideanBilinForm d).dualSubmodule L

/-- The standard integer coordinate lattice is self-dual for the Euclidean pairing. -/
theorem dualCoordinateLattice_integerLattice {d : ℕ} :
    dualCoordinateLattice (integerLattice (d := d)) = integerLattice (d := d) := by
  ext x
  constructor
  · intro hx
    rw [dualCoordinateLattice, LinearMap.BilinForm.mem_dualSubmodule] at hx
    have hcoord : ∀ i : Fin d, ∃ z : ℤ, (z : ℝ) = x i := by
      intro i
      let e : Fin d → ℤ := Pi.single i 1
      have he : intVec e ∈ integerLattice (d := d) :=
        (integerLattice_mem_iff_exists_intVec _).mpr ⟨e, rfl⟩
      have hmem : euclideanBilinForm d x (intVec e) ∈ (1 : Submodule ℤ ℝ) :=
        hx (intVec e) he
      rcases Submodule.mem_one.mp hmem with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hdot : euclideanBilinForm d x (intVec e) = x i := by
        rw [euclideanBilinForm_apply]
        simp [Common.dotProduct, intVec, e, Pi.single_apply]
      exact hz.trans hdot
    choose n hn using hcoord
    exact (integerLattice_mem_iff_exists_intVec x).mpr ⟨n, by
      ext i
      exact hn i⟩
  · intro hx
    rw [dualCoordinateLattice, LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rcases (integerLattice_mem_iff_exists_intVec x).mp hx with ⟨n, hn⟩
    rcases (integerLattice_mem_iff_exists_intVec y).mp hy with ⟨m, hm⟩
    apply Submodule.mem_one.mpr
    refine ⟨∑ i, n i * m i, ?_⟩
    rw [euclideanBilinForm_apply]
    subst x
    subst y
    simp [Common.dotProduct, intVec]

/-- A continuous real-linear coordinate equivalence, viewed as a `ℤ`-linear map. -/
def coordinateMapIntLinear {d : ℕ} (A : RealCoord d ≃L[ℝ] RealCoord d) :
    RealCoord d →ₗ[ℤ] RealCoord d where
  toFun := A
  map_add' := by
    intro x y
    exact map_add A x y
  map_smul' := by
    intro n x
    ext i
    simpa using congrFun (map_zsmul A n x) i

/-- The time-side lattice `Aℤ^d` attached to a canonical coordinate map. -/
def canonicalTimeLattice {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) : Submodule ℤ (RealCoord d) :=
  Submodule.map (coordinateMapIntLinear A) (integerLattice (d := d))

/-- The frequency-side lattice `(Aᵀ)⁻¹ℤ^d` attached to a canonical coordinate map. -/
def canonicalFrequencyLattice {d : ℕ}
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Submodule ℤ (RealCoord d) :=
  Submodule.map (coordinateMapIntLinear dualTranspose.symm) (integerLattice (d := d))

/-- The dual of `Aℤ^d` is `(Aᵀ)⁻¹ℤ^d` for any map satisfying the project
transpose pairing. -/
theorem dualCoordinateLattice_canonicalTimeLattice {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t)) :
    dualCoordinateLattice (canonicalTimeLattice A) =
      canonicalFrequencyLattice dualTranspose := by
  ext ω
  constructor
  · intro hω
    have hdual :
        dualTranspose ω ∈ dualCoordinateLattice (integerLattice (d := d)) := by
      rw [dualCoordinateLattice, LinearMap.BilinForm.mem_dualSubmodule]
      intro t ht
      rw [dualCoordinateLattice, LinearMap.BilinForm.mem_dualSubmodule] at hω
      have hAt : A t ∈ canonicalTimeLattice A := ⟨t, ht, rfl⟩
      have hmem := hω (A t) hAt
      simpa [euclideanBilinForm_apply, hpairing] using hmem
    have hint : dualTranspose ω ∈ integerLattice (d := d) := by
      simpa [dualCoordinateLattice_integerLattice] using hdual
    exact ⟨dualTranspose ω, hint, by simp [coordinateMapIntLinear]⟩
  · rintro ⟨η, hη, hηω⟩
    rw [dualCoordinateLattice, LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    rcases hz with ⟨t, ht, htz⟩
    have hηdual : η ∈ dualCoordinateLattice (integerLattice (d := d)) := by
      simpa [dualCoordinateLattice_integerLattice] using hη
    rw [dualCoordinateLattice, LinearMap.BilinForm.mem_dualSubmodule] at hηdual
    have hmem := hηdual t ht
    have hω : ω = dualTranspose.symm η := hηω.symm
    subst z
    subst ω
    have htarget :
        euclideanBilinForm d ((coordinateMapIntLinear dualTranspose.symm) η)
          ((coordinateMapIntLinear A) t) =
            euclideanBilinForm d η t := by
      rw [euclideanBilinForm_apply, euclideanBilinForm_apply]
      change Common.dotProduct (dualTranspose.symm η) (A t) = Common.dotProduct η t
      rw [← hpairing (dualTranspose.symm η) t]
      simp
    simpa [htarget] using hmem

/-- Specialization of the dual-lattice identity to the standard-coordinate transpose. -/
theorem dualCoordinateLattice_canonicalTimeLattice_standardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    dualCoordinateLattice (canonicalTimeLattice A) =
      canonicalFrequencyLattice (standardTransposeContinuousLinearEquiv A) :=
  dualCoordinateLattice_canonicalTimeLattice A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A)

/-- The paper-facing source-side product lattice associated with the canonical phase map. -/
def canonicalPhaseProductLattice {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Submodule ℤ (PhaseSpace d) :=
  (canonicalTimeLattice A).prod (canonicalFrequencyLattice dualTranspose)

/-- The paper-facing product lattice `L × L*`, with `L = Aℤ^d`. -/
def canonicalDualPhaseProductLattice {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) :
    Submodule ℤ (PhaseSpace d) :=
  (canonicalTimeLattice A).prod (dualCoordinateLattice (canonicalTimeLattice A))

/-- For the standard-coordinate transpose, the explicit canonical product is `L × L*`. -/
theorem canonicalDualPhaseProductLattice_eq_canonicalPhaseProduct_standardTranspose
    {d : ℕ} (A : RealCoord d ≃L[ℝ] RealCoord d) :
    canonicalDualPhaseProductLattice A =
      canonicalPhaseProductLattice A (standardTransposeContinuousLinearEquiv A) := by
  rw [canonicalDualPhaseProductLattice, canonicalPhaseProductLattice,
    dualCoordinateLattice_canonicalTimeLattice_standardTranspose]

/-- Source-side index `[Λ : L × L*]` for `L = Aℤ^d`. -/
def canonicalDualPhaseProductIndex {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d)) : ℕ :=
  Nat.card (sourceLattice.map (canonicalDualPhaseProductLattice A).mkQ)

/-- The source-side cardinal index is the relative index `[Λ : L × L*]`. -/
theorem canonicalDualPhaseProductIndex_eq_relIndex {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice) :
    canonicalDualPhaseProductIndex A sourceLattice =
      (canonicalDualPhaseProductLattice A).toAddSubgroup.relIndex
        sourceLattice.toAddSubgroup := by
  unfold canonicalDualPhaseProductIndex
  exact quotientImage_natCard_eq_relIndex base_le

/-- The source-side copy of the standard phase lattice for a canonical phase map. -/
def canonicalSourceStandardLattice {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Submodule ℤ (PhaseSpace d) :=
  Submodule.map (canonicalMatrixPhaseMapInvLinear A dualTranspose)
    (standardPhaseLattice (d := d))

/-- The source-side copy of the standard lattice is the explicit product
`Aℤ^d × (Aᵀ)⁻¹ℤ^d`. -/
theorem canonicalSourceStandardLattice_eq_canonicalPhaseProduct {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    canonicalSourceStandardLattice A dualTranspose =
      canonicalPhaseProductLattice A dualTranspose := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [standardPhaseLattice_eq_integerLattice_prod] at hq
    constructor
    · exact ⟨q.1, hq.1, rfl⟩
    · exact ⟨q.2, hq.2, rfl⟩
  · intro hp
    rcases hp with ⟨htime, hfreq⟩
    rcases htime with ⟨x, hx, hxp⟩
    rcases hfreq with ⟨ω, hω, hωp⟩
    refine ⟨(x, ω), ?_, ?_⟩
    · rw [standardPhaseLattice_eq_integerLattice_prod]
      exact ⟨hx, hω⟩
    · simpa [canonicalMatrixPhaseMapInvLinear, canonicalMatrixPhaseMapInv,
        coordinateMapIntLinear] using Prod.ext hxp hωp

/-- The canonical phase map sends the source-side copy of the standard lattice onto the standard
phase lattice. -/
theorem canonicalMatrixPhaseMapLinear_map_sourceStandard {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d) :
    Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose)
        (canonicalSourceStandardLattice A dualTranspose) =
      standardPhaseLattice (d := d) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨u, hu, rfl⟩
    simpa [canonicalMatrixPhaseMapLinear_invLinear A dualTranspose u] using hu
  · intro hp
    refine ⟨canonicalMatrixPhaseMapInvLinear A dualTranspose p, ?_, ?_⟩
    · exact ⟨p, hp, rfl⟩
    · exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p

/-- Under the standard-coordinate transpose, the canonical phase map sends `L × L*` to the
standard phase lattice. -/
theorem canonicalMatrixPhaseMapLinear_map_dualPhaseProduct_standardTranspose
    {d : ℕ} (A : RealCoord d ≃L[ℝ] RealCoord d) :
    Submodule.map (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
        (canonicalDualPhaseProductLattice A) =
      standardPhaseLattice (d := d) := by
  rw [canonicalDualPhaseProductLattice_eq_canonicalPhaseProduct_standardTranspose,
    ← canonicalSourceStandardLattice_eq_canonicalPhaseProduct]
  exact canonicalMatrixPhaseMapLinear_map_sourceStandard
    A (standardTransposeContinuousLinearEquiv A)

/-- The image-side quotient cardinality used by the standard construction is the source-side
index `[Λ : L × L*]`. -/
theorem standardQuotientImage_map_natCard_eq_canonicalDualPhaseProductIndex
    {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice) :
    Nat.card (StandardQuotientImage
      (Submodule.map
        (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
        sourceLattice)) =
      canonicalDualPhaseProductIndex A sourceLattice := by
  let phaseMap :=
    canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A)
  have hstandard :
      standardPhaseLattice (d := d) ≤ Submodule.map phaseMap sourceLattice := by
    rw [← canonicalMatrixPhaseMapLinear_map_dualPhaseProduct_standardTranspose A]
    exact Submodule.map_mono base_le
  have hsource :
      canonicalDualPhaseProductIndex A sourceLattice =
        (canonicalDualPhaseProductLattice A).toAddSubgroup.relIndex
          sourceLattice.toAddSubgroup := by
    exact canonicalDualPhaseProductIndex_eq_relIndex A sourceLattice base_le
  have himage :
      Nat.card (StandardQuotientImage (Submodule.map phaseMap sourceLattice)) =
        (standardPhaseLattice (d := d)).toAddSubgroup.relIndex
          (Submodule.map phaseMap sourceLattice).toAddSubgroup :=
    quotientImage_natCard_eq_relIndex hstandard
  have hrel :=
    AddSubgroup.relIndex_map_map_of_injective
      (f := phaseMap.toAddMonoidHom)
      (canonicalDualPhaseProductLattice A).toAddSubgroup sourceLattice.toAddSubgroup
      (canonicalMatrixPhaseMapLinear_injective A (standardTransposeContinuousLinearEquiv A))
  change
      (Submodule.map phaseMap (canonicalDualPhaseProductLattice A)).toAddSubgroup.relIndex
          (Submodule.map phaseMap sourceLattice).toAddSubgroup =
        (canonicalDualPhaseProductLattice A).toAddSubgroup.relIndex
          sourceLattice.toAddSubgroup at hrel
  rw [canonicalMatrixPhaseMapLinear_map_dualPhaseProduct_standardTranspose] at hrel
  simpa [phaseMap] using himage.trans (hrel.trans hsource.symm)

theorem canonicalSourceStandardLattice_le_iff_standard_le_image {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d)) :
    canonicalSourceStandardLattice A dualTranspose ≤ sourceLattice ↔
      standardPhaseLattice (d := d) ≤
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice := by
  constructor
  · intro hsource p hp
    refine ⟨canonicalMatrixPhaseMapInvLinear A dualTranspose p, ?_, ?_⟩
    · exact hsource ⟨p, hp, rfl⟩
    · exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p
  · intro himage p hp
    rcases hp with ⟨u, hu, hup⟩
    rcases himage hu with ⟨q, hq, hqmap⟩
    have hq_eq : q = canonicalMatrixPhaseMapInvLinear A dualTranspose u := by
      have h := congrArg (canonicalMatrixPhaseMapInvLinear A dualTranspose) hqmap
      simpa [canonicalMatrixPhaseMapInvLinear_linear A dualTranspose] using h
    rw [← hup, ← hq_eq]
    exact hq

theorem standardPhaseLattice_le_canonical_image_of_sourceStandard_le {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (hsource : canonicalSourceStandardLattice A dualTranspose ≤ sourceLattice) :
    standardPhaseLattice (d := d) ≤
      Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice :=
  (canonicalSourceStandardLattice_le_iff_standard_le_image A dualTranspose sourceLattice).mp
    hsource

/-- The source lattice obtained by pulling a finite-index image lattice back through the inverse
canonical phase map. -/
def canonicalSourceLatticeOfImage {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (finiteIndex : FiniteIndexOverStandard d N) : Submodule ℤ (PhaseSpace d) :=
  Submodule.map (canonicalMatrixPhaseMapInvLinear A dualTranspose) finiteIndex.lattice

theorem canonicalImageLattice_eq_map_sourceLatticeOfImage {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (finiteIndex : FiniteIndexOverStandard d N) :
    finiteIndex.lattice =
      Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose)
        (canonicalSourceLatticeOfImage A dualTranspose finiteIndex) := by
  ext p
  constructor
  · intro hp
    refine ⟨canonicalMatrixPhaseMapInvLinear A dualTranspose p, ?_, ?_⟩
    · exact ⟨p, hp, rfl⟩
    · exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p
  · intro hp
    rcases hp with ⟨q, hq, rfl⟩
    unfold canonicalSourceLatticeOfImage at hq
    rcases hq with ⟨u, hu, rfl⟩
    simpa [canonicalMatrixPhaseMapLinear_invLinear A dualTranspose u] using hu

/-- The inverse canonical phase map identifies the image lattice with the canonical source
lattice. -/
def canonicalSourceLatticeEquivImage {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (finiteIndex : FiniteIndexOverStandard d N) :
    {p : PhaseSpace d // p ∈ finiteIndex.lattice} ≃
      {p : PhaseSpace d // p ∈ canonicalSourceLatticeOfImage A dualTranspose finiteIndex} where
  toFun p :=
    ⟨canonicalMatrixPhaseMapInvLinear A dualTranspose p.1, ⟨p.1, p.2, rfl⟩⟩
  invFun p :=
    ⟨canonicalMatrixPhaseMapLinear A dualTranspose p.1, by
      rcases p.2 with ⟨u, hu, hup⟩
      have hlin : canonicalMatrixPhaseMapLinear A dualTranspose p.1 = u := by
        rw [← hup]
        exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose u
      simpa [hlin] using hu⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p.1
  right_inv := by
    intro p
    apply Subtype.ext
    exact canonicalMatrixPhaseMapInvLinear_linear A dualTranspose p.1

/-- Canonical source phase-index equivalence induced from finite-index image-lattice
representatives. -/
def canonicalSourcePhaseIndexEquiv {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (finiteIndex : FiniteIndexOverStandard d N) :
    Fin N × StandardPhaseIndex d ≃
      {p : PhaseSpace d // p ∈ canonicalSourceLatticeOfImage A dualTranspose finiteIndex} :=
  finiteIndex.phasePointEquivLattice.trans
    (canonicalSourceLatticeEquivImage A dualTranspose finiteIndex)

theorem canonicalSourcePhaseIndexEquiv_phasePoint {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (finiteIndex : FiniteIndexOverStandard d N)
    (i : Fin N × StandardPhaseIndex d) :
    (canonicalSourcePhaseIndexEquiv A dualTranspose finiteIndex i).1 =
      canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2) :=
  rfl

/-- If a source lattice maps onto the finite-index image lattice under the canonical phase map,
then the inverse canonical phase map identifies image representatives with source points. -/
def canonicalMappedSourceLatticeEquivImage {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (finiteIndex : FiniteIndexOverStandard d N)
    (imageLattice_eq :
      finiteIndex.lattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) :
    {p : PhaseSpace d // p ∈ finiteIndex.lattice} ≃
      {p : PhaseSpace d // p ∈ sourceLattice} where
  toFun p :=
    ⟨canonicalMatrixPhaseMapInvLinear A dualTranspose p.1, by
      have hpmap :
          p.1 ∈ Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice := by
        simpa [imageLattice_eq] using p.2
      rcases hpmap with ⟨u, hu, hup⟩
      have hinv : canonicalMatrixPhaseMapInvLinear A dualTranspose p.1 = u := by
        rw [← hup]
        exact canonicalMatrixPhaseMapInvLinear_linear A dualTranspose u
      rw [hinv]
      exact hu⟩
  invFun p :=
    ⟨canonicalMatrixPhaseMapLinear A dualTranspose p.1, by
      rw [imageLattice_eq]
      exact ⟨p.1, p.2, rfl⟩⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact canonicalMatrixPhaseMapLinear_invLinear A dualTranspose p.1
  right_inv := by
    intro p
    apply Subtype.ext
    exact canonicalMatrixPhaseMapInvLinear_linear A dualTranspose p.1

/-- Source phase-index equivalence induced by a mapped-source image lattice. -/
def canonicalMappedSourcePhaseIndexEquiv {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (finiteIndex : FiniteIndexOverStandard d N)
    (imageLattice_eq :
      finiteIndex.lattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) :
    Fin N × StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ sourceLattice} :=
  finiteIndex.phasePointEquivLattice.trans
    (canonicalMappedSourceLatticeEquivImage A dualTranspose sourceLattice finiteIndex
      imageLattice_eq)

theorem canonicalMappedSourcePhaseIndexEquiv_phasePoint {d N : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (finiteIndex : FiniteIndexOverStandard d N)
    (imageLattice_eq :
      finiteIndex.lattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice)
    (i : Fin N × StandardPhaseIndex d) :
    (canonicalMappedSourcePhaseIndexEquiv A dualTranspose sourceLattice finiteIndex
      imageLattice_eq i).1 =
      canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2) :=
  rfl

/-- Determinant-normalized precomposition transports a source atom indexed by the inverse
canonical phase map to the corresponding standard-side atom. -/
theorem determinantNormalizedCompL2_timeFreqShift_canonicalPhaseMapInv
    {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (p : PhaseSpace d) (f : SignalSpace d) :
    MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A
        (timeFreqShiftL2 (canonicalMatrixPhaseMapInv A dualTranspose p).1
          (canonicalMatrixPhaseMapInv A dualTranspose p).2 f) =
      timeFreqShiftL2 p.1 p.2
        (MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv A f) := by
  simpa [canonicalMatrixPhaseMapInv] using
    MatrixBackedRationalDilation.determinantNormalizedCompL2_timeFreqShift_of_pairing
      A dualTranspose hpairing (A p.1) (dualTranspose.symm p.2) f

/-- Canonical raw Schwartz lattice data for M2c, avoiding any global `C_Z` dilation
equivalence.  The remaining inputs are the actual rational matrix/lattice facts: a `ℤ`-linear
phase map, finite-index image lattice data, and a raw source-index equivalence. -/
structure CanonicalSchwartzRawLatticeProblem (d : ℕ) where
  A : RealCoord d ≃L[ℝ] RealCoord d
  dualTranspose : RealCoord d ≃L[ℝ] RealCoord d
  dualTranspose_pairing :
    ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t)
  sourceLattice : Submodule ℤ (PhaseSpace d)
  phaseMapLinear : PhaseSpace d →ₗ[ℤ] PhaseSpace d
  phaseMapLinear_apply :
    ∀ p : PhaseSpace d, phaseMapLinear p = canonicalMatrixPhaseMap A dualTranspose p
  index : ℕ
  finiteIndex : FiniteIndexOverStandard d index
  imageLattice_eq : finiteIndex.lattice = Submodule.map phaseMapLinear sourceLattice
  rawPhaseIndexEquiv :
    Fin index × StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ sourceLattice}
  rawPhaseIndexEquiv_phasePoint :
    ∀ i : Fin index × StandardPhaseIndex d,
      (rawPhaseIndexEquiv i).1 =
        canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2)

namespace CanonicalSchwartzRawLatticeProblem

/-- Build canonical raw Schwartz lattice data using the canonical `ℤ`-linear phase map generated
by the linear coordinate dilation. -/
def ofCanonicalPhaseMap {d : ℕ}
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
          canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2)) :
    CanonicalSchwartzRawLatticeProblem d where
  A := A
  dualTranspose := dualTranspose
  dualTranspose_pairing := hpairing
  sourceLattice := sourceLattice
  phaseMapLinear := canonicalMatrixPhaseMapLinear A dualTranspose
  phaseMapLinear_apply := canonicalMatrixPhaseMapLinear_apply A dualTranspose
  index := index
  finiteIndex := finiteIndex
  imageLattice_eq := imageLattice_eq
  rawPhaseIndexEquiv := rawPhaseIndexEquiv
  rawPhaseIndexEquiv_phasePoint := rawPhaseIndexEquiv_phasePoint

/-- Build canonical raw Schwartz lattice data using the canonical source lattice obtained by
pulling the finite-index image lattice back through the inverse canonical phase map. -/
def ofCanonicalImageLattice {d : ℕ}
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
          canonicalMatrixPhaseMapInv A dualTranspose (finiteIndex.phasePoint i.1 i.2)) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalPhaseMap A dualTranspose hpairing
    (canonicalSourceLatticeOfImage A dualTranspose finiteIndex) index finiteIndex
    (canonicalImageLattice_eq_map_sourceLatticeOfImage A dualTranspose finiteIndex)
    rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint

/-- Build canonical raw Schwartz lattice data from a source lattice whose canonical image is the
finite-index image lattice. -/
def ofCanonicalMappedImage {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (imageLattice_eq :
      finiteIndex.lattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalPhaseMap A dualTranspose hpairing sourceLattice index finiteIndex
    imageLattice_eq
    (canonicalMappedSourcePhaseIndexEquiv A dualTranspose sourceLattice finiteIndex
      imageLattice_eq)
    (canonicalMappedSourcePhaseIndexEquiv_phasePoint A dualTranspose sourceLattice finiteIndex
      imageLattice_eq)

/-- Build canonical raw Schwartz lattice data using the canonical source lattice and the canonical
finite-index phase-point enumeration. -/
def ofCanonicalImageLatticeCanonicalIndex {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalImageLattice A dualTranspose hpairing index finiteIndex
    (canonicalSourcePhaseIndexEquiv A dualTranspose finiteIndex)
    (canonicalSourcePhaseIndexEquiv_phasePoint A dualTranspose finiteIndex)

/-- Build canonical raw Schwartz lattice data from mapped source/image lattice data. -/
def ofCanonicalZLatticeMap {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (imageLattice_eq :
      imageLattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice)
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  let finiteIndex := finiteIndexOverStandardOfZLattice imageLattice standard_le
  ofCanonicalMappedImage A dualTranspose hpairing sourceLattice
    (Nat.card (StandardQuotientImage imageLattice)) finiteIndex (by
      change imageLattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice
      exact imageLattice_eq)

/-- Build mapped source/image canonical raw Schwartz data using the standard-coordinate transpose
of `A` as the contragredient frequency map. -/
def ofCanonicalZLatticeMapStandardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (imageLattice_eq :
      imageLattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
          sourceLattice)
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalZLatticeMap A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice imageLattice
    imageLattice_eq standard_le

/-- Build mapped canonical raw Schwartz data when the source lattice is already full and
discrete; the image-lattice full-rank facts are inherited from the canonical phase map. -/
def ofCanonicalSourceZLatticeMap {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (standard_le :
      standardPhaseLattice (d := d) ≤
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d := by
  let imageLattice : Submodule ℤ (PhaseSpace d) :=
    Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice
  letI : DiscreteTopology imageLattice :=
    canonicalMatrixPhaseMapLinear_map_discreteTopology A dualTranspose sourceLattice
  letI : IsZLattice ℝ imageLattice :=
    canonicalMatrixPhaseMapLinear_map_isZLattice A dualTranspose sourceLattice
  exact ofCanonicalZLatticeMap A dualTranspose hpairing sourceLattice imageLattice rfl standard_le

/-- Build mapped canonical raw Schwartz data from a full source lattice, using the
standard-coordinate transpose of `A` as the contragredient frequency map. -/
def ofCanonicalSourceZLatticeMapStandardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (standard_le :
      standardPhaseLattice (d := d) ≤
        Submodule.map
          (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
          sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalSourceZLatticeMap A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice standard_le

/-- Build mapped canonical raw Schwartz data from a full source lattice containing the canonical
source-side copy of the standard phase lattice. -/
def ofCanonicalSourceZLatticeMapOfBaseLe {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalSourceStandardLattice A dualTranspose ≤ sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalSourceZLatticeMap A dualTranspose hpairing sourceLattice
    (standardPhaseLattice_le_canonical_image_of_sourceStandard_le A dualTranspose
      sourceLattice base_le)

/-- Build mapped canonical raw Schwartz data from a full source lattice containing the canonical
source standard lattice, using the standard-coordinate transpose of `A`. -/
def ofCanonicalSourceZLatticeMapStandardTransposeOfBaseLe {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le :
      canonicalSourceStandardLattice A (standardTransposeContinuousLinearEquiv A) ≤
        sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalSourceZLatticeMapOfBaseLe A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice base_le

/-- Build mapped canonical raw Schwartz data from a full source lattice containing the explicit
canonical product lattice `Aℤ^d × (Aᵀ)⁻¹ℤ^d`. -/
def ofCanonicalPhaseProductZLatticeMap {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalPhaseProductLattice A dualTranspose ≤ sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d := by
  have hsource : canonicalSourceStandardLattice A dualTranspose ≤ sourceLattice := by
    rwa [canonicalSourceStandardLattice_eq_canonicalPhaseProduct A dualTranspose]
  exact ofCanonicalSourceZLatticeMapOfBaseLe A dualTranspose hpairing sourceLattice hsource

/-- Build mapped canonical raw Schwartz data from a full source lattice containing the explicit
canonical product lattice, using the standard-coordinate transpose of `A`. -/
def ofCanonicalPhaseProductZLatticeMapStandardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le :
      canonicalPhaseProductLattice A (standardTransposeContinuousLinearEquiv A) ≤
        sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalPhaseProductZLatticeMap A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice base_le

/-- Build mapped canonical raw Schwartz data from a full source lattice containing `L × L*`,
where `L = Aℤ^d`. -/
def ofCanonicalDualPhaseProductZLatticeMapStandardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice) :
    CanonicalSchwartzRawLatticeProblem d := by
  have hphase :
      canonicalPhaseProductLattice A (standardTransposeContinuousLinearEquiv A) ≤
        sourceLattice := by
    rwa [canonicalDualPhaseProductLattice_eq_canonicalPhaseProduct_standardTranspose] at base_le
  exact ofCanonicalPhaseProductZLatticeMapStandardTranspose A sourceLattice hphase

/-- Build canonical raw Schwartz lattice data using the standard-coordinate transpose of `A` and
the canonical finite-index source enumeration. -/
def ofCanonicalImageLatticeStandardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalImageLatticeCanonicalIndex A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) index finiteIndex

/-- Build canonical raw Schwartz lattice data from a full discrete image lattice containing the
standard phase lattice. -/
def ofCanonicalZLatticeImage {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  let finiteIndex := finiteIndexOverStandardOfZLattice imageLattice standard_le
  ofCanonicalImageLatticeCanonicalIndex A dualTranspose hpairing
    (Nat.card (StandardQuotientImage imageLattice)) finiteIndex

/-- Build canonical raw Schwartz lattice data from a full discrete image lattice, using the
standard-coordinate transpose of `A` as the contragredient frequency map. -/
def ofCanonicalZLatticeImageStandardTranspose {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice) :
    CanonicalSchwartzRawLatticeProblem d :=
  ofCanonicalZLatticeImage A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) imageLattice standard_le

/-- The finite index carried by canonical raw Schwartz lattice data. -/
def matrixIndex {d : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) : ℕ :=
  P.index

/-- The standard finite-index construction data attached to the image lattice. -/
def standardConstructionData {d : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) :
    StandardFiniteIndexConstructionData d P.matrixIndex :=
  StandardFiniteIndexConstructionData.ofFiniteIndexOverStandard P.finiteIndex

/-- The source-side raw phase-index type. -/
abbrev RawPhaseIndex {d : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) : Type :=
  {p : PhaseSpace d // p ∈ P.sourceLattice}

instance rawPhaseIndex_countable {d : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) :
    Countable (RawPhaseIndex P) :=
  Countable.of_equiv (Fin P.matrixIndex × StandardPhaseIndex d) P.rawPhaseIndexEquiv

/-- Read the phase-space point represented by a raw index. -/
def rawPhasePoint {d : ℕ} (_P : CanonicalSchwartzRawLatticeProblem d)
    (i : RawPhaseIndex _P) : PhaseSpace d :=
  i.1

/-- Phase-index equivalence between represented standard-image coordinates and raw source
points. -/
def rawPhaseIndexEquiv' {d : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) :
    Fin P.matrixIndex × StandardPhaseIndex d ≃ RawPhaseIndex P :=
  P.rawPhaseIndexEquiv

theorem rawPhaseIndexEquiv'_phasePoint {d : ℕ}
    (P : CanonicalSchwartzRawLatticeProblem d)
    (i : Fin P.matrixIndex × StandardPhaseIndex d) :
    P.rawPhasePoint (P.rawPhaseIndexEquiv' i) =
      canonicalMatrixPhaseMapInv P.A P.dualTranspose
        (P.finiteIndex.phasePoint i.1 i.2) :=
  P.rawPhaseIndexEquiv_phasePoint i

/-- Full index equivalence, including the window axis. -/
def rawFullIndexEquiv {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) :
    FiniteIndexFamilyIndex d r P.matrixIndex ≃ Fin r × RawPhaseIndex P where
  toFun i := (i.1, P.rawPhaseIndexEquiv' (i.2.1, i.2.2))
  invFun i :=
    let j := (P.rawPhaseIndexEquiv').symm i.2
    (i.1, j.1, j.2)
  left_inv := by
    intro i
    simp [rawPhaseIndexEquiv']
  right_inv := by
    intro i
    change (i.1, P.rawPhaseIndexEquiv' ((P.rawPhaseIndexEquiv').symm i.2)) = i
    rw [Equiv.apply_symm_apply]

instance rawFamilyIndex_countable {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) :
    Countable (Fin r × RawPhaseIndex P) :=
  Countable.of_equiv (FiniteIndexFamilyIndex d r P.matrixIndex) (P.rawFullIndexEquiv (r := r))

/-- The raw source-side Gabor family generated by Schwartz windows. -/
def rawFamilySchwartz {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    Fin r × RawPhaseIndex P → SignalSpace d :=
  fun i =>
    let p := P.rawPhasePoint i.2
    timeFreqShiftL2 p.1 p.2 (schwartzToCZWindow (g i.1)).toSignal

/-- Standard-side Schwartz family obtained by applying the canonical determinant-normalized
Schwartz dilation to source Schwartz windows. -/
def standardFamilySchwartzImage {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    FiniteIndexFamilyIndex d r P.matrixIndex → SignalSpace d :=
  standardProblemFamily
    (P.standardConstructionData.toProblem fun l =>
      schwartzToCZWindow
        (MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.A
          (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.A) (g l)))

/-- Applying determinant-normalized precomposition to the raw source Schwartz family gives the
standard-side Schwartz image family, up to the stored raw phase-index reindexing. -/
theorem determinantNormalizedCompL2_rawFamilySchwartz_eq_reindexed_standardFamilySchwartzImage
    {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) :
    (fun i =>
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv P.A
        (P.rawFamilySchwartz g i)) =
      (P.standardFamilySchwartzImage g) ∘ (P.rawFullIndexEquiv (r := r)).symm := by
  funext i
  let j : FiniteIndexFamilyIndex d r P.matrixIndex := (P.rawFullIndexEquiv (r := r)).symm i
  let pImage : PhaseSpace d := P.finiteIndex.phasePoint j.2.1 j.2.2
  have hpoint :
      (i.2 : PhaseSpace d) = canonicalMatrixPhaseMapInv P.A P.dualTranspose pImage := by
    have h := P.rawPhaseIndexEquiv'_phasePoint ((P.rawPhaseIndexEquiv').symm i.2)
    simpa [j, pImage, rawFullIndexEquiv, rawPhasePoint] using h
  have hwindow :
      MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv P.A
          ((schwartzToCZWindow (g i.1)).toSignal) =
        (schwartzToCZWindow
          (MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.A
            (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.A)
            (g i.1))).toSignal := by
    rw [schwartzToCZWindow_toSignal, schwartzToCZWindow_toSignal]
    rw [MatrixBackedRationalDilation.schwartzScalePrecompEquiv_toLp_canonical]
  calc
    MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv P.A
        (P.rawFamilySchwartz g i) =
        MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv P.A
          (timeFreqShiftL2 (canonicalMatrixPhaseMapInv P.A P.dualTranspose pImage).1
            (canonicalMatrixPhaseMapInv P.A P.dualTranspose pImage).2
            (schwartzToCZWindow (g i.1)).toSignal) := by
          unfold rawFamilySchwartz rawPhasePoint
          rw [hpoint]
    _ = timeFreqShiftL2 pImage.1 pImage.2
          (MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv P.A
            (schwartzToCZWindow (g i.1)).toSignal) := by
          exact determinantNormalizedCompL2_timeFreqShift_canonicalPhaseMapInv
            P.A P.dualTranspose P.dualTranspose_pairing pImage
            (schwartzToCZWindow (g i.1)).toSignal
    _ = timeFreqShiftL2 pImage.1 pImage.2
          (schwartzToCZWindow
            (MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.A
              (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.A)
              (g i.1))).toSignal := by
          rw [hwindow]
    _ = ((P.standardFamilySchwartzImage g) ∘ (P.rawFullIndexEquiv (r := r)).symm) i := by
          simp [standardFamilySchwartzImage, standardProblemFamily,
            finiteIndexCZMultiGaborFamily, StandardFiniteIndexConstructionData.toProblem,
            standardConstructionData, pImage, j, rawFullIndexEquiv,
            StandardFiniteIndexConstructionData.ofFiniteIndexOverStandard]
          rfl

/-- The raw canonical Schwartz family has frame bounds exactly when its represented standard-side
Schwartz image family has those frame bounds. -/
theorem rawFamilySchwartz_hasFrameBounds_iff_standardFamilySchwartzImage
    {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d)
    (g : Fin r → SchwartzMap (RealCoord d) ℂ) (A B : ℝ) :
    HasFrameBounds (P.rawFamilySchwartz g) A B ↔
      HasFrameBounds (P.standardFamilySchwartzImage g) A B := by
  let U := MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv P.A
  let e := P.rawFullIndexEquiv (r := r)
  have htransport :
      HasFrameBounds (fun i => U (P.rawFamilySchwartz g i)) A B ↔
        HasFrameBounds (P.rawFamilySchwartz g) A B :=
    HasFrameBounds.unitary_iff U
  have hreindex :
      HasFrameBounds ((P.standardFamilySchwartzImage g) ∘ e.symm) A B ↔
        HasFrameBounds (P.standardFamilySchwartzImage g) A B :=
    HasFrameBounds.reindex e
  have hfamily :
      (fun i => U (P.rawFamilySchwartz g i)) =
        (P.standardFamilySchwartzImage g) ∘ e.symm := by
    simpa [U, e] using
      P.determinantNormalizedCompL2_rawFamilySchwartz_eq_reindexed_standardFamilySchwartzImage g
  rw [← htransport, hfamily]
  exact hreindex

/-- M2c raw Schwartz Parseval theorem for canonical raw Schwartz lattice data, with no global
`C_Z` dilation equivalence as an input. -/
theorem exists_schwartz_parseval_frame_of_rational_index_gt
    {d r : ℕ} (P : CanonicalSchwartzRawLatticeProblem d) (hd : 1 < d)
    (hgt : d < r * P.matrixIndex) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame (P.rawFamilySchwartz g) := by
  obtain ⟨h, hparseval⟩ :=
    exists_standard_schwartz_parseval_frame_of_rank_index_gt hd hgt
      P.standardConstructionData
  let DSchwartz :=
    MatrixBackedRationalDilation.schwartzScalePrecompEquiv P.A
      (MatrixBackedRationalDilation.schwartzDilationScaleUnit P.A)
  let g : Fin r → SchwartzMap (RealCoord d) ℂ := fun l => DSchwartz.symm (h l)
  refine ⟨g, ?_⟩
  have hstandardImage : IsParsevalFrame (P.standardFamilySchwartzImage g) := by
    simpa [standardFamilySchwartzImage, DSchwartz, g] using hparseval
  exact (P.rawFamilySchwartz_hasFrameBounds_iff_standardFamilySchwartzImage g 1 1).mpr
    hstandardImage

/-- M2c raw Schwartz Parseval theorem directly from explicit canonical phase-map raw data. -/
theorem exists_schwartz_parseval_frame_of_canonical_phase_map_data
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
        ((ofCanonicalPhaseMap A dualTranspose hpairing sourceLattice index finiteIndex
          imageLattice_eq rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint).rawFamilySchwartz
            g) := by
  let P :=
    ofCanonicalPhaseMap A dualTranspose hpairing sourceLattice index finiteIndex
      imageLattice_eq rawPhaseIndexEquiv rawPhaseIndexEquiv_phasePoint
  change ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
    IsParsevalFrame (P.rawFamilySchwartz g)
  have hgtP : d < r * P.matrixIndex := by
    change d < r * index
    exact hgt
  exact P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgtP

/-- M2c raw Schwartz Parseval theorem directly from canonical image-lattice data. -/
theorem exists_schwartz_parseval_frame_of_canonical_image_lattice_data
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
        ((ofCanonicalImageLattice A dualTranspose hpairing index finiteIndex rawPhaseIndexEquiv
          rawPhaseIndexEquiv_phasePoint).rawFamilySchwartz g) := by
  let P :=
    ofCanonicalImageLattice A dualTranspose hpairing index finiteIndex rawPhaseIndexEquiv
      rawPhaseIndexEquiv_phasePoint
  change ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
    IsParsevalFrame (P.rawFamilySchwartz g)
  have hgtP : d < r * P.matrixIndex := by
    change d < r * index
    exact hgt
  exact P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgtP

/-- M2c raw Schwartz Parseval theorem directly from canonical image-lattice data and its
canonical finite-index source enumeration. -/
theorem exists_schwartz_parseval_frame_of_canonical_image_lattice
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
        ((ofCanonicalImageLatticeCanonicalIndex A dualTranspose hpairing index
          finiteIndex).rawFamilySchwartz g) := by
  let P := ofCanonicalImageLatticeCanonicalIndex A dualTranspose hpairing index finiteIndex
  change ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
    IsParsevalFrame (P.rawFamilySchwartz g)
  have hgtP : d < r * P.matrixIndex := by
    change d < r * index
    exact hgt
  exact P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgtP

/-- M2c raw Schwartz Parseval theorem directly from canonical image-lattice data, using the
standard-coordinate transpose of `A` as the contragredient frequency map. -/
theorem exists_schwartz_parseval_frame_of_canonical_image_lattice_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (index : ℕ)
    (finiteIndex : FiniteIndexOverStandard d index)
    (hd : 1 < d) (hgt : d < r * index) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalImageLatticeStandardTranspose A index finiteIndex).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_image_lattice
    A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) index finiteIndex hd hgt

/-- M2c raw Schwartz Parseval theorem directly from a full discrete canonical image lattice. -/
theorem exists_schwartz_parseval_frame_of_canonical_zlattice_image
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice)
    (hd : 1 < d)
    (hgt : d < r * Nat.card (StandardQuotientImage imageLattice)) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalZLatticeImage
          A dualTranspose hpairing imageLattice standard_le).rawFamilySchwartz g) := by
  let finiteIndex := finiteIndexOverStandardOfZLattice imageLattice standard_le
  exact exists_schwartz_parseval_frame_of_canonical_image_lattice
    A dualTranspose hpairing (Nat.card (StandardQuotientImage imageLattice)) finiteIndex
    hd hgt

/-- M2c raw Schwartz Parseval theorem directly from a full discrete canonical image lattice,
using the standard-coordinate transpose of `A` as the contragredient frequency map. -/
theorem exists_schwartz_parseval_frame_of_canonical_zlattice_image_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice)
    (hd : 1 < d)
    (hgt : d < r * Nat.card (StandardQuotientImage imageLattice)) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalZLatticeImageStandardTranspose
          A imageLattice standard_le).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_zlattice_image
    A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) imageLattice standard_le hd hgt

/-- M2c raw Schwartz Parseval theorem from mapped source/image lattice data. -/
theorem exists_schwartz_parseval_frame_of_canonical_zlattice_map
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    (imageLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology imageLattice] [IsZLattice ℝ imageLattice]
    (imageLattice_eq :
      imageLattice =
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice)
    (standard_le : standardPhaseLattice (d := d) ≤ imageLattice)
    (hd : 1 < d)
    (hgt : d < r * Nat.card (StandardQuotientImage imageLattice)) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalZLatticeMap A dualTranspose hpairing sourceLattice imageLattice
          imageLattice_eq standard_le).rawFamilySchwartz g) := by
  let P :=
    ofCanonicalZLatticeMap A dualTranspose hpairing sourceLattice imageLattice
      imageLattice_eq standard_le
  change ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
    IsParsevalFrame (P.rawFamilySchwartz g)
  have hgtP : d < r * P.matrixIndex := by
    change d < r * Nat.card (StandardQuotientImage imageLattice)
    exact hgt
  exact P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgtP

/-- M2c raw Schwartz Parseval theorem from mapped source/image lattice data, using the
standard-coordinate transpose of `A` as the contragredient frequency map. -/
theorem exists_schwartz_parseval_frame_of_canonical_zlattice_map_standard_transpose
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
        ((ofCanonicalZLatticeMapStandardTranspose A sourceLattice imageLattice
          imageLattice_eq standard_le).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_zlattice_map
    A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice imageLattice
    imageLattice_eq standard_le hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice whose canonical image contains
the standard phase lattice. -/
theorem exists_schwartz_parseval_frame_of_canonical_source_zlattice_map
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (standard_le :
      standardPhaseLattice (d := d) ≤
        Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalSourceZLatticeMap
          A dualTranspose hpairing sourceLattice standard_le).rawFamilySchwartz g) := by
  let P := ofCanonicalSourceZLatticeMap A dualTranspose hpairing sourceLattice standard_le
  change ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
    IsParsevalFrame (P.rawFamilySchwartz g)
  have hgtP : d < r * P.matrixIndex := by
    change d < r *
      Nat.card (StandardQuotientImage
        (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice))
    exact hgt
  exact P.exists_schwartz_parseval_frame_of_rational_index_gt hd hgtP

/-- M2c raw Schwartz Parseval theorem from a full source lattice, using the standard-coordinate
transpose of `A` as the contragredient frequency map. -/
theorem exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_standard_transpose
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
        ((ofCanonicalSourceZLatticeMapStandardTranspose
          A sourceLattice standard_le).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_source_zlattice_map
    A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice standard_le hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice containing the canonical
source-side copy of the standard phase lattice. -/
theorem exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_of_base_le
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalSourceStandardLattice A dualTranspose ≤ sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalSourceZLatticeMapOfBaseLe
          A dualTranspose hpairing sourceLattice base_le).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_source_zlattice_map
    A dualTranspose hpairing sourceLattice
    (standardPhaseLattice_le_canonical_image_of_sourceStandard_le A dualTranspose
      sourceLattice base_le)
    hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice containing the canonical
source standard lattice, using the standard-coordinate transpose of `A`. -/
theorem
    exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_standard_transpose_of_base_le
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
        ((ofCanonicalSourceZLatticeMapStandardTransposeOfBaseLe
          A sourceLattice base_le).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_of_base_le
    A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice base_le hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice containing the explicit canonical
product lattice `Aℤ^d × (Aᵀ)⁻¹ℤ^d`. -/
theorem exists_schwartz_parseval_frame_of_canonical_phase_product_zlattice_map
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (hpairing : ∀ (ω t : RealCoord d), Common.dotProduct (dualTranspose ω) t =
      Common.dotProduct ω (A t))
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalPhaseProductLattice A dualTranspose ≤ sourceLattice)
    (hd : 1 < d)
    (hgt :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map (canonicalMatrixPhaseMapLinear A dualTranspose) sourceLattice))) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalPhaseProductZLatticeMap
          A dualTranspose hpairing sourceLattice base_le).rawFamilySchwartz g) := by
  have hsource : canonicalSourceStandardLattice A dualTranspose ≤ sourceLattice := by
    rwa [canonicalSourceStandardLattice_eq_canonicalPhaseProduct A dualTranspose]
  exact exists_schwartz_parseval_frame_of_canonical_source_zlattice_map_of_base_le
    A dualTranspose hpairing sourceLattice hsource hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice containing the explicit canonical
product lattice, using the standard-coordinate transpose of `A`. -/
theorem
    exists_schwartz_parseval_frame_of_canonical_phase_product_zlattice_map_standard_transpose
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
        ((ofCanonicalPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) :=
  exists_schwartz_parseval_frame_of_canonical_phase_product_zlattice_map
    A (standardTransposeContinuousLinearEquiv A)
    (standardTransposeContinuousLinearEquiv_pairing A) sourceLattice base_le hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice containing `L × L*`, where
`L = Aℤ^d`. -/
theorem
    exists_schwartz_parseval_frame_of_canonical_dual_phase_product_zlattice_map_standard_transpose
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
        ((ofCanonicalDualPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) := by
  have hphase :
      canonicalPhaseProductLattice A (standardTransposeContinuousLinearEquiv A) ≤
        sourceLattice := by
    rwa [canonicalDualPhaseProductLattice_eq_canonicalPhaseProduct_standardTranspose] at base_le
  exact
    exists_schwartz_parseval_frame_of_canonical_phase_product_zlattice_map_standard_transpose
      A sourceLattice hphase hd hgt

/-- M2c raw Schwartz Parseval theorem from a full source lattice containing `L × L*`, with the
numeric condition stated using the source-side index `[Λ : L × L*]`. -/
theorem
    exists_schwartz_parseval_frame_of_canonical_dual_phase_product_index_standard_transpose
    {d r : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (sourceLattice : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology sourceLattice] [IsZLattice ℝ sourceLattice]
    (base_le : canonicalDualPhaseProductLattice A ≤ sourceLattice)
    (hd : 1 < d)
    (hgt : d < r * canonicalDualPhaseProductIndex A sourceLattice) :
    ∃ g : Fin r → SchwartzMap (RealCoord d) ℂ,
      IsParsevalFrame
        ((ofCanonicalDualPhaseProductZLatticeMapStandardTranspose
          A sourceLattice base_le).rawFamilySchwartz g) := by
  have hgt_image :
      d < r *
        Nat.card (StandardQuotientImage
          (Submodule.map
            (canonicalMatrixPhaseMapLinear A (standardTransposeContinuousLinearEquiv A))
            sourceLattice)) := by
    rwa [standardQuotientImage_map_natCard_eq_canonicalDualPhaseProductIndex
      A sourceLattice base_le]
  exact
    exists_schwartz_parseval_frame_of_canonical_dual_phase_product_zlattice_map_standard_transpose
      A sourceLattice base_le hd hgt_image

end CanonicalSchwartzRawLatticeProblem

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
