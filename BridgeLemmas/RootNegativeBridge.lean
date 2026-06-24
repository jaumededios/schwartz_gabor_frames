/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.AtomFrameBridge
import SchwartzGaborFrames.Common.CZWindows
import SchwartzGaborFrames.Common.Frames
import SchwartzGaborFrames.Common.MatrixBackedRationalDilation
import SchwartzGaborFrames.Project.FiniteIndexCriterion.MainTheorem
import SchwartzGaborFrames.Project.FiniteIndexCriterion.SchwartzRationalDilation

/-!
# Cycle-free proof bridge for the root negative theorem

This file proves implementation-side facts against the comparator definitions in
`SchwartzGaborFrames.Comparator`. The root showcase file can import this module and discharge
its theorem by unfolding the copied definitions, without moving those definitions out of the
showcase.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

set_option linter.style.longLine false

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas
namespace RootNegativeBridge

open SchwartzGaborFrames.Comparator

/-! ## Rational coordinate matrices from rational columns -/

private theorem common_standardCoordinateMatrix_apply {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d) (i j : Fin d) :
    SchwartzGaborFrames.Common.MatrixBackedRationalDilation.standardCoordinateMatrix A i j =
      A (Pi.single j (1 : ℝ)) i := by
  simp [SchwartzGaborFrames.Common.MatrixBackedRationalDilation.standardCoordinateMatrix]

private def rationalColumnMatrix {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hcols : ∀ i j : Fin d, ∃ q : ℚ, A (Pi.single j (1 : ℝ)) i = (q : ℝ)) :
    Matrix (Fin d) (Fin d) ℚ :=
  fun i j => Classical.choose (hcols i j)

private theorem rationalColumnMatrix_cast_eq_standardCoordinateMatrix {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hcols : ∀ i j : Fin d, ∃ q : ℚ, A (Pi.single j (1 : ℝ)) i = (q : ℝ)) :
    (rationalColumnMatrix A hcols).map (Rat.castHom ℝ) =
      SchwartzGaborFrames.Common.MatrixBackedRationalDilation.standardCoordinateMatrix A := by
  ext i j
  dsimp [rationalColumnMatrix]
  rw [← Classical.choose_spec (hcols i j)]
  exact (common_standardCoordinateMatrix_apply A i j).symm

theorem hasRationalCoordinateMatrix_of_rational_columns {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (hcols : ∀ i j : Fin d, ∃ q : ℚ, A (Pi.single j (1 : ℝ)) i = (q : ℝ)) :
    SchwartzGaborFrames.Common.MatrixBackedRationalDilation.HasRationalCoordinateMatrix A := by
  classical
  constructor
  · exact hcols
  · let Mq : Matrix (Fin d) (Fin d) ℚ := rationalColumnMatrix A hcols
    let Mr : Matrix (Fin d) (Fin d) ℝ :=
      SchwartzGaborFrames.Common.MatrixBackedRationalDilation.standardCoordinateMatrix A
    let Nr : Matrix (Fin d) (Fin d) ℝ :=
      SchwartzGaborFrames.Common.MatrixBackedRationalDilation.standardCoordinateMatrix A.symm
    have hMq_cast : Mq.map (Rat.castHom ℝ) = Mr := by
      simpa [Mq, Mr] using rationalColumnMatrix_cast_eq_standardCoordinateMatrix A hcols
    have hMrNr : Mr * Nr = 1 := by
      simpa [Mr, Nr] using
        SchwartzGaborFrames.Common.MatrixBackedRationalDilation.standardCoordinateMatrix_mul_symm
          A
    have hdetMr : Mr.det ≠ 0 := by
      intro hdet
      have hdetmul := congrArg Matrix.det hMrNr
      simp [hdet] at hdetmul
    have hdetMq_ne : Mq.det ≠ 0 := by
      intro hdet
      apply hdetMr
      have hmapdet : (Mq.map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) Mq.det := by
        simpa using ((Rat.castHom ℝ).map_det Mq).symm
      rw [hMq_cast] at hmapdet
      simpa [hdet] using hmapdet
    have hdetMq_unit : IsUnit Mq.det := isUnit_iff_ne_zero.mpr hdetMq_ne
    have hMqInvRight :
        (Mq.map (Rat.castHom ℝ)) * ((Mq⁻¹).map (Rat.castHom ℝ)) = 1 := by
      have hq : Mq * Mq⁻¹ = 1 := Matrix.mul_nonsing_inv Mq hdetMq_unit
      calc
        (Mq.map (Rat.castHom ℝ)) * ((Mq⁻¹).map (Rat.castHom ℝ)) =
            (Mq * Mq⁻¹).map (Rat.castHom ℝ) := by
          exact (Matrix.map_mul (L := Mq) (M := Mq⁻¹) (f := Rat.castHom ℝ)).symm
        _ = (1 : Matrix (Fin d) (Fin d) ℚ).map (Rat.castHom ℝ) := by rw [hq]
        _ = 1 := by
          ext i j
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hNr_eq_cast_inv : Nr = (Mq⁻¹).map (Rat.castHom ℝ) := by
      have hright : Mr * ((Mq⁻¹).map (Rat.castHom ℝ)) = 1 := by
        have h := hMqInvRight
        rw [hMq_cast] at h
        exact h
      exact Matrix.right_inv_eq_right_inv hMrNr hright
    intro i j
    refine ⟨Mq⁻¹ i j, ?_⟩
    have hentry : Nr i j = ((Mq⁻¹).map (Rat.castHom ℝ)) i j := by
      exact congrFun (congrFun hNr_eq_cast_inv i) j
    have hNr_entry :
        Nr i j = A.symm (Pi.single j (1 : ℝ)) i := by
      simpa [Nr] using common_standardCoordinateMatrix_apply A.symm i j
    rw [← hNr_entry]
    simpa using hentry

theorem exists_rational_canonical_basis_of_rational_time_lattice {d : ℕ}
    (L : TimeLattice d) [DiscreteTopology L] [IsZLattice ℝ L]
    (hRational : IsRationalTimeLattice L) :
    ∃ A : RealCoord d ≃L[ℝ] RealCoord d,
      SchwartzGaborFrames.Common.MatrixBackedRationalDilation.HasRationalCoordinateMatrix A ∧
        SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice A =
          L.prod (DualLattice L) := by
  let bZ : Module.Basis (Fin d) ℤ L := IsZLattice.basis L
  let b : Module.Basis (Fin d) ℝ (RealCoord d) := bZ.ofZLatticeBasis ℝ L
  let A : RealCoord d ≃L[ℝ] RealCoord d := b.equivFun.symm.toContinuousLinearEquiv
  have hsingle : ∀ i : Fin d,
      A (Pi.single i (1 : ℝ)) = b i := by
    intro i
    change A (Pi.single i (1 : ℝ)) = b i
    simp [A, Module.Basis.equivFun_symm_apply]
  have hb_mem : ∀ i : Fin d, b i ∈ L := by
    intro i
    rw [← bZ.ofZLatticeBasis_span ℝ L]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hcols : ∀ i j : Fin d, ∃ q : ℚ, A (Pi.single j (1 : ℝ)) i = (q : ℝ) := by
    intro i j
    rcases hRational ⟨b j, hb_mem j⟩ with ⟨qv, hqv⟩
    refine ⟨qv i, ?_⟩
    rw [hsingle j]
    exact congrFun hqv i
  have htime : SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalTimeLattice A = L := by
    change Submodule.map (SchwartzGaborFrames.Project.FiniteIndexCriterion.coordinateMapIntLinear A)
      (SchwartzGaborFrames.Common.integerLattice (d := d)) = L
    rw [SchwartzGaborFrames.Common.integerLattice]
    rw [Submodule.map_span]
    have hrange :
        (SchwartzGaborFrames.Project.FiniteIndexCriterion.coordinateMapIntLinear A) ''
            Set.range (fun i : Fin d => Pi.single i (1 : ℝ)) = Set.range b := by
      ext x
      constructor
      · rintro ⟨_y, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hsingle i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Pi.single i (1 : ℝ), ⟨i, rfl⟩, hsingle i⟩
    rw [hrange]
    exact bZ.ofZLatticeBasis_span ℝ L
  refine ⟨A, ?_, ?_⟩
  · exact hasRationalCoordinateMatrix_of_rational_columns A hcols
  · rw [SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice, htime]
    rfl

/-! ## `C_Z` and atom bridges for the comparator definitions -/

private theorem common_phaseShift_eq_comparator_phaseShift {d : ℕ}
    (n m : Fin d → ℤ) (p : PhaseSpace d) :
    SchwartzGaborFrames.Common.phaseShift n m p =
      p + ((fun i => (n i : ℝ)), (fun i => (m i : ℝ))) := by
  ext i <;> simp [SchwartzGaborFrames.Common.phaseShift,
    SchwartzGaborFrames.Common.intVec]

private theorem common_twistPhase_eq_comparator_twistPhase {d : ℕ}
    (n : Fin d → ℤ) (v : RealCoord d) :
    SchwartzGaborFrames.Common.twistPhase n v = phase (fun i => (n i : ℝ)) v := by
  simp [SchwartzGaborFrames.Common.twistPhase, phase,
    SchwartzGaborFrames.Common.dotProduct, SchwartzGaborFrames.Common.intVec,
    _root_.dotProduct]

/-- Comparator Zak quasiperiodicity is the internal scalar law. -/
theorem comparator_isZakQuasiperiodic_iff_common {d : ℕ} (Z : PhaseSpace d → ℂ) :
    IsZakQuasiperiodic Z ↔ SchwartzGaborFrames.Common.IsZakQuasiperiodic Z := by
  constructor
  · intro h n m p
    rw [common_phaseShift_eq_comparator_phaseShift, common_twistPhase_eq_comparator_twistPhase]
    exact h (n, m) p
  · intro h n p
    rcases n with ⟨n, m⟩
    rw [← common_phaseShift_eq_comparator_phaseShift, ← common_twistPhase_eq_comparator_twistPhase]
    exact h n m p

/-- A comparator `CZ` witness can be used as an internal
`SchwartzGaborFrames.Common.CZWindow`. -/
def commonCZWindowOfComparatorMem {d : ℕ} {f : SignalSpace d}
    (hf : f ∈ CZSet d) : SchwartzGaborFrames.Common.CZWindow d :=
  let Z : PhaseSpace d → ℂ := Classical.choose hf
  let hZ := Classical.choose_spec hf
  let ZL2 : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d := Classical.choose hZ.2.2
  let hZL2 := (Classical.choose_spec hZ.2.2).1
  let hZae := (Classical.choose_spec hZ.2.2).2
  { toSignal := by
      simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using f
    Z := Z
    continuous_Z := hZ.1
    quasiperiodic_Z := (comparator_isZakQuasiperiodic_iff_common Z).mp hZ.2.1
    zak_ae_eq := by
      intro hd
      have hpublic := hZae hd
      have hZeq : commonZakL2Public hd f = ZL2 hd f :=
        unitaryZakTransform_apply_eq_of_isUnitary common_zakL2_isUnitaryZakTransform hZL2 hd f
      rw [← hZeq] at hpublic
      rw [phaseRep_one_eq_fundamentalPhaseRep]
      simpa [commonZakL2Public, zakTorusMeasure, SchwartzGaborFrames.Common.phaseTorusMeasure,
        SchwartzGaborFrames.Common.SignalSpace] using hpublic }

/-- The signal stored in the internal `CZWindow` converted from a comparator witness is the
original comparator signal. -/
theorem commonCZWindowOfComparatorMem_toSignal {d : ℕ} {f : SignalSpace d}
    (hf : f ∈ CZSet d) :
    (commonCZWindowOfComparatorMem hf).toSignal = f := by
  simp [commonCZWindowOfComparatorMem, SchwartzGaborFrames.Common.SignalSpace]

/-- An internal `SchwartzGaborFrames.Common.CZWindow` supplies a comparator `CZ` witness. -/
theorem comparatorCZ_of_commonCZWindow {d : ℕ} (g : SchwartzGaborFrames.Common.CZWindow d) :
    (g.toSignal : SignalSpace d) ∈ CZSet d := by
  refine ⟨g.Z, ?_⟩
  constructor
  · exact g.continuous_Z
  constructor
  · exact (comparator_isZakQuasiperiodic_iff_common g.Z).mpr g.quasiperiodic_Z
  · refine ⟨commonZakL2Public, common_zakL2_isUnitaryZakTransform, ?_⟩
    intro hd
    have hcommon := g.zak_ae_eq hd
    rw [phaseRep_one_eq_fundamentalPhaseRep] at hcommon
    simpa [commonZakL2Public, zakTorusMeasure, SchwartzGaborFrames.Common.phaseTorusMeasure,
      SchwartzGaborFrames.Common.SignalSpace] using hcommon

private theorem common_modulationPhase_eq_comparator_modulationPhase {d : ℕ}
    (ω t : RealCoord d) :
    SchwartzGaborFrames.Common.modulationPhase ω t = modulationPhase ω t := by
  unfold SchwartzGaborFrames.Common.modulationPhase
    SchwartzGaborFrames.Comparator.modulationPhase phase
  simp [SchwartzGaborFrames.Common.dotProduct, _root_.dotProduct]
  ring_nf

/-- The comparator frame predicate is the internal generic Hilbert-frame predicate specialized
to `SignalSpace d`. -/
theorem comparator_isFrame_iff_common {ι : Type*} [Countable ι] {d : ℕ}
    (v : ι → SignalSpace d) :
    IsFrame v ↔ SchwartzGaborFrames.Common.IsFrame v := by
  constructor
  · rintro ⟨A, hA, B, _hB, hbounds⟩
    refine ⟨A, max A B, hA, le_max_left A B, ?_⟩
    intro f
    rcases hbounds f with ⟨hlower, hupper⟩
    refine ⟨hlower, ?_⟩
    have hBmax : B ≤ max A B := le_max_right A B
    have hnorm : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
    nlinarith
  · rintro ⟨A, B, hA, hAB, hbounds⟩
    exact ⟨A, hA, B, lt_of_lt_of_le hA hAB, hbounds⟩

/-- The copied representative-level statement that `h = π(x,ω)f` is equal to the internal `L²`
time-frequency-shift operator. -/
theorem eq_timeFreqShiftL2_of_comparator_isTimeFrequencyShiftOf {d : ℕ}
    {x ω : RealCoord d} {f h : SignalSpace d}
    (hshift : IsTimeFrequencyShiftOf x ω f h) :
    h = SchwartzGaborFrames.Common.timeFreqShiftL2 x ω f := by
  rcases hshift with ⟨f₀, hf₀, hh⟩
  apply MeasureTheory.Lp.ext
  have hf₀_translate :
      (fun t : RealCoord d => f₀ (t - x)) =ᵐ[MeasureTheory.volume]
        fun t : RealCoord d => (f : RealCoord d → ℂ) (t - x) :=
    (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume x).quasiMeasurePreserving.ae_eq
      hf₀
  have hfun :
      timeFrequencyShiftFunction x ω f₀ =ᵐ[MeasureTheory.volume]
        SchwartzGaborFrames.Common.timeFreqShiftFun x ω (f : RealCoord d → ℂ) := by
    filter_upwards [hf₀_translate] with t ht
    simp [timeFrequencyShiftFunction, SchwartzGaborFrames.Common.timeFreqShiftFun,
      SchwartzGaborFrames.Common.modulateFun, SchwartzGaborFrames.Common.translateFun,
      common_modulationPhase_eq_comparator_modulationPhase, modulationPhase, ht]
  have hcanon :=
    SchwartzGaborFrames.Common.timeFreqShiftL2_eq_fun x ω
      (by simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using f)
  exact hh.symm.trans (hfun.trans (by
    simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using hcanon.symm))

/-- The internal canonical `L²` time-frequency-shift atom satisfies the comparator
representative predicate. -/
theorem comparator_isTimeFrequencyShiftOf_timeFreqShiftL2 {d : ℕ}
    (x ω : RealCoord d) (f : SignalSpace d) :
    IsTimeFrequencyShiftOf x ω f (SchwartzGaborFrames.Common.timeFreqShiftL2 x ω f) := by
  refine ⟨(f : RealCoord d → ℂ), Filter.EventuallyEq.rfl, ?_⟩
  have hcanon :=
    SchwartzGaborFrames.Common.timeFreqShiftL2_eq_fun x ω
      (by simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using f)
  have hfun :
      timeFrequencyShiftFunction x ω (f : RealCoord d → ℂ) =
        SchwartzGaborFrames.Common.timeFreqShiftFun x ω (f : RealCoord d → ℂ) := by
    funext t
    simp [timeFrequencyShiftFunction, SchwartzGaborFrames.Common.timeFreqShiftFun,
      SchwartzGaborFrames.Common.modulateFun, SchwartzGaborFrames.Common.translateFun,
      common_modulationPhase_eq_comparator_modulationPhase, modulationPhase]
  rw [hfun]
  exact hcanon.symm

/-- Any comparator Gabor atom family is equal to the canonical internal `timeFreqShiftL2`
family. -/
theorem comparator_atoms_eq_timeFreqShiftL2_of_mem_gaborSystem {d r : ℕ}
    {Λ : PhaseSubgroup d} {g : Fin r → SignalSpace d}
    {atoms : GaborIndex r Λ → SignalSpace d}
    (hatoms : atoms ∈ GaborSystem Λ g) :
    atoms =
      fun i : GaborIndex r Λ =>
        SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
          (phasePointOfIndex i).2 (g i.1) := by
  funext i
  exact eq_timeFreqShiftL2_of_comparator_isTimeFrequencyShiftOf (hatoms i)

/-! ## Standard-base obstruction for comparator definitions -/

private def finiteIndexGaborIndexEquiv {d r N : ℕ}
    (Pfi : SchwartzGaborFrames.Common.FiniteIndexOverStandard d N) :
    SchwartzGaborFrames.Project.FiniteIndexCriterion.FiniteIndexFamilyIndex d r N ≃
      Fin r × {p : PhaseSpace d // p ∈ Pfi.lattice} where
  toFun i := (i.1, Pfi.phasePointEquivLattice (i.2.1, i.2.2))
  invFun i :=
    let j := Pfi.phasePointEquivLattice.symm i.2
    (i.1, j.1, j.2)
  left_inv := by
    intro i
    simp [SchwartzGaborFrames.Project.FiniteIndexCriterion.FiniteIndexFamilyIndex]
  right_inv := by
    intro i
    change (i.1, Pfi.phasePointEquivLattice (Pfi.phasePointEquivLattice.symm i.2)) = i
    rw [Equiv.apply_symm_apply]

private theorem standardProblemFamily_eq_reindexed_comparatorCanonical {d r : ℕ}
    {Λ : PhaseSubgroup d} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : SchwartzGaborFrames.Common.standardPhaseLattice (d := d) ≤ Λ)
    (g : Fin r → SignalSpace d) (hg : ∀ j, g j ∈ CZSet d) :
    let Pfi :=
      SchwartzGaborFrames.Common.finiteIndexOverStandardOfZLattice Λ hBase
    SchwartzGaborFrames.Project.FiniteIndexCriterion.standardProblemFamily
        { lattice := Pfi
          windows := fun j => commonCZWindowOfComparatorMem (hg j) } =
      (fun i : GaborIndex r Λ =>
        SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
          (phasePointOfIndex i).2 (g i.1)) ∘
        finiteIndexGaborIndexEquiv (r := r) Pfi := by
  intro Pfi
  funext i
  simp [SchwartzGaborFrames.Project.FiniteIndexCriterion.standardProblemFamily,
    SchwartzGaborFrames.Project.finiteIndexCZMultiGaborFamily,
    finiteIndexGaborIndexEquiv, SchwartzGaborFrames.Common.FiniteIndexOverStandard.phasePoint,
    SchwartzGaborFrames.Common.FiniteIndexOverStandard.phasePointEquivLattice_apply,
    phasePointOfIndex, commonCZWindowOfComparatorMem_toSignal]

/-- Comparator theorem assembled in the standard-base case. -/
theorem comparator_rank_index_gt_of_standard_cz_gabor_frame {d r : ℕ}
    (hd : 1 < d)
    (Λ : PhaseSubgroup d)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : SchwartzGaborFrames.Common.standardPhaseLattice (d := d) ≤ Λ)
    (g : Fin r → SignalSpace d) (hg : ∀ j, g j ∈ CZSet d) :
    (∃ atoms ∈ GaborSystem Λ g, IsFrame atoms) → d < r * LatticeIndex hBase := by
  intro hFrame
  by_contra hnot
  have hcard : r * LatticeIndex hBase ≤ d := by omega
  let Pold := SchwartzGaborFrames.Common.finiteIndexOverStandardOfZLattice Λ hBase
  have hIndex :
      Nat.card (SchwartzGaborFrames.Common.StandardQuotientImage Λ) =
        LatticeIndex hBase := by
    unfold SchwartzGaborFrames.Common.StandardQuotientImage LatticeIndex
    exact SchwartzGaborFrames.Common.quotientImage_natCard_eq_relIndex hBase
  let e :
      Fin (LatticeIndex hBase) ≃
        Fin (Nat.card (SchwartzGaborFrames.Common.StandardQuotientImage Λ)) :=
    (Fin.castOrderIso hIndex.symm).toEquiv
  let Pfi : SchwartzGaborFrames.Common.FiniteIndexOverStandard d (LatticeIndex hBase) :=
    { lattice := Λ
      standard_le := hBase
      reps := fun j => Pold.reps (e j)
      reps_mem := fun j => Pold.reps_mem (e j)
      coset_complete := by
        intro p hp
        rcases Pold.coset_complete p hp with ⟨j, h, hh, hp_eq⟩
        exact ⟨e.symm j, h, hh, by simpa [e] using hp_eq⟩
      coset_unique := by
        intro i j h h' hh hh' heq
        exact e.injective (Pold.coset_unique hh hh' heq) }
  let Pstd : SchwartzGaborFrames.Project.FiniteIndexCriterion.StandardFiniteIndexProblem
      d r (LatticeIndex hBase) :=
    { lattice := Pfi
      windows := fun j => commonCZWindowOfComparatorMem (hg j) }
  obtain ⟨atoms, hatoms, hAtomsFrame⟩ := hFrame
  let canonical : GaborIndex r Λ → SignalSpace d :=
    fun i =>
      SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
        (phasePointOfIndex i).2 (g i.1)
  have hatoms_eq : atoms = canonical :=
    comparator_atoms_eq_timeFreqShiftL2_of_mem_gaborSystem hatoms
  have hCanonicalPublic : IsFrame canonical := by
    simpa [hatoms_eq] using hAtomsFrame
  have hCanonicalCommon : SchwartzGaborFrames.Common.IsFrame canonical :=
    (comparator_isFrame_iff_common canonical).mp hCanonicalPublic
  haveI : Countable (Fin r × {p : PhaseSpace d // p ∈ Pfi.lattice}) := by
    change Countable (Fin r × Λ)
    infer_instance
  have hReindexed :
      SchwartzGaborFrames.Common.IsFrame
        (canonical ∘ finiteIndexGaborIndexEquiv (r := r) Pfi) := by
    exact (SchwartzGaborFrames.Common.IsFrame.reindex
      (finiteIndexGaborIndexEquiv (r := r) Pfi).symm).mpr hCanonicalCommon
  have hStandard :
      SchwartzGaborFrames.Common.IsFrame
        (SchwartzGaborFrames.Project.FiniteIndexCriterion.standardProblemFamily Pstd) := by
    simpa [Pstd, SchwartzGaborFrames.Project.FiniteIndexCriterion.standardProblemFamily,
      SchwartzGaborFrames.Project.finiteIndexCZMultiGaborFamily,
      finiteIndexGaborIndexEquiv, SchwartzGaborFrames.Common.FiniteIndexOverStandard.phasePoint,
      SchwartzGaborFrames.Common.FiniteIndexOverStandard.phasePointEquivLattice_apply,
      phasePointOfIndex, commonCZWindowOfComparatorMem_toSignal] using hReindexed
  exact SchwartzGaborFrames.Project.FiniteIndexCriterion.no_standard_cz_frame_of_rank_index_le
    hd hcard Pstd hStandard

/-- Paper-shaped copied standard-base theorem: existence of `r` `C_Z` frame windows forces
`d < r * [Λ : ℤ^d × ℤ^d]`. -/
theorem comparator_rank_index_gt_of_standard_cz_gabor_frame_exists {d r : ℕ}
    (hd : 1 < d)
    (Λ : PhaseSubgroup d)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : SchwartzGaborFrames.Common.standardPhaseLattice (d := d) ≤ Λ) :
    (∃ g : Fin r → SignalSpace d,
      (∀ j, g j ∈ CZSet d) ∧ ∃ atoms ∈ GaborSystem Λ g, IsFrame atoms) →
      d < r * LatticeIndex hBase := by
  rintro ⟨g, hg, hFrame⟩
  exact comparator_rank_index_gt_of_standard_cz_gabor_frame hd Λ hBase g hg hFrame

/-! ## Arbitrary rational-base obstruction for comparator definitions -/

theorem comparator_latticeIndex_eq_relIndex {d : ℕ}
    {Λ₀ Λ : PhaseSubgroup d} (h : Λ₀ ≤ Λ) :
    LatticeIndex h = Λ₀.toAddSubgroup.relIndex Λ.toAddSubgroup := by
  rfl

private def canonicalPhaseMapImageEquiv {d : ℕ}
    (A dualTranspose : RealCoord d ≃L[ℝ] RealCoord d)
    (Λ : PhaseSubgroup d) :
    Λ ≃
      Submodule.map
        (SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear
          A dualTranspose) Λ where
  toFun p :=
    ⟨SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear
      A dualTranspose p, ⟨p, p.2, rfl⟩⟩
  invFun p :=
    ⟨SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapInvLinear
      A dualTranspose p, by
        rcases p.2 with ⟨q, hq, hqp⟩
        rw [← hqp]
        simpa [SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapInvLinear_linear
          A dualTranspose q] using hq
        ⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapInvLinear_linear
      A dualTranspose p
  right_inv := by
    intro p
    apply Subtype.ext
    exact SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear_invLinear
      A dualTranspose p

private theorem comparator_latticeIndex_phaseMap_image_eq {d : ℕ}
    (A : RealCoord d ≃L[ℝ] RealCoord d)
    (Λ : PhaseSubgroup d)
    (hBase :
      SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice A ≤ Λ)
    (hImageBase :
      SchwartzGaborFrames.Common.standardPhaseLattice (d := d) ≤
        Submodule.map
          (SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear
            A
            (SchwartzGaborFrames.Project.FiniteIndexCriterion.standardTransposeContinuousLinearEquiv A))
          Λ) :
    LatticeIndex hImageBase = LatticeIndex hBase := by
  let dualTranspose :=
    SchwartzGaborFrames.Project.FiniteIndexCriterion.standardTransposeContinuousLinearEquiv A
  let phaseMap :=
    SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear A dualTranspose
  rw [comparator_latticeIndex_eq_relIndex hImageBase, comparator_latticeIndex_eq_relIndex hBase]
  have hrel :=
    AddSubgroup.relIndex_map_map_of_injective
      (f := phaseMap.toAddMonoidHom)
      (SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice A).toAddSubgroup
      Λ.toAddSubgroup
      (SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear_injective
        A dualTranspose)
  change
      ((Submodule.map phaseMap
          (SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice A)
          ).toAddSubgroup).relIndex
        (Submodule.map phaseMap Λ).toAddSubgroup =
      ((SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice A)
        ).toAddSubgroup.relIndex Λ.toAddSubgroup at hrel
  open SchwartzGaborFrames.Project.FiniteIndexCriterion in
  rw [canonicalMatrixPhaseMapLinear_map_dualPhaseProduct_standardTranspose] at hrel
  simpa [dualTranspose, phaseMap] using hrel

theorem comparator_rank_index_gt_of_cz_gabor_frame {d r : ℕ}
    (hd : 1 < d)
    (L : TimeLattice d)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hRational : IsRationalTimeLattice L)
    (Λ : PhaseSubgroup d)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hBase : L.prod (DualLattice L) ≤ Λ) :
    (∃ g : Fin r → SignalSpace d,
      (∀ j, g j ∈ CZSet d) ∧ ∃ atoms ∈ GaborSystem Λ g, IsFrame atoms) →
      d < r * LatticeIndex hBase := by
  rintro ⟨g, hg, hFrame⟩
  obtain ⟨A, hA, hbase_eq⟩ :=
    exists_rational_canonical_basis_of_rational_time_lattice L hRational
  have hBaseCanonical :
      SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalDualPhaseProductLattice A ≤ Λ := by
    simpa [hbase_eq] using hBase
  let dualTranspose :=
    SchwartzGaborFrames.Project.FiniteIndexCriterion.standardTransposeContinuousLinearEquiv A
  let phaseMap :=
    SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear A dualTranspose
  let Λimg : PhaseSubgroup d := Submodule.map phaseMap Λ
  letI : DiscreteTopology Λimg :=
    SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear_map_discreteTopology
      A dualTranspose Λ
  letI : IsZLattice ℝ Λimg :=
    SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear_map_isZLattice
      A dualTranspose Λ
  have hImageBase :
      SchwartzGaborFrames.Common.standardPhaseLattice (d := d) ≤ Λimg := by
    rw [← SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear_map_dualPhaseProduct_standardTranspose A]
    exact Submodule.map_mono hBaseCanonical
  let U :=
    SchwartzGaborFrames.Common.MatrixBackedRationalDilation.determinantNormalizedCompL2LinearIsometryEquiv
      A
  have hcz :
      SchwartzGaborFrames.Common.MatrixBackedRationalDilation.HasDeterminantNormalizedCZRepresentative
        A :=
    SchwartzGaborFrames.Common.MatrixBackedRationalDilation.hasDeterminantNormalizedCZRepresentative_of_rational
      A hA
  let gImage : Fin r → SignalSpace d := fun j => U (g j)
  have hgImage : ∀ j, gImage j ∈ CZSet d := by
    intro j
    let gjc := commonCZWindowOfComparatorMem (hg j)
    let gdil :=
      SchwartzGaborFrames.Common.MatrixBackedRationalDilation.determinantNormalizedCZOfRepresentative
        A hcz gjc
    have hsig : gdil.toSignal = gImage j := by
      simp [gdil, gImage, U, gjc,
        SchwartzGaborFrames.Common.MatrixBackedRationalDilation.determinantNormalizedCZOfRepresentative_toSignal,
        commonCZWindowOfComparatorMem_toSignal]
    simpa [hsig] using comparatorCZ_of_commonCZWindow gdil
  have hImageFrame : ∃ atoms ∈ GaborSystem Λimg gImage, IsFrame atoms := by
    obtain ⟨atoms, hatoms, hAtomsFrame⟩ := hFrame
    let sourceCanonical : GaborIndex r Λ → SignalSpace d :=
      fun i =>
        SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
          (phasePointOfIndex i).2 (g i.1)
    have hatoms_eq : atoms = sourceCanonical :=
      comparator_atoms_eq_timeFreqShiftL2_of_mem_gaborSystem hatoms
    have hSourcePublic : IsFrame sourceCanonical := by
      simpa [hatoms_eq] using hAtomsFrame
    have hSourceCommon : SchwartzGaborFrames.Common.IsFrame sourceCanonical :=
      (comparator_isFrame_iff_common sourceCanonical).mp hSourcePublic
    have hUFrame :
        SchwartzGaborFrames.Common.IsFrame
          (fun i : GaborIndex r Λ => U (sourceCanonical i)) :=
      (SchwartzGaborFrames.Common.IsFrame.unitary_iff U).mpr hSourceCommon
    let eΛ := canonicalPhaseMapImageEquiv A dualTranspose Λ
    let e : GaborIndex r Λ ≃ GaborIndex r Λimg := Equiv.prodCongr (Equiv.refl (Fin r)) eΛ
    haveI : Countable (GaborIndex r Λimg) := by
      change Countable (Fin r × Λimg)
      infer_instance
    have hReindexed :
        SchwartzGaborFrames.Common.IsFrame
          ((fun i : GaborIndex r Λ => U (sourceCanonical i)) ∘ e.symm) :=
      (SchwartzGaborFrames.Common.IsFrame.reindex e).mpr hUFrame
    let imageCanonical : GaborIndex r Λimg → SignalSpace d :=
      fun i =>
        SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
          (phasePointOfIndex i).2 (gImage i.1)
    have hImageEq :
        imageCanonical =
          ((fun i : GaborIndex r Λ => U (sourceCanonical i)) ∘ e.symm) := by
      funext i
      rcases i with ⟨j, p⟩
      change
        SchwartzGaborFrames.Common.timeFreqShiftL2 (p : PhaseSpace d).1
            (p : PhaseSpace d).2 (gImage j) =
          U (SchwartzGaborFrames.Common.timeFreqShiftL2
            (((eΛ.symm p : Λ) : PhaseSpace d).1)
            (((eΛ.symm p : Λ) : PhaseSpace d).2) (g j))
      have hpval : (p : PhaseSpace d) = phaseMap ((eΛ.symm p : Λ) : PhaseSpace d) := by
        have h := congrArg Subtype.val (eΛ.apply_symm_apply p)
        exact h.symm
      rw [hpval]
      have hpairing :
          ∀ (ω t : RealCoord d),
            SchwartzGaborFrames.Common.dotProduct (dualTranspose ω) t =
              SchwartzGaborFrames.Common.dotProduct ω (A t) := by
        intro ω t
        exact SchwartzGaborFrames.Project.FiniteIndexCriterion.standardTransposeContinuousLinearEquiv_pairing
          A ω t
      have hshift :=
        SchwartzGaborFrames.Common.MatrixBackedRationalDilation.determinantNormalizedCompL2_timeFreqShift_of_pairing
          A dualTranspose hpairing ((eΛ.symm p : Λ) : PhaseSpace d).1
          ((eΛ.symm p : Λ) : PhaseSpace d).2 (g j)
      simpa [gImage, U, phaseMap,
        SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMapLinear_apply,
        SchwartzGaborFrames.Project.FiniteIndexCriterion.canonicalMatrixPhaseMap] using hshift.symm
    have hImageCommon : SchwartzGaborFrames.Common.IsFrame imageCanonical := by
      simpa [hImageEq] using hReindexed
    refine ⟨imageCanonical, ?_, ?_⟩
    · intro i
      exact comparator_isTimeFrequencyShiftOf_timeFreqShiftL2
        (phasePointOfIndex i).1 (phasePointOfIndex i).2 (gImage i.1)
    · exact (comparator_isFrame_iff_common imageCanonical).mpr hImageCommon
  have hstd :
      d < r * LatticeIndex hImageBase :=
    comparator_rank_index_gt_of_standard_cz_gabor_frame_exists hd Λimg hImageBase
      ⟨gImage, hgImage, hImageFrame⟩
  have hindexImage : LatticeIndex hImageBase = LatticeIndex hBaseCanonical :=
    comparator_latticeIndex_phaseMap_image_eq A Λ hBaseCanonical hImageBase
  have hindexSource : LatticeIndex hBaseCanonical = LatticeIndex hBase := by
    rw [comparator_latticeIndex_eq_relIndex hBaseCanonical, comparator_latticeIndex_eq_relIndex hBase]
    rw [hbase_eq]
  have hindex : LatticeIndex hImageBase = LatticeIndex hBase := hindexImage.trans hindexSource
  simpa [hindex] using hstd

end RootNegativeBridge
end SchwartzGaborFrames.BridgeLemmas

end
