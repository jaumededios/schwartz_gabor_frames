/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CZWindows

/-!
# Project/QuasiperiodicCommonZero

Continuous common-zero obstruction for scalar Zak-quasiperiodic functions.

This is the new mathematical core required by the negative direction of
`SchwartzGaborFrames/ProofSketch/FiniteIndexCriterion.tex`: if at most `d` continuous scalar
quasiperiodic functions are given on `ℝ^d × ℝ^d`, then they have a common zero.

The manuscript proves this via the quasiperiodic line bundle and its top Chern class.  Until that
proof is formalized, this file isolates equivalent obstruction statements and proves the reductions
between them without introducing axioms.
-/

namespace SchwartzGaborFrames
namespace Project

open Common
open scoped Real Complex

/-- Explicit theorem data for the continuous common-zero statement in dimension `d`. -/
structure CommonZeroTheorem (d : ℕ) : Prop where
  exists_common_zero :
    ∀ {ι : Type} [Fintype ι],
      Fintype.card ι ≤ d →
      (s : ι → PhaseSpace d → ℂ) →
      (∀ i, Continuous (s i)) →
      (∀ i, IsZakQuasiperiodic (s i)) →
      ∃ p : PhaseSpace d, ∀ i, s i p = 0

/-- Pad a finite scalar family by zeros to a `ComplexCoord d`-valued twisted map.

If the original family has at most `d` members, the first `Fintype.card ι` coordinates record the
family after choosing `Fintype.equivFin ι`; the remaining coordinates are zero. -/
noncomputable def paddedQuasiperiodicVector {d : ℕ} {ι : Type} [Fintype ι]
    (s : ι → PhaseSpace d → ℂ) : PhaseSpace d → ComplexCoord d :=
  fun p j =>
    if h : (j : ℕ) < Fintype.card ι then s ((Fintype.equivFin ι).symm ⟨j, h⟩) p
    else 0

theorem paddedQuasiperiodicVector_continuous {d : ℕ} {ι : Type} [Fintype ι]
    (s : ι → PhaseSpace d → ℂ) (hcont : ∀ i, Continuous (s i)) :
    Continuous (paddedQuasiperiodicVector s) := by
  change Continuous (fun p : PhaseSpace d => fun j : Fin d =>
    if h : (j : ℕ) < Fintype.card ι then s ((Fintype.equivFin ι).symm ⟨j, h⟩) p else 0)
  exact continuous_pi fun j => by
    by_cases hj : (j : ℕ) < Fintype.card ι
    · simpa [hj] using hcont ((Fintype.equivFin ι).symm ⟨j, hj⟩)
    · simpa [hj] using continuous_const

theorem paddedQuasiperiodicVector_twistedPeriodic {d : ℕ} {ι : Type} [Fintype ι]
    (s : ι → PhaseSpace d → ℂ) (hquasi : ∀ i, IsZakQuasiperiodic (s i)) :
    IsTwistedPeriodic (paddedQuasiperiodicVector s) := by
  intro n m p
  funext j
  by_cases hj : (j : ℕ) < Fintype.card ι
  · simpa [paddedQuasiperiodicVector, hj] using
      hquasi ((Fintype.equivFin ι).symm ⟨j, hj⟩) n m p
  · simp [paddedQuasiperiodicVector, hj]

theorem paddedQuasiperiodicVector_coord {d : ℕ} {ι : Type} [Fintype ι]
    (hcard : Fintype.card ι ≤ d) (s : ι → PhaseSpace d → ℂ) (i : ι)
    (p : PhaseSpace d) :
    paddedQuasiperiodicVector s p
        ⟨((Fintype.equivFin ι) i).1, lt_of_lt_of_le ((Fintype.equivFin ι) i).2 hcard⟩ =
      s i p := by
  simp [paddedQuasiperiodicVector]

theorem paddedQuasiperiodicVector_nonzero_of_no_common_zero
    {d : ℕ} {ι : Type} [Fintype ι] (hcard : Fintype.card ι ≤ d)
    (s : ι → PhaseSpace d → ℂ) (hno : ¬ ∃ p, ∀ i, s i p = 0) :
    ∀ p, paddedQuasiperiodicVector s p ≠ 0 := by
  intro p hpzero
  apply hno
  refine ⟨p, ?_⟩
  intro i
  let j : Fin d :=
    ⟨((Fintype.equivFin ι) i).1, lt_of_lt_of_le ((Fintype.equivFin ι) i).2 hcard⟩
  have hcoord : paddedQuasiperiodicVector s p j = s i p :=
    paddedQuasiperiodicVector_coord hcard s i p
  have hzj : paddedQuasiperiodicVector s p j = 0 := by
    rw [hpzero]
    rfl
  exact hcoord ▸ hzj

/-- The norm of a twisted-periodic vector map is unchanged by rewrapping a point to the standard
fundamental representative. This is the basic descent fact needed by any compactness or smoothing
argument for continuous twisted maps. -/
theorem norm_eq_norm_phaseRep_phaseToTorus_of_twistedPeriodic {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSpace d → E} (hF : IsTwistedPeriodic F) (p : PhaseSpace d) :
    ‖F p‖ = ‖F (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
      (phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) p))‖ := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let rep : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  let n : Fin d → ℤ := phaseRepTimeShift hq p
  let m : Fin d → ℤ := phaseRepFreqShift hq p
  have hpShift : p = phaseShift n m rep := by
    have hp := phaseRep_phaseToTorus_eq_add hq p
    simpa [n, m, rep, phaseShift] using hp
  calc
    ‖F p‖ = ‖F (phaseShift n m rep)‖ := by rw [hpShift]
    _ = ‖F rep‖ := hF.norm n m rep

/-- Closed unit cube in the time or frequency coordinates of the standard phase domain. -/
noncomputable def standardClosedCoordCube (d : ℕ) : Set (RealCoord d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1

/-- Closed standard phase cube `[0,1]^d × [0,1]^d`. -/
noncomputable def standardClosedPhaseCube (d : ℕ) : Set (PhaseSpace d) :=
  standardClosedCoordCube d ×ˢ standardClosedCoordCube d

theorem isCompact_standardClosedCoordCube {d : ℕ} :
    IsCompact (standardClosedCoordCube d) := by
  simpa [standardClosedCoordCube] using
    (isCompact_univ_pi fun _ : Fin d => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))

theorem isCompact_standardClosedPhaseCube {d : ℕ} :
    IsCompact (standardClosedPhaseCube d) := by
  exact (isCompact_standardClosedCoordCube (d := d)).prod
    (isCompact_standardClosedCoordCube (d := d))

theorem standardClosedPhaseCube_nonempty {d : ℕ} :
    (standardClosedPhaseCube d).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  constructor <;> intro i _ <;> simp

theorem phaseRep_one_mem_standardClosedPhaseCube {d : ℕ} (z : PhaseTorus d) :
    phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z ∈
      standardClosedPhaseCube d := by
  let hq : 0 < (1 : ℕ) := by norm_num
  rcases phaseRep_mem_fundamentalRectangle hq z with ⟨hx, hω⟩
  constructor
  · intro i _
    have hxi := hx i
    have hIco : (phaseRep hq z).1 i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Q] using hxi
    exact Set.Ico_subset_Icc_self hIco
  · intro i _
    have hωi := hω i
    have hIco : (phaseRep hq z).2 i ∈ Set.Ico (0 : ℝ) 1 := by
      simpa [Qdual] using hωi
    exact Set.Ico_subset_Icc_self hIco

/-- A continuous nonvanishing twisted-periodic map has a global positive lower norm bound.

The proof minimizes the norm on the closed standard fundamental cube and then transfers the bound
to all phase-space points using twisted-periodicity of the norm. -/
theorem exists_pos_le_norm_of_continuous_twisted_nonzero {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSpace d → E} (hcont : Continuous F) (hperiod : IsTwistedPeriodic F)
    (hnonzero : ∀ p, F p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, ε ≤ ‖F p‖ := by
  have hcompact : IsCompact (standardClosedPhaseCube d) :=
    isCompact_standardClosedPhaseCube (d := d)
  have hcontNorm : ContinuousOn (fun p : PhaseSpace d => ‖F p‖)
      (standardClosedPhaseCube d) :=
    hcont.norm.continuousOn
  have hpos : ∀ p ∈ standardClosedPhaseCube d, (0 : ℝ) < ‖F p‖ := by
    intro p _
    exact norm_pos_iff.mpr (hnonzero p)
  obtain ⟨ε, hεpos, hεle⟩ := hcompact.exists_forall_le' hcontNorm hpos
  refine ⟨ε, hεpos, ?_⟩
  intro p
  let hq : 0 < (1 : ℕ) := by norm_num
  have hrepMem :
      phaseRep hq (phaseToTorus hq p) ∈ standardClosedPhaseCube d :=
    phaseRep_one_mem_standardClosedPhaseCube (phaseToTorus hq p)
  have hnorm := norm_eq_norm_phaseRep_phaseToTorus_of_twistedPeriodic hperiod p
  simpa [hnorm] using hεle (phaseRep hq (phaseToTorus hq p)) hrepMem

/-- A map that is uniformly closer to a nonvanishing map than its lower norm bound is nonzero. -/
theorem nonzero_of_dist_lt_lower_norm_bound {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : PhaseSpace d → E} {ε : ℝ}
    (hεle : ∀ p, ε ≤ ‖F p‖) (hclose : ∀ p, dist (G p) (F p) < ε) :
    ∀ p, G p ≠ 0 := by
  intro p hp
  have hdist : dist (G p) (F p) = ‖F p‖ := by
    rw [hp]
    simp [dist_eq_norm, norm_neg]
  linarith [hclose p, hεle p]

/-- A continuous twisted-periodic map is globally bounded, since its norm descends to the compact
standard fundamental cube. -/
theorem exists_norm_le_of_continuous_twisted {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSpace d → E} (hcont : Continuous F) (hperiod : IsTwistedPeriodic F) :
    ∃ C : ℝ, ∀ p, ‖F p‖ ≤ C := by
  have hcompact : IsCompact (standardClosedPhaseCube d) :=
    isCompact_standardClosedPhaseCube (d := d)
  have hcontOn : ContinuousOn F (standardClosedPhaseCube d) := hcont.continuousOn
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (f := F) hcontOn
  refine ⟨C, ?_⟩
  intro p
  let hq : 0 < (1 : ℕ) := by norm_num
  have hrepMem :
      phaseRep hq (phaseToTorus hq p) ∈ standardClosedPhaseCube d :=
    phaseRep_one_mem_standardClosedPhaseCube (phaseToTorus hq p)
  have hnorm := norm_eq_norm_phaseRep_phaseToTorus_of_twistedPeriodic hperiod p
  rw [hnorm]
  exact hC (phaseRep hq (phaseToTorus hq p)) hrepMem

/-- Normalize a nonvanishing twisted-periodic map by its ambient norm. -/
noncomputable def normNormalizedTwistedMap {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : PhaseSpace d → E) : PhaseSpace d → E :=
  fun p => ‖F p‖⁻¹ • F p

theorem normNormalizedTwistedMap_continuous {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSpace d → E} (hcont : Continuous F) (hnonzero : ∀ p, F p ≠ 0) :
    Continuous (normNormalizedTwistedMap F) := by
  unfold normNormalizedTwistedMap
  exact (hcont.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hnonzero p))).smul hcont

theorem norm_normNormalizedTwistedMap {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSpace d → E} (hnonzero : ∀ p, F p ≠ 0) (p : PhaseSpace d) :
    ‖normNormalizedTwistedMap F p‖ = 1 := by
  unfold normNormalizedTwistedMap
  rw [norm_smul]
  have hne : ‖F p‖ ≠ 0 := norm_ne_zero_iff.mpr (hnonzero p)
  simp [hne]

theorem normNormalizedTwistedMap_twistedPeriodic {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSpace d → E} (hperiod : IsTwistedPeriodic F) (hnonzero : ∀ p, F p ≠ 0) :
    IsTwistedPeriodic (normNormalizedTwistedMap F) := by
  exact hperiod.normalize hnonzero

/-- Continuous vector-valued obstruction equivalent to the common-zero theorem after padding. -/
def ContinuousTwistedNonvanishingObstruction (d : ℕ) : Prop :=
  ∀ F : PhaseSpace d → ComplexCoord d,
    Continuous F → IsTwistedPeriodic F → (∀ p, F p ≠ 0) → False

/-- Norm-one version of the continuous twisted-vector obstruction. -/
def ContinuousUnitTwistedObstruction (d : ℕ) : Prop :=
  ∀ F : PhaseSpace d → ComplexCoord d,
    Continuous F → IsTwistedPeriodic F → (∀ p, ‖F p‖ = 1) → False

theorem continuousUnitTwisted_of_continuousTwistedNonvanishing {d : ℕ}
    (hobstruction : ContinuousTwistedNonvanishingObstruction d) :
    ContinuousUnitTwistedObstruction d := by
  intro F hcont hperiod hnorm
  exact hobstruction F hcont hperiod fun p hp => by
    have hnorm0 : ‖F p‖ = 0 := by simp [hp]
    linarith [hnorm p]

theorem continuousTwistedNonvanishing_of_continuousUnitTwisted {d : ℕ}
    (hunit : ContinuousUnitTwistedObstruction d) :
    ContinuousTwistedNonvanishingObstruction d := by
  intro F hcont hperiod hnonzero
  exact hunit (normNormalizedTwistedMap F)
    (normNormalizedTwistedMap_continuous hcont hnonzero)
    (normNormalizedTwistedMap_twistedPeriodic hperiod hnonzero)
    (norm_normNormalizedTwistedMap hnonzero)

theorem continuousTwistedNonvanishing_iff_continuousUnitTwisted {d : ℕ} :
    ContinuousTwistedNonvanishingObstruction d ↔ ContinuousUnitTwistedObstruction d :=
  ⟨continuousUnitTwisted_of_continuousTwistedNonvanishing,
    continuousTwistedNonvanishing_of_continuousUnitTwisted⟩

/-- The scalar common-zero theorem rules out continuous nonvanishing twisted-vector maps by taking
the coordinate scalar family. -/
theorem continuousTwistedNonvanishing_of_commonZeroTheorem {d : ℕ}
    (hzero : CommonZeroTheorem d) : ContinuousTwistedNonvanishingObstruction d := by
  intro F hcont hperiod hnonzero
  have hcard : Fintype.card (Fin d) ≤ d := by simp
  have hcontCoord : ∀ j : Fin d, Continuous (fun p : PhaseSpace d => F p j) := by
    intro j
    exact (continuous_apply j).comp hcont
  have hquasi : ∀ j : Fin d, IsZakQuasiperiodic (fun p : PhaseSpace d => F p j) := by
    intro j n m p
    exact congrFun (hperiod n m p) j
  obtain ⟨p, hp⟩ :=
    hzero.exists_common_zero hcard (fun j p => F p j) hcontCoord hquasi
  exact hnonzero p (funext hp)

/-- A continuous nonvanishing twisted-vector obstruction implies the scalar common-zero theorem.
This is a reduction theorem, not a new final hypothesis. -/
theorem commonZeroTheorem_of_continuousTwistedNonvanishing {d : ℕ}
    (hobstruction : ContinuousTwistedNonvanishingObstruction d) : CommonZeroTheorem d where
  exists_common_zero := by
    intro ι _ hcard s hcont hquasi
    by_contra hno
    exact hobstruction (paddedQuasiperiodicVector s)
      (paddedQuasiperiodicVector_continuous s hcont)
      (paddedQuasiperiodicVector_twistedPeriodic s hquasi)
      (paddedQuasiperiodicVector_nonzero_of_no_common_zero hcard s hno)

theorem commonZeroTheorem_iff_continuousTwistedNonvanishing {d : ℕ} :
    CommonZeroTheorem d ↔ ContinuousTwistedNonvanishingObstruction d :=
  ⟨continuousTwistedNonvanishing_of_commonZeroTheorem,
    commonZeroTheorem_of_continuousTwistedNonvanishing⟩

theorem exists_common_zero_of_zakQuasiperiodic
    {d : ℕ} (hzero : CommonZeroTheorem d) {ι : Type} [Fintype ι]
    (hcard : Fintype.card ι ≤ d)
    (s : ι → PhaseSpace d → ℂ)
    (hcont : ∀ i, Continuous (s i))
    (hquasi : ∀ i, IsZakQuasiperiodic (s i)) :
    ∃ p : PhaseSpace d, ∀ i, s i p = 0 :=
  hzero.exists_common_zero (ι := ι) hcard s hcont hquasi

end Project
end SchwartzGaborFrames
