/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.QuasiperiodicCommonZero
import SchwartzGaborFrames.Project.FiniteIndexCriterion.QuasiperiodizedBumps
import SchwartzGaborFrames.Project.FiniteIndexCriterion.StandardCosetReduction
import SchwartzGaborFrames.Project.FiniteIndexCriterion.StandardFrameEnergy

/-!
# Project/FiniteIndexCriterion/PositiveStandardConstruction

Initial infrastructure for the positive standard finite-index construction.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Construction-oriented strengthening of `FiniteIndexOverStandard`.

The negative direction only needs coset representatives. The positive construction also needs a
compact set that covers phase space modulo the finite-index lattice. -/
structure StandardFiniteIndexConstructionData (d N : ℕ) where
  finiteIndex : FiniteIndexOverStandard d N
  fundamentalSet : Set (PhaseSpace d)
  fundamentalSet_compact : IsCompact fundamentalSet
  fundamentalSet_cover :
    ∀ x : PhaseSpace d, ∃ lam ∈ finiteIndex.lattice, x - lam ∈ fundamentalSet

namespace StandardFiniteIndexConstructionData

/-- Attach a family of windows to construction-oriented standard finite-index data. -/
def toProblem {d r N : ℕ} (S : StandardFiniteIndexConstructionData d N)
    (g : Fin r → CZWindow d) : StandardFiniteIndexProblem d r N where
  lattice := S.finiteIndex
  windows := g

/-- Existing `FiniteIndexOverStandard` data already supplies the compact cover needed by the first
positive-construction layer: use the closed standard phase cube and the containment
`standardPhaseLattice ≤ Λ`. -/
def ofFiniteIndexOverStandard {d N : ℕ} (Λ : FiniteIndexOverStandard d N) :
    StandardFiniteIndexConstructionData d N where
  finiteIndex := Λ
  fundamentalSet := standardClosedPhaseCube d
  fundamentalSet_compact := isCompact_standardClosedPhaseCube (d := d)
  fundamentalSet_cover := by
    intro x
    let hq : 0 < (1 : ℕ) := by norm_num
    obtain ⟨n, m, hx⟩ := exists_phaseRep_phaseToTorus_shifts (d := d) (q := 1) hq x
    let lam : PhaseSpace d := standardPhasePoint ((n, m) : StandardPhaseIndex d)
    refine ⟨lam, ?_, ?_⟩
    · exact Λ.standard_le (Submodule.subset_span ⟨((n, m) : StandardPhaseIndex d), rfl⟩)
    · have hlam :
          lam =
            (lambdaOfInt (d := d) (q := 1) hq n, muOfInt (d := d) (q := 1) hq m) := by
        simp [lam, standardPhasePoint]
      have hx' :
          x =
            phaseRep (d := d) (q := 1) hq (phaseToTorus (d := d) (q := 1) hq x) + lam := by
        refine hx.trans ?_
        rw [hlam]
        rfl
      have hrep :
          phaseRep (d := d) (q := 1) hq (phaseToTorus (d := d) (q := 1) hq x) ∈
            standardClosedPhaseCube d :=
        phaseRep_one_mem_standardClosedPhaseCube (phaseToTorus (d := d) (q := 1) hq x)
      rw [hx']
      simpa using hrep

end StandardFiniteIndexConstructionData

/-! ### Finite-index coset reindexing -/

/-- The representative index obtained by adding two finite-index representatives and reducing
modulo the standard sublattice. -/
def finiteIndexCosetAddIndex {d N : ℕ} (Λ : FiniteIndexOverStandard d N)
    (i j : Fin N) : Fin N :=
  Classical.choose (Λ.coset_complete (Λ.reps i + Λ.reps j)
    (Λ.lattice.add_mem (Λ.reps_mem i) (Λ.reps_mem j)))

/-- The standard-lattice correction obtained when adding two finite-index representatives. -/
def finiteIndexCosetAddStandardShift {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (i j : Fin N) : PhaseSpace d :=
  Classical.choose (Classical.choose_spec (Λ.coset_complete (Λ.reps i + Λ.reps j)
    (Λ.lattice.add_mem (Λ.reps_mem i) (Λ.reps_mem j))))

theorem finiteIndexCosetAddStandardShift_mem {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (i j : Fin N) :
    finiteIndexCosetAddStandardShift Λ i j ∈ standardPhaseLattice (d := d) := by
  exact (Classical.choose_spec (Classical.choose_spec (Λ.coset_complete (Λ.reps i + Λ.reps j)
    (Λ.lattice.add_mem (Λ.reps_mem i) (Λ.reps_mem j))))).1

theorem finiteIndexCosetAdd_eq {d N : ℕ} (Λ : FiniteIndexOverStandard d N)
    (i j : Fin N) :
    Λ.reps i + Λ.reps j =
      Λ.reps (finiteIndexCosetAddIndex Λ i j) + finiteIndexCosetAddStandardShift Λ i j := by
  exact (Classical.choose_spec (Classical.choose_spec (Λ.coset_complete (Λ.reps i + Λ.reps j)
    (Λ.lattice.add_mem (Λ.reps_mem i) (Λ.reps_mem j))))).2

/-- For a fixed representative, coset addition permutes the finite representative set. -/
theorem finiteIndexCosetAddIndex_injective {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (i : Fin N) :
    Function.Injective (fun j : Fin N => finiteIndexCosetAddIndex Λ i j) := by
  intro j₁ j₂ hidx
  have hidx' : finiteIndexCosetAddIndex Λ i j₁ = finiteIndexCosetAddIndex Λ i j₂ := by
    simpa using hidx
  let s₁ : PhaseSpace d := finiteIndexCosetAddStandardShift Λ i j₁
  let s₂ : PhaseSpace d := finiteIndexCosetAddStandardShift Λ i j₂
  have hs₁ : s₁ ∈ standardPhaseLattice (d := d) :=
    finiteIndexCosetAddStandardShift_mem Λ i j₁
  have hs₂ : s₂ ∈ standardPhaseLattice (d := d) :=
    finiteIndexCosetAddStandardShift_mem Λ i j₂
  have h₁ := finiteIndexCosetAdd_eq Λ i j₁
  have h₂ := finiteIndexCosetAdd_eq Λ i j₂
  have heq : Λ.reps j₁ - s₁ = Λ.reps j₂ - s₂ := by
    calc
      Λ.reps j₁ - s₁ = (Λ.reps i + Λ.reps j₁) - Λ.reps i - s₁ := by
        abel
      _ = (Λ.reps (finiteIndexCosetAddIndex Λ i j₁) + s₁) - Λ.reps i - s₁ := by
        rw [h₁]
      _ = Λ.reps (finiteIndexCosetAddIndex Λ i j₁) - Λ.reps i := by
        abel
      _ = Λ.reps (finiteIndexCosetAddIndex Λ i j₂) - Λ.reps i := by
        rw [hidx']
      _ = (Λ.reps (finiteIndexCosetAddIndex Λ i j₂) + s₂) - Λ.reps i - s₂ := by
        abel
      _ = (Λ.reps i + Λ.reps j₂) - Λ.reps i - s₂ := by
        rw [← h₂]
      _ = Λ.reps j₂ - s₂ := by
        abel
  exact Λ.coset_unique (Submodule.neg_mem _ hs₁) (Submodule.neg_mem _ hs₂)
    (by simpa [sub_eq_add_neg, s₁, s₂] using heq)

/-- Coset addition by a fixed representative as a permutation of the representative index set. -/
def finiteIndexCosetAddEquiv {d N : ℕ} (Λ : FiniteIndexOverStandard d N)
    (i : Fin N) : Fin N ≃ Fin N :=
  Equiv.ofBijective (fun j : Fin N => finiteIndexCosetAddIndex Λ i j)
    ⟨finiteIndexCosetAddIndex_injective Λ i,
      (Finite.injective_iff_surjective.mp (finiteIndexCosetAddIndex_injective Λ i))⟩

/-- The representative index obtained by translating a finite-index representative by an
arbitrary lattice point and reducing modulo the standard sublattice. -/
def finiteIndexCosetTranslateIndex {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (lam : PhaseSpace d) (hlam : lam ∈ Λ.lattice)
    (j : Fin N) : Fin N :=
  Classical.choose (Λ.coset_complete (lam + Λ.reps j)
    (Λ.lattice.add_mem hlam (Λ.reps_mem j)))

/-- The standard-lattice correction obtained when translating a representative by an arbitrary
finite-index lattice point. -/
def finiteIndexCosetTranslateStandardShift {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (lam : PhaseSpace d) (hlam : lam ∈ Λ.lattice)
    (j : Fin N) : PhaseSpace d :=
  Classical.choose (Classical.choose_spec (Λ.coset_complete (lam + Λ.reps j)
    (Λ.lattice.add_mem hlam (Λ.reps_mem j))))

theorem finiteIndexCosetTranslateStandardShift_mem {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (lam : PhaseSpace d) (hlam : lam ∈ Λ.lattice)
    (j : Fin N) :
    finiteIndexCosetTranslateStandardShift Λ lam hlam j ∈ standardPhaseLattice (d := d) := by
  exact (Classical.choose_spec (Classical.choose_spec (Λ.coset_complete (lam + Λ.reps j)
    (Λ.lattice.add_mem hlam (Λ.reps_mem j))))).1

theorem finiteIndexCosetTranslate_eq {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (lam : PhaseSpace d) (hlam : lam ∈ Λ.lattice)
    (j : Fin N) :
    lam + Λ.reps j =
      Λ.reps (finiteIndexCosetTranslateIndex Λ lam hlam j) +
        finiteIndexCosetTranslateStandardShift Λ lam hlam j := by
  exact (Classical.choose_spec (Classical.choose_spec (Λ.coset_complete (lam + Λ.reps j)
    (Λ.lattice.add_mem hlam (Λ.reps_mem j))))).2

/-- Translating representatives by a fixed finite-index lattice point permutes the finite
representative labels. -/
theorem finiteIndexCosetTranslateIndex_injective {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (lam : PhaseSpace d) (hlam : lam ∈ Λ.lattice) :
    Function.Injective (fun j : Fin N => finiteIndexCosetTranslateIndex Λ lam hlam j) := by
  intro j₁ j₂ hidx
  have hidx' :
      finiteIndexCosetTranslateIndex Λ lam hlam j₁ =
        finiteIndexCosetTranslateIndex Λ lam hlam j₂ := by
    simpa using hidx
  let s₁ : PhaseSpace d := finiteIndexCosetTranslateStandardShift Λ lam hlam j₁
  let s₂ : PhaseSpace d := finiteIndexCosetTranslateStandardShift Λ lam hlam j₂
  have hs₁ : s₁ ∈ standardPhaseLattice (d := d) :=
    finiteIndexCosetTranslateStandardShift_mem Λ lam hlam j₁
  have hs₂ : s₂ ∈ standardPhaseLattice (d := d) :=
    finiteIndexCosetTranslateStandardShift_mem Λ lam hlam j₂
  have h₁ := finiteIndexCosetTranslate_eq Λ lam hlam j₁
  have h₂ := finiteIndexCosetTranslate_eq Λ lam hlam j₂
  have heq : Λ.reps j₁ - s₁ = Λ.reps j₂ - s₂ := by
    calc
      Λ.reps j₁ - s₁ = (lam + Λ.reps j₁) - lam - s₁ := by
        abel
      _ =
          (Λ.reps (finiteIndexCosetTranslateIndex Λ lam hlam j₁) + s₁) - lam - s₁ := by
        rw [h₁]
      _ = Λ.reps (finiteIndexCosetTranslateIndex Λ lam hlam j₁) - lam := by
        abel
      _ = Λ.reps (finiteIndexCosetTranslateIndex Λ lam hlam j₂) - lam := by
        rw [hidx']
      _ =
          (Λ.reps (finiteIndexCosetTranslateIndex Λ lam hlam j₂) + s₂) - lam - s₂ := by
        abel
      _ = (lam + Λ.reps j₂) - lam - s₂ := by
        rw [← h₂]
      _ = Λ.reps j₂ - s₂ := by
        abel
  exact Λ.coset_unique (Submodule.neg_mem _ hs₁) (Submodule.neg_mem _ hs₂)
    (by simpa [sub_eq_add_neg, s₁, s₂] using heq)

/-- Lattice translation by a fixed finite-index point as a permutation of representative labels. -/
def finiteIndexCosetTranslateEquiv {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (lam : PhaseSpace d) (hlam : lam ∈ Λ.lattice) :
    Fin N ≃ Fin N :=
  Equiv.ofBijective (fun j : Fin N => finiteIndexCosetTranslateIndex Λ lam hlam j)
    ⟨finiteIndexCosetTranslateIndex_injective Λ lam hlam,
      (Finite.injective_iff_surjective.mp
        (finiteIndexCosetTranslateIndex_injective Λ lam hlam))⟩

/-- Distinct finite-index representatives remain distinct modulo every standard phase shift. -/
theorem finiteIndex_reps_sub_add_standardPhasePoint_ne_zero {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) {i j : Fin N} (hij : i ≠ j)
    (a : StandardPhaseIndex d) :
    Λ.reps i - Λ.reps j + standardPhasePoint a ≠ 0 := by
  intro hzero
  have hmem : standardPhasePoint a ∈ standardPhaseLattice (d := d) :=
    Submodule.subset_span ⟨a, rfl⟩
  have hsub : Λ.reps i + standardPhasePoint a - (Λ.reps j + 0) = 0 := by
    calc
      Λ.reps i + standardPhasePoint a - (Λ.reps j + 0) =
          Λ.reps i - Λ.reps j + standardPhasePoint a := by
        abel
      _ = 0 := hzero
  have heq : Λ.reps i + standardPhasePoint a = Λ.reps j + 0 := sub_eq_zero.mp hsub
  exact hij (Λ.coset_unique hmem (Submodule.zero_mem _) heq)

/-- On any fixed finite set of standard shifts, distinct finite-index representatives have a
uniformly positive separation. -/
theorem finiteIndex_reps_sub_add_standardPhasePoint_pos_on_finite {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) (A : Set (StandardPhaseIndex d)) (hA : A.Finite) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (i j : Fin N) (a : StandardPhaseIndex d),
        i ≠ j → a ∈ A → δ ≤ ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ := by
  let T : Set (Fin N × Fin N × StandardPhaseIndex d) :=
    {t | t.1 ≠ t.2.1 ∧ t.2.2 ∈ A}
  have hTfin : T.Finite := by
    have hfinN : (Set.univ : Set (Fin N)).Finite := Set.toFinite _
    exact (hfinN.prod (hfinN.prod hA)).subset fun t ht => ⟨trivial, trivial, ht.2⟩
  by_cases hTempty : T = ∅
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i j a hij ha
    have ht : (i, j, a) ∈ T := ⟨hij, ha⟩
    rw [hTempty] at ht
    exact False.elim ht
  · have hTnonempty : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hTempty
    rcases Set.exists_min_image T
        (fun t : Fin N × Fin N × StandardPhaseIndex d =>
          ‖Λ.reps t.1 - Λ.reps t.2.1 + standardPhasePoint t.2.2‖) hTfin hTnonempty with
      ⟨t0, ht0, hmin⟩
    let δ : ℝ := ‖Λ.reps t0.1 - Λ.reps t0.2.1 + standardPhasePoint t0.2.2‖
    have hδpos : 0 < δ := by
      exact norm_pos_iff.mpr
        (finiteIndex_reps_sub_add_standardPhasePoint_ne_zero Λ ht0.1 t0.2.2)
    refine ⟨δ, hδpos, ?_⟩
    intro i j a hij ha
    exact hmin (i, j, a) ⟨hij, ha⟩

/-- Distinct finite-index representatives have a uniformly positive separation modulo all standard
phase shifts. -/
theorem finiteIndex_reps_sub_add_standardPhasePoint_separated {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (i j : Fin N) (a : StandardPhaseIndex d),
        i ≠ j → δ ≤ ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ := by
  let B : ℝ := ∑ t : Fin N × Fin N, ‖Λ.reps t.1 - Λ.reps t.2‖
  have hBnonneg : 0 ≤ B := by
    exact Finset.sum_nonneg fun t (_ : t ∈ (Finset.univ : Finset (Fin N × Fin N))) =>
      norm_nonneg (Λ.reps t.1 - Λ.reps t.2)
  have hBbound : ∀ i j : Fin N, ‖Λ.reps i - Λ.reps j‖ ≤ B := by
    intro i j
    exact Finset.single_le_sum
      (fun t (_ : t ∈ (Finset.univ : Finset (Fin N × Fin N))) =>
        norm_nonneg (Λ.reps t.1 - Λ.reps t.2))
      (Finset.mem_univ (i, j))
  let A : Set (StandardPhaseIndex d) := {a | ‖standardPhasePoint a‖ ≤ 2 * B + 1}
  have hA : A.Finite := finite_standardPhaseIndex_norm_bounded (d := d) (2 * B + 1)
  rcases finiteIndex_reps_sub_add_standardPhasePoint_pos_on_finite Λ A hA with
    ⟨δ₀, hδ₀pos, hδ₀⟩
  refine ⟨min δ₀ 1, lt_min hδ₀pos zero_lt_one, ?_⟩
  intro i j a hij
  by_cases haA : a ∈ A
  · exact (min_le_left δ₀ 1).trans (hδ₀ i j a hij haA)
  · have hlarge : 2 * B + 1 < ‖standardPhasePoint a‖ := lt_of_not_ge haA
    let v : PhaseSpace d := Λ.reps i - Λ.reps j
    have htri :
        ‖standardPhasePoint a‖ ≤ ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ +
          ‖Λ.reps i - Λ.reps j‖ := by
      calc
        ‖standardPhasePoint a‖ =
            ‖-(Λ.reps i - Λ.reps j) +
              (Λ.reps i - Λ.reps j + standardPhasePoint a)‖ := by
          congr
          abel
        _ ≤ ‖-(Λ.reps i - Λ.reps j)‖ +
            ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ := norm_add_le _ _
        _ = ‖Λ.reps i - Λ.reps j‖ +
            ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ := by
          rw [norm_neg]
        _ = ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ +
            ‖Λ.reps i - Λ.reps j‖ := by
          rw [add_comm]
    have hlt :
        2 * B + 1 < ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ + B := by
      have htriB :
          ‖standardPhasePoint a‖ ≤ ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ + B := by
        nlinarith [htri, hBbound i j]
      exact hlarge.trans_le htriB
    have hone : 1 ≤ ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖ := by
      nlinarith
    exact (min_le_right δ₀ 1).trans hone

theorem quasiperiodizedTranslatedBump_diag_eq_one_of_close {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N)
    {ρ : PhaseSpace d → ℂ} {rin rout : ℝ}
    (hone : ∀ q, q ∈ Metric.closedBall (0 : PhaseSpace d) rin → ρ q = 1)
    (hzero : ∀ q, q ∉ Metric.ball (0 : PhaseSpace d) rout → ρ q = 0)
    (hsum_lt_one : rin + rout < 1)
    {x c : PhaseSpace d} (hx : x ∈ Metric.ball c rin) (j : Fin N) :
    quasiperiodizedTranslatedBump ρ (c - Λ.reps j) (x - Λ.reps j) = 1 := by
  refine quasiperiodizedTranslatedBump_eq_one_of_separated hone hzero ?_ ?_
  · have hxnorm : ‖x - c‖ < rin := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hx
    have harg : (x - Λ.reps j) - (c - Λ.reps j) = x - c := by
      abel
    rw [harg]
    simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_lt hxnorm
  · intro a ha hball
    have hxnorm : ‖x - c‖ < rin := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hx
    have hballnorm : ‖(x - Λ.reps j) - (c - Λ.reps j) - standardPhasePoint a‖ < rout := by
      simpa [Metric.mem_ball, dist_eq_norm] using hball
    have harg :
        (x - Λ.reps j) - (c - Λ.reps j) - standardPhasePoint a =
          x - c - standardPhasePoint a := by
      abel
    rw [harg] at hballnorm
    have htri : ‖standardPhasePoint a‖ ≤ ‖x - c‖ + ‖x - c - standardPhasePoint a‖ := by
      calc
        ‖standardPhasePoint a‖ = ‖(x - c) - (x - c - standardPhasePoint a)‖ := by
          congr
          abel
        _ ≤ ‖x - c‖ + ‖x - c - standardPhasePoint a‖ := norm_sub_le _ _
    have hone_le : 1 ≤ ‖standardPhasePoint a‖ :=
      standardPhasePoint_norm_ge_one_of_ne_zero a ha
    nlinarith

theorem quasiperiodizedTranslatedBump_off_eq_zero_of_close {d N : ℕ}
    (Λ : FiniteIndexOverStandard d N)
    {ρ : PhaseSpace d → ℂ} {δ rin rout : ℝ}
    (hzero : ∀ q, q ∉ Metric.ball (0 : PhaseSpace d) rout → ρ q = 0)
    (hδ : ∀ (i j : Fin N) (a : StandardPhaseIndex d),
      i ≠ j → δ ≤ ‖Λ.reps i - Λ.reps j + standardPhasePoint a‖)
    (hsum_lt_delta : rin + rout < δ)
    {x c : PhaseSpace d} (hx : x ∈ Metric.ball c rin) {j j' : Fin N}
    (hjj' : j' ≠ j) :
    quasiperiodizedTranslatedBump ρ (c - Λ.reps j') (x - Λ.reps j) = 0 := by
  refine quasiperiodizedTranslatedBump_eq_zero_of_separated hzero ?_
  intro a hball
  have hxnorm : ‖x - c‖ < rin := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hballnorm : ‖(x - Λ.reps j) - (c - Λ.reps j') - standardPhasePoint a‖ < rout := by
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  let b : StandardPhaseIndex d := (-a.1, -a.2)
  have hbpoint : standardPhasePoint b = -standardPhasePoint a := by
    ext i <;> simp [b, standardPhasePoint, intVec]
  have hδb : δ ≤ ‖Λ.reps j' - Λ.reps j + standardPhasePoint b‖ := hδ j' j b hjj'
  have hδv : δ ≤ ‖Λ.reps j' - Λ.reps j - standardPhasePoint a‖ := by
    rw [hbpoint] at hδb
    simpa [sub_eq_add_neg] using hδb
  have harg : (x - Λ.reps j) - (c - Λ.reps j') - standardPhasePoint a =
      (x - c) + (Λ.reps j' - Λ.reps j - standardPhasePoint a) := by
    abel
  rw [harg] at hballnorm
  let v : PhaseSpace d := Λ.reps j' - Λ.reps j - standardPhasePoint a
  have htri : ‖v‖ ≤ ‖x - c‖ + ‖(x - c) + v‖ := by
    have heq : ((x - c) + v) - (x - c) = v := by
      abel
    calc
      ‖v‖ = ‖((x - c) + v) - (x - c)‖ := by rw [heq]
      _ ≤ ‖(x - c) + v‖ + ‖x - c‖ := norm_sub_le _ _
      _ = ‖x - c‖ + ‖(x - c) + v‖ := by rw [add_comm]
  nlinarith

/-- Local full-rank quasiperiodic witnesses on the compact fundamental set. -/
theorem exists_standard_surjective_witnesses_on_fundamental {d N : ℕ}
    (S : StandardFiniteIndexConstructionData d N) :
    ∃ K : ℕ, ∃ φ : Fin K → PhaseSpace d → ℂ,
      N ≤ K ∧
        (∀ k, ContDiff ℝ ((⊤ : ℕ∞)) (φ k)) ∧
          (∀ k, IsZakQuasiperiodic (φ k)) ∧
            ∀ x ∈ S.fundamentalSet,
              Function.Surjective (fun c : Fin K → ℂ =>
                fun j : Fin N =>
                  ∑ k : Fin K, c k * φ k (x - S.finiteIndex.reps j)) := by
  classical
  rcases finiteIndex_reps_sub_add_standardPhasePoint_separated S.finiteIndex with
    ⟨δ, hδpos, hδ⟩
  let σ : ℝ := min δ 1
  have hσpos : 0 < σ := lt_min hδpos zero_lt_one
  let rin : ℝ := σ / 8
  let rout : ℝ := σ / 4
  have hrinpos : 0 < rin := by positivity
  have hrin_lt_rout : rin < rout := by
    dsimp [rin, rout]
    nlinarith [hσpos]
  have hsum_lt_delta : rin + rout < δ := by
    have hσ_le_delta : σ ≤ δ := min_le_left δ 1
    dsimp [rin, rout]
    nlinarith [hσpos, hσ_le_delta]
  have hsum_lt_one : rin + rout < 1 := by
    have hσ_le_one : σ ≤ 1 := min_le_right δ 1
    dsimp [rin, rout]
    nlinarith [hσpos, hσ_le_one]
  rcases exists_complex_bump_closed_inner_zero_outer (d := d) hrinpos hrin_lt_rout with
    ⟨ρ, hone, hzero, hρ_support, hρ_smooth⟩
  rcases compact_covered_by_finitely_many_balls S.fundamentalSet S.fundamentalSet_compact
      hrinpos with
    ⟨centers, hcover⟩
  let centers0 : Finset (PhaseSpace d) := insert 0 centers
  have hcover0 :
      ∀ x ∈ S.fundamentalSet, ∃ c ∈ centers0, x ∈ Metric.ball c rin := by
    intro x hx
    have hxcover : x ∈ ⋃ c ∈ centers, Metric.ball c rin := hcover hx
    rcases Set.mem_iUnion.mp hxcover with ⟨c, hcUnion⟩
    rcases Set.mem_iUnion.mp hcUnion with ⟨hc, hxball⟩
    exact ⟨c, Finset.mem_insert_of_mem hc, hxball⟩
  let I : Type := {c : PhaseSpace d // c ∈ centers0} × Fin N
  let K : ℕ := Fintype.card I
  let e : I ≃ Fin K := Fintype.equivFin I
  let ψ : I → PhaseSpace d → ℂ :=
    fun idx => quasiperiodizedTranslatedBump ρ (idx.1.1 - S.finiteIndex.reps idx.2)
  let φ : Fin K → PhaseSpace d → ℂ := fun k => ψ (e.symm k)
  have hNK : N ≤ K := by
    have hcard_pos : 0 < Fintype.card {c : PhaseSpace d // c ∈ centers0} := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 centers⟩
    change N ≤ Fintype.card ({c : PhaseSpace d // c ∈ centers0} × Fin N)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left N hcard_pos
  refine ⟨K, φ, hNK, ?_, ?_, ?_⟩
  · intro k
    dsimp [φ, ψ]
    exact quasiperiodizedTranslatedBump_contDiff _ hρ_support hρ_smooth
  · intro k
    dsimp [φ, ψ]
    exact quasiperiodizedTranslatedBump_quasiperiodic _ _
  · intro x hxF y
    rcases hcover0 x hxF with ⟨c, hc, hxball⟩
    let cidx : {c : PhaseSpace d // c ∈ centers0} := ⟨c, hc⟩
    let coeffI : I → ℂ := fun idx => if idx.1 = cidx then y idx.2 else 0
    let coeff : Fin K → ℂ := fun k => coeffI (e.symm k)
    refine ⟨coeff, ?_⟩
    funext j
    calc
      ∑ k : Fin K, coeff k * φ k (x - S.finiteIndex.reps j)
          =
            ∑ idx : I,
              coeffI idx * ψ idx (x - S.finiteIndex.reps j) := by
            rw [← Equiv.sum_comp e]
            simp [coeff, φ]
      _ = y j := by
            rw [Finset.sum_eq_single (cidx, j)]
            · have hdiag :=
                quasiperiodizedTranslatedBump_diag_eq_one_of_close S.finiteIndex hone hzero
                  hsum_lt_one hxball j
              simp [coeffI, ψ, cidx, hdiag]
            · intro idx _hidx hne
              by_cases hcidx : idx.1 = cidx
              · have hxball_idx : x ∈ Metric.ball idx.1.1 rin := by
                  rwa [show idx.1.1 = c by exact congrArg Subtype.val hcidx]
                have hjne : idx.2 ≠ j := by
                  intro hj
                  exact hne (Prod.ext hcidx hj)
                have hoff :=
                  quasiperiodizedTranslatedBump_off_eq_zero_of_close S.finiteIndex hzero hδ
                    hsum_lt_delta hxball_idx hjne
                simp [coeffI, ψ, hoff]
              · simp [coeffI, hcidx]
            · intro hnot
              exact False.elim (hnot (Finset.mem_univ (cidx, j)))

theorem standard_surjective_witnesses_global_of_fundamental {d N K : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (φ : Fin K → PhaseSpace d → ℂ)
    (hφ_quasi : ∀ k, IsZakQuasiperiodic (φ k))
    (hlocal :
      ∀ x ∈ S.fundamentalSet,
        Function.Surjective (fun c : Fin K → ℂ =>
          fun j : Fin N =>
            ∑ k : Fin K, c k * φ k (x - S.finiteIndex.reps j))) :
    ∀ x : PhaseSpace d,
      Function.Surjective (fun c : Fin K → ℂ =>
        fun j : Fin N =>
          ∑ k : Fin K, c k * φ k (x - S.finiteIndex.reps j)) := by
  classical
  intro x target
  rcases S.fundamentalSet_cover x with ⟨lam, hlam, hxFund⟩
  let y0 : PhaseSpace d := x - lam
  let Λ := S.finiteIndex
  let τ : Fin N ≃ Fin N := finiteIndexCosetTranslateEquiv Λ lam hlam
  let shift : Fin N → PhaseSpace d :=
    fun k => finiteIndexCosetTranslateStandardShift Λ lam hlam k
  have hshift_mem : ∀ k, shift k ∈ standardPhaseLattice (d := d) := by
    intro k
    exact finiteIndexCosetTranslateStandardShift_mem Λ lam hlam k
  let a : Fin N → StandardPhaseIndex d :=
    fun k => Classical.choose ((standardPhaseLattice_mem_iff_exists_standardPhasePoint
      (shift k)).mp (hshift_mem k))
  have ha : ∀ k, standardPhasePoint (a k) = shift k := by
    intro k
    exact Classical.choose_spec ((standardPhaseLattice_mem_iff_exists_standardPhasePoint
      (shift k)).mp (hshift_mem k))
  let phase : Fin N → ℂ := fun k => twistPhase (a k).1 (y0 - Λ.reps k).2
  have hphase_ne : ∀ k, phase k ≠ 0 := by
    intro k
    exact twistPhase_ne_zero (a k).1 (y0 - Λ.reps k).2
  let targetLocal : Fin N → ℂ := fun k => (phase k)⁻¹ * target (τ k)
  rcases hlocal y0 hxFund targetLocal with ⟨coeff, hcoeff⟩
  refine ⟨coeff, ?_⟩
  funext j
  let k : Fin N := τ.symm j
  have htauk : τ k = j := by
    simp [k, τ]
  have hrow :
      ∀ l : Fin K,
        φ l (x - Λ.reps (τ k)) = phase k * φ l (y0 - Λ.reps k) := by
    intro l
    have htrans := finiteIndexCosetTranslate_eq Λ lam hlam k
    have hs_expr : shift k = lam + Λ.reps k - Λ.reps (τ k) := by
      dsimp [shift, τ, finiteIndexCosetTranslateEquiv]
      change finiteIndexCosetTranslateStandardShift Λ lam hlam k =
        lam + Λ.reps k - Λ.reps (finiteIndexCosetTranslateIndex Λ lam hlam k)
      rw [htrans]
      abel
    have hxrow : x - Λ.reps (τ k) = y0 - Λ.reps k + standardPhasePoint (a k) := by
      dsimp [y0]
      rw [ha k, hs_expr]
      abel
    rw [hxrow, ← phaseShift_eq_add_standardPhasePoint (a k).1 (a k).2 (y0 - Λ.reps k)]
    exact hφ_quasi l (a k).1 (a k).2 (y0 - Λ.reps k)
  have hsumrow :
      (∑ l : Fin K, coeff l * φ l (x - Λ.reps (τ k))) =
        phase k * ∑ l : Fin K, coeff l * φ l (y0 - Λ.reps k) := by
    calc
      (∑ l : Fin K, coeff l * φ l (x - Λ.reps (τ k))) =
          ∑ l : Fin K, coeff l * (phase k * φ l (y0 - Λ.reps k)) := by
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [hrow l]
      _ = ∑ l : Fin K, phase k * (coeff l * φ l (y0 - Λ.reps k)) := by
        refine Finset.sum_congr rfl ?_
        intro l _
        ring
      _ = phase k * ∑ l : Fin K, coeff l * φ l (y0 - Λ.reps k) := by
        rw [Finset.mul_sum]
  calc
    (∑ l : Fin K, coeff l * φ l (x - S.finiteIndex.reps j)) =
        ∑ l : Fin K, coeff l * φ l (x - Λ.reps (τ k)) := by
      rw [htauk]
    _ = phase k * ∑ l : Fin K, coeff l * φ l (y0 - Λ.reps k) := hsumrow
    _ = phase k * targetLocal k := by
      have hcoeffk :
          (∑ l : Fin K, coeff l * φ l (y0 - Λ.reps k)) = targetLocal k := by
        simpa [Λ] using congrArg (fun f : Fin N → ℂ => f k) hcoeff
      rw [hcoeffk]
    _ = target j := by
      rw [show targetLocal k = (phase k)⁻¹ * target j by simp [targetLocal, htauk]]
      rw [← mul_assoc, mul_inv_cancel₀ (hphase_ne k), one_mul]

/-- Full-rank smooth quasiperiodic witnesses on all of phase space. -/
theorem exists_standard_surjective_witnesses {d N : ℕ}
    (S : StandardFiniteIndexConstructionData d N) :
    ∃ K : ℕ, ∃ φ : Fin K → PhaseSpace d → ℂ,
      N ≤ K ∧
        (∀ k, ContDiff ℝ ((⊤ : ℕ∞)) (φ k)) ∧
          (∀ k, IsZakQuasiperiodic (φ k)) ∧
            ∀ x : PhaseSpace d,
              Function.Surjective (fun c : Fin K → ℂ =>
                fun j : Fin N =>
                  ∑ k : Fin K, c k * φ k (x - S.finiteIndex.reps j)) := by
  rcases exists_standard_surjective_witnesses_on_fundamental S with
    ⟨K, φ, hNK, hφ_smooth, hφ_quasi, hlocal⟩
  exact ⟨K, φ, hNK, hφ_smooth, hφ_quasi,
    standard_surjective_witnesses_global_of_fundamental S φ hφ_quasi hlocal⟩

/-- A continuous Zak-quasiperiodic representative can be bundled as a `CZWindow` by pulling its
fundamental-domain `L²` class back through the unitary Zak transform. -/
def czWindowOfQuasiperiodic {d : ℕ} (hd : 0 < d)
    (G : PhaseSpace d → ℂ) (hG_cont : Continuous G)
    (hG_quasi : IsZakQuasiperiodic G) : CZWindow d :=
  let hq : 0 < (1 : ℕ) := by norm_num
  let GTorus : PhaseTorus d → ℂ := fun z => G (phaseRep (d := d) (q := 1) hq z)
  let hG_period : IsTwistedPeriodic G := hG_quasi
  let hGTorus_meas : MeasureTheory.AEStronglyMeasurable GTorus (phaseTorusMeasure d) :=
    (hG_cont.measurable.comp (phaseRep_measurable (d := d) (q := 1) hq)).aestronglyMeasurable
  let hGTorus_memLp : MeasureTheory.MemLp GTorus 2 (phaseTorusMeasure d) := by
    obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_twisted hG_cont hG_period
    exact MeasureTheory.MemLp.of_bound hGTorus_meas C
      (Filter.Eventually.of_forall fun z => hC (phaseRep (d := d) (q := 1) hq z))
  let GTorusLp : ZakCodomain d := hGTorus_memLp.toLp GTorus
  { toSignal := (zakL2 (d := d) (q := 1) hq hd).symm GTorusLp
    Z := G
    continuous_Z := hG_cont
    quasiperiodic_Z := hG_quasi
    zak_ae_eq := by
      intro hd'
      have hhd : hd' = hd := Subsingleton.elim hd' hd
      cases hhd
      dsimp only [GTorusLp, GTorus]
      rw [(zakL2 (d := d) (q := 1) hq hd).apply_symm_apply]
      exact MeasureTheory.MemLp.coeFn_toLp hGTorus_memLp }

theorem czWindowOfQuasiperiodic_Z {d : ℕ} (hd : 0 < d)
    (G : PhaseSpace d → ℂ) (hG_cont : Continuous G)
    (hG_quasi : IsZakQuasiperiodic G) :
    (czWindowOfQuasiperiodic hd G hG_cont hG_quasi).Z = G := rfl

/-- Package a finite family of continuous Zak-quasiperiodic representatives as `CZWindow`s. -/
def czWindowsOfQuasiperiodicFamily {d r : ℕ} (hd : 0 < d)
    (G : Fin r → PhaseSpace d → ℂ) (hG_cont : ∀ l, Continuous (G l))
    (hG_quasi : ∀ l, IsZakQuasiperiodic (G l)) : Fin r → CZWindow d :=
  fun l => czWindowOfQuasiperiodic hd (G l) (hG_cont l) (hG_quasi l)

theorem czWindowsOfQuasiperiodicFamily_Z {d r : ℕ} (hd : 0 < d)
    (G : Fin r → PhaseSpace d → ℂ) (hG_cont : ∀ l, Continuous (G l))
    (hG_quasi : ∀ l, IsZakQuasiperiodic (G l)) (l : Fin r) :
    (czWindowsOfQuasiperiodicFamily hd G hG_cont hG_quasi l).Z = G l := rfl

/-- Shifted finite-index Zak energy of a raw scalar multiwindow family. -/
def standardRawEnergy {d r N : ℕ} (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ) : PhaseSpace d → ℝ :=
  fun p => ∑ l : Fin r, ∑ j : Fin N, ‖F l (p - S.finiteIndex.reps j)‖ ^ 2

theorem standardRawEnergy_continuous {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ) (hF_cont : ∀ l, Continuous (F l)) :
    Continuous (standardRawEnergy S F) := by
  unfold standardRawEnergy
  refine continuous_finset_sum _ ?_
  intro l _
  refine continuous_finset_sum _ ?_
  intro j _
  exact ((hF_cont l).comp (continuous_id.sub continuous_const)).norm.pow 2

/-- The shifted finite-index raw energy of a Zak-quasiperiodic family is invariant under standard
phase shifts. -/
theorem standardRawEnergy_phaseShift_of_quasiperiodic {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ) (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (n m : Fin d → ℤ) (p : PhaseSpace d) :
    standardRawEnergy S F (phaseShift n m p) = standardRawEnergy S F p := by
  unfold standardRawEnergy
  refine Finset.sum_congr rfl ?_
  intro l _
  refine Finset.sum_congr rfl ?_
  intro j _
  have harg : phaseShift n m p - S.finiteIndex.reps j =
      phaseShift n m (p - S.finiteIndex.reps j) := by
    rw [phaseShift_eq_add_standardPhasePoint n m p,
      phaseShift_eq_add_standardPhasePoint n m (p - S.finiteIndex.reps j)]
    ext i <;> simp [sub_eq_add_neg, add_assoc, add_comm]
  rw [harg, IsZakQuasiperiodic.norm_phaseShift (hF_quasi l) n m
    (p - S.finiteIndex.reps j)]

/-- The shifted finite-index raw energy of a Zak-quasiperiodic family is invariant under
subtracting any finite-index coset representative. -/
theorem standardRawEnergy_reps_sub_of_quasiperiodic {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ) (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (i : Fin N) (p : PhaseSpace d) :
    standardRawEnergy S F (p - S.finiteIndex.reps i) = standardRawEnergy S F p := by
  let Λ := S.finiteIndex
  unfold standardRawEnergy
  refine Finset.sum_congr rfl ?_
  intro l _
  calc
    ∑ j : Fin N, ‖F l ((p - Λ.reps i) - Λ.reps j)‖ ^ 2 =
        ∑ j : Fin N, ‖F l (p - Λ.reps (finiteIndexCosetAddIndex Λ i j))‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      let s : PhaseSpace d := finiteIndexCosetAddStandardShift Λ i j
      have hs : s ∈ standardPhaseLattice (d := d) :=
        finiteIndexCosetAddStandardShift_mem Λ i j
      rcases (standardPhaseLattice_mem_iff_exists_standardPhasePoint s).mp hs with ⟨a, ha⟩
      have hsum : Λ.reps i + Λ.reps j =
          Λ.reps (finiteIndexCosetAddIndex Λ i j) + standardPhasePoint a := by
        simpa [s, ha] using finiteIndexCosetAdd_eq Λ i j
      have harg : (p - Λ.reps i) - Λ.reps j =
          (p - Λ.reps (finiteIndexCosetAddIndex Λ i j)) - standardPhasePoint a := by
        calc
          (p - Λ.reps i) - Λ.reps j = p - (Λ.reps i + Λ.reps j) := by
            abel
          _ = p - (Λ.reps (finiteIndexCosetAddIndex Λ i j) + standardPhasePoint a) := by
            rw [hsum]
          _ = (p - Λ.reps (finiteIndexCosetAddIndex Λ i j)) - standardPhasePoint a := by
            abel
      rw [harg, IsZakQuasiperiodic.norm_sub_standardPhasePoint (hF_quasi l) a]
    _ = ∑ j : Fin N, ‖F l (p - Λ.reps j)‖ ^ 2 := by
      exact Equiv.sum_comp (finiteIndexCosetAddEquiv Λ i)
        (fun j : Fin N => ‖F l (p - Λ.reps j)‖ ^ 2)

/-! ### Raw families from finite quasiperiodic test functions -/

/-- Build an `r`-window raw Zak family by taking coefficient-weighted finite combinations of a
finite quasiperiodic test family. -/
def coefficientRawZakFamily {d r K : ℕ}
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ) :
    Fin r → PhaseSpace d → ℂ :=
  fun l p => ∑ k : Fin K, c l k * φ k p

theorem coefficientRawZakFamily_continuous {d r K : ℕ}
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ)
    (hφ_cont : ∀ k, Continuous (φ k)) :
    ∀ l, Continuous (coefficientRawZakFamily φ c l) := by
  intro l
  unfold coefficientRawZakFamily
  refine continuous_finset_sum _ ?_
  intro k _
  exact continuous_const.mul (hφ_cont k)

theorem coefficientRawZakFamily_contDiff {d r K : ℕ}
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ)
    (hφ_smooth : ∀ k, ContDiff ℝ ((⊤ : ℕ∞)) (φ k)) :
    ∀ l, ContDiff ℝ ((⊤ : ℕ∞)) (coefficientRawZakFamily φ c l) := by
  intro l
  unfold coefficientRawZakFamily
  refine ContDiff.sum ?_
  intro k _
  exact contDiff_const.mul (hφ_smooth k)

theorem coefficientRawZakFamily_quasiperiodic {d r K : ℕ}
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ)
    (hφ_quasi : ∀ k, IsZakQuasiperiodic (φ k)) :
    ∀ l, IsZakQuasiperiodic (coefficientRawZakFamily φ c l) := by
  intro l n m p
  unfold coefficientRawZakFamily
  calc
    ∑ k : Fin K, c l k * φ k (phaseShift n m p) =
        ∑ k : Fin K, c l k * (twistPhase n p.2 * φ k p) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hφ_quasi k n m p]
    _ = twistPhase n p.2 * ∑ k : Fin K, c l k * φ k p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring

/-- Normalize a raw family by the square root of its shifted finite-index energy. -/
  def standardNormalizedZakFamily {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N) (F : Fin r → PhaseSpace d → ℂ) :
    Fin r → PhaseSpace d → ℂ :=
  fun l p => (((Real.sqrt (standardRawEnergy S F p))⁻¹ : ℝ) : ℂ) • F l p

theorem standardNormalizedZakFamily_continuous {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ) (hF_cont : ∀ l, Continuous (F l))
    (hpos : ∀ p, 0 < standardRawEnergy S F p) :
    ∀ l, Continuous (standardNormalizedZakFamily S F l) := by
  intro l
  unfold standardNormalizedZakFamily
  have henergy : Continuous (standardRawEnergy S F) :=
    standardRawEnergy_continuous S F hF_cont
  have hsqrt : Continuous fun p : PhaseSpace d => Real.sqrt (standardRawEnergy S F p) :=
    Real.continuous_sqrt.comp henergy
  have hinv : Continuous fun p : PhaseSpace d => (Real.sqrt (standardRawEnergy S F p))⁻¹ :=
    hsqrt.inv₀ fun p => Real.sqrt_ne_zero'.mpr (hpos p)
  exact (Complex.continuous_ofReal.comp hinv).smul (hF_cont l)

theorem standardNormalizedZakFamily_quasiperiodic {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ) (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (henergy_phase :
      ∀ (n m : Fin d → ℤ) (p : PhaseSpace d),
        standardRawEnergy S F (phaseShift n m p) = standardRawEnergy S F p) :
    ∀ l, IsZakQuasiperiodic (standardNormalizedZakFamily S F l) := by
  intro l n m p
  unfold standardNormalizedZakFamily
  rw [henergy_phase n m p, hF_quasi l n m p]
  simp [smul_eq_mul]
  ring

theorem standardNormalizedZakFamily_energy_eq_one {d r N : ℕ}
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hpos : ∀ p, 0 < standardRawEnergy S F p)
    (henergy_reps :
      ∀ (j : Fin N) (p : PhaseSpace d),
        standardRawEnergy S F (p - S.finiteIndex.reps j) = standardRawEnergy S F p) :
    ∀ p : PhaseSpace d,
      ∑ l : Fin r, ∑ j : Fin N,
        ‖standardNormalizedZakFamily S F l (p - S.finiteIndex.reps j)‖ ^ 2 = 1 := by
  intro p
  let E : ℝ := standardRawEnergy S F p
  have hEpos : 0 < E := hpos p
  have hsqrt_ne : Real.sqrt E ≠ 0 := Real.sqrt_ne_zero'.mpr hEpos
  have hterm :
      ∀ l : Fin r, ∀ j : Fin N,
        ‖standardNormalizedZakFamily S F l (p - S.finiteIndex.reps j)‖ ^ 2 =
          (Real.sqrt E)⁻¹ ^ 2 * ‖F l (p - S.finiteIndex.reps j)‖ ^ 2 := by
    intro l j
    unfold standardNormalizedZakFamily
    rw [henergy_reps j p]
    simp [E, Complex.norm_real]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    ring_nf
  calc
    ∑ l : Fin r, ∑ j : Fin N,
        ‖standardNormalizedZakFamily S F l (p - S.finiteIndex.reps j)‖ ^ 2
      = ∑ l : Fin r, ∑ j : Fin N,
          (Real.sqrt E)⁻¹ ^ 2 * ‖F l (p - S.finiteIndex.reps j)‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro l _
          refine Finset.sum_congr rfl ?_
          intro j _
          exact hterm l j
    _ = (Real.sqrt E)⁻¹ ^ 2 *
        (∑ l : Fin r, ∑ j : Fin N, ‖F l (p - S.finiteIndex.reps j)‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [Finset.mul_sum]
    _ = (Real.sqrt E)⁻¹ ^ 2 * E := by
          rfl
    _ = 1 := by
          rw [show (Real.sqrt E)⁻¹ ^ 2 * E = E / (Real.sqrt E) ^ 2 by ring]
          rw [Real.sq_sqrt hEpos.le]
          exact div_self (ne_of_gt hEpos)

/-- Shift the `C_Z` windows obtained from a quasiperiodic family by all finite-index coset
representatives. This is the positive-construction analogue of the negative-side shifted target. -/
def shiftedWindowsOfQuasiperiodicFamily {d r N : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N) (G : Fin r → PhaseSpace d → ℂ)
    (hG_cont : ∀ l, Continuous (G l)) (hG_quasi : ∀ l, IsZakQuasiperiodic (G l)) :
    Fin r × Fin N → CZWindow d :=
  fun i =>
    CZWindow.shift (S.finiteIndex.reps i.2).1 (S.finiteIndex.reps i.2).2
      (czWindowsOfQuasiperiodicFamily hd G hG_cont hG_quasi i.1)

theorem shiftedWindowsOfQuasiperiodicFamily_signal_formula {d r N : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N) (G : Fin r → PhaseSpace d → ℂ)
    (hG_cont : ∀ l, Continuous (G l)) (hG_quasi : ∀ l, IsZakQuasiperiodic (G l)) :
    ShiftedCosetSignalFormula (S.toProblem (czWindowsOfQuasiperiodicFamily hd G hG_cont hG_quasi))
      (shiftedWindowsOfQuasiperiodicFamily hd S G hG_cont hG_quasi) := by
  intro i
  rfl

/-- The standard Zak energy of the shifted windows is exactly the shifted finite-index energy of
their unshifted quasiperiodic representatives. -/
theorem standardCZEnergy_shiftedWindowsOfQuasiperiodicFamily {d r N : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N) (G : Fin r → PhaseSpace d → ℂ)
    (hG_cont : ∀ l, Continuous (G l)) (hG_quasi : ∀ l, IsZakQuasiperiodic (G l))
    (p : PhaseSpace d) :
    standardCZEnergy (shiftedWindowsOfQuasiperiodicFamily hd S G hG_cont hG_quasi) p =
      ∑ l : Fin r, ∑ j : Fin N, ‖G l (p - S.finiteIndex.reps j)‖ ^ 2 := by
  classical
  unfold standardCZEnergy shiftedWindowsOfQuasiperiodicFamily
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro l _
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [CZWindow.shift, CZWindow.shiftedZ, czWindowOfQuasiperiodic,
    czWindowsOfQuasiperiodicFamily, norm_modulationPhase]
  rfl

/-- Assembly theorem for M1 after the raw nonvanishing quasiperiodic family has been constructed.

The hard geometric part of M1 is to produce a raw family satisfying these hypotheses. Once such a
family is available, this theorem performs the energy normalization, packages the functions as
`C_Z` windows, proves Parseval bounds on the shifted standard system, and transports those bounds
back to the finite-index standard problem. -/
theorem exists_standard_cz_parseval_frame_of_raw_zak_family {d r N : ℕ} (hd : 0 < d)
    (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hF_cont : ∀ l, Continuous (F l))
    (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (hpos : ∀ p, 0 < standardRawEnergy S F p)
    (henergy_phase :
      ∀ (n m : Fin d → ℤ) (p : PhaseSpace d),
        standardRawEnergy S F (phaseShift n m p) = standardRawEnergy S F p)
    (henergy_reps :
      ∀ (j : Fin N) (p : PhaseSpace d),
        standardRawEnergy S F (p - S.finiteIndex.reps j) = standardRawEnergy S F p) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (standardProblemFamily (S.toProblem g)) := by
  let G : Fin r → PhaseSpace d → ℂ := standardNormalizedZakFamily S F
  have hG_cont : ∀ l, Continuous (G l) :=
    standardNormalizedZakFamily_continuous S F hF_cont hpos
  have hG_quasi : ∀ l, IsZakQuasiperiodic (G l) :=
    standardNormalizedZakFamily_quasiperiodic S F hF_quasi henergy_phase
  let g : Fin r → CZWindow d := czWindowsOfQuasiperiodicFamily hd G hG_cont hG_quasi
  let shifted : Fin r × Fin N → CZWindow d :=
    shiftedWindowsOfQuasiperiodicFamily hd S G hG_cont hG_quasi
  have hsignal : ShiftedCosetSignalFormula (S.toProblem g) shifted := by
    simpa [g, shifted] using
      shiftedWindowsOfQuasiperiodicFamily_signal_formula hd S G hG_cont hG_quasi
  have henergyG :
      ∀ p : PhaseSpace d,
        ∑ l : Fin r, ∑ j : Fin N, ‖G l (p - S.finiteIndex.reps j)‖ ^ 2 = 1 :=
    standardNormalizedZakFamily_energy_eq_one S F hpos henergy_reps
  have henergyShifted : ∀ p : PhaseSpace d, standardCZEnergy shifted p = 1 := by
    intro p
    rw [show standardCZEnergy shifted p =
        standardCZEnergy (shiftedWindowsOfQuasiperiodicFamily hd S G hG_cont hG_quasi) p by
          rfl]
    rw [standardCZEnergy_shiftedWindowsOfQuasiperiodicFamily hd S G hG_cont hG_quasi p]
    exact henergyG p
  have hshiftParseval : IsParsevalFrame (shiftedStandardCZMultiGaborFamily shifted) :=
    standard_shifted_parseval_of_energy_eq_one hd shifted henergyShifted
  have hstandardParseval : IsParsevalFrame (standardProblemFamily (S.toProblem g)) :=
    (standardCosetReduction_parseval_iff (S.toProblem g) shifted hsignal).mp hshiftParseval
  exact ⟨g, hstandardParseval⟩

/-- M1 assembly after constructing a continuous Zak-quasiperiodic raw family with positive shifted
finite-index energy.

The raw energy invariance under standard shifts and finite-index coset representatives follows from
quasiperiodicity and the finite-index representative data, so downstream construction only has to
produce nonvanishing shifted energy. -/
theorem exists_standard_cz_parseval_frame_of_quasiperiodic_raw_zak_family {d r N : ℕ}
    (hd : 0 < d) (S : StandardFiniteIndexConstructionData d N)
    (F : Fin r → PhaseSpace d → ℂ)
    (hF_cont : ∀ l, Continuous (F l))
    (hF_quasi : ∀ l, IsZakQuasiperiodic (F l))
    (hpos : ∀ p, 0 < standardRawEnergy S F p) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (standardProblemFamily (S.toProblem g)) :=
  exists_standard_cz_parseval_frame_of_raw_zak_family hd S F hF_cont hF_quasi hpos
    (standardRawEnergy_phaseShift_of_quasiperiodic S F hF_quasi)
    (standardRawEnergy_reps_sub_of_quasiperiodic S F hF_quasi)

/-- M1 assembly after choosing coefficients for a finite quasiperiodic test family with no common
zero on the finite-index orbit. -/
theorem exists_standard_cz_parseval_frame_of_coefficients_no_common_zero {d r N K : ℕ}
    (hd : 0 < d) (S : StandardFiniteIndexConstructionData d N)
    (φ : Fin K → PhaseSpace d → ℂ) (c : Fin r → Fin K → ℂ)
    (hφ_cont : ∀ k, Continuous (φ k))
    (hφ_quasi : ∀ k, IsZakQuasiperiodic (φ k))
    (hpos : ∀ p : PhaseSpace d,
      0 < ∑ l : Fin r, ∑ j : Fin N,
        ‖∑ k : Fin K, c l k * φ k (p - S.finiteIndex.reps j)‖ ^ 2) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (standardProblemFamily (S.toProblem g)) := by
  let F : Fin r → PhaseSpace d → ℂ := coefficientRawZakFamily φ c
  have hF_cont : ∀ l, Continuous (F l) := coefficientRawZakFamily_continuous φ c hφ_cont
  have hF_quasi : ∀ l, IsZakQuasiperiodic (F l) :=
    coefficientRawZakFamily_quasiperiodic φ c hφ_quasi
  have hF_pos : ∀ p, 0 < standardRawEnergy S F p := by
    intro p
    simpa [F, coefficientRawZakFamily, standardRawEnergy] using hpos p
  exact exists_standard_cz_parseval_frame_of_quasiperiodic_raw_zak_family hd S F hF_cont
    hF_quasi hF_pos

/-- M1 assembly when the generic coefficient step supplies some coefficient choice with no common
zero on the finite-index orbit. -/
theorem exists_standard_cz_parseval_frame_of_exists_coefficients_no_common_zero {d r N K : ℕ}
    (hd : 0 < d) (S : StandardFiniteIndexConstructionData d N)
    (φ : Fin K → PhaseSpace d → ℂ)
    (hφ_cont : ∀ k, Continuous (φ k))
    (hφ_quasi : ∀ k, IsZakQuasiperiodic (φ k))
    (hcoeff :
      ∃ c : Fin r → Fin K → ℂ,
        ∀ p : PhaseSpace d,
          0 < ∑ l : Fin r, ∑ j : Fin N,
            ‖∑ k : Fin K, c l k * φ k (p - S.finiteIndex.reps j)‖ ^ 2) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (standardProblemFamily (S.toProblem g)) := by
  rcases hcoeff with ⟨c, hpos⟩
  exact exists_standard_cz_parseval_frame_of_coefficients_no_common_zero hd S φ c
    hφ_cont hφ_quasi hpos

/-- Final M1 assembly from an external coefficient-selection theorem.

This isolates the only remaining hard input: generic coefficients for a globally surjective smooth
quasiperiodic witness family. -/
theorem exists_standard_cz_parseval_frame_of_rank_index_gt_of_coefficient_selection
    {d r N : ℕ} (hd : 0 < d) (hgt : d < r * N)
    (S : StandardFiniteIndexConstructionData d N)
    (hcoeff_select :
      ∀ {K : ℕ} (_hK : N ≤ K)
        (φ : Fin K → PhaseSpace d → ℂ),
        d < r * N →
        (∀ k, ContDiff ℝ ((⊤ : ℕ∞)) (φ k)) →
        (∀ x : PhaseSpace d,
          Function.Surjective fun a : Fin K → ℂ =>
            fun j : Fin N => ∑ k : Fin K, a k * φ k (x - S.finiteIndex.reps j)) →
        ∃ c : Fin r → Fin K → ℂ,
          ∀ x : PhaseSpace d,
            0 < ∑ l : Fin r, ∑ j : Fin N,
              ‖∑ k : Fin K, c l k * φ k (x - S.finiteIndex.reps j)‖ ^ 2) :
    ∃ g : Fin r → CZWindow d, IsParsevalFrame (standardProblemFamily (S.toProblem g)) := by
  rcases exists_standard_surjective_witnesses S with
    ⟨K, φ, hNK, hφ_smooth, hφ_quasi, hsurj⟩
  have hφ_cont : ∀ k, Continuous (φ k) := fun k => (hφ_smooth k).continuous
  have hcoeff := hcoeff_select hNK φ hgt hφ_smooth hsurj
  exact exists_standard_cz_parseval_frame_of_exists_coefficients_no_common_zero hd S φ
    hφ_cont hφ_quasi hcoeff

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
