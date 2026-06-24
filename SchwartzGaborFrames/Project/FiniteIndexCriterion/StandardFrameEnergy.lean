/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.FiniteIndexCriterion.Targets
import SchwartzGaborFrames.Common.TorusPositivity

/-!
# Project/FiniteIndexCriterion/StandardFrameEnergy

Reusable infrastructure for the standard-lattice Zak-energy target in the finite-index
criterion scaffold.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open Common MeasureTheory
open scoped Real Complex MeasureTheory ENNReal

noncomputable section

/-- Finite Zak energy of a standard-lattice `C_Z` multiwindow family. -/
def standardCZEnergy {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) : PhaseSpace d → ℝ :=
  fun p => ∑ i : Fin r × Fin N, ‖(shifted i).Z p‖ ^ 2

theorem standardCZEnergy_continuous {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) :
    Continuous (standardCZEnergy shifted) := by
  unfold standardCZEnergy
  exact continuous_finset_sum _ fun i _ => ((shifted i).continuous_Z.norm.pow 2)

theorem standardCZEnergy_nonneg {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) (p : PhaseSpace d) :
    0 ≤ standardCZEnergy shifted p := by
  unfold standardCZEnergy
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- L²-level coefficient bridge for the standard lattice `H = ℤ^d × ℤ^d`. -/
theorem inner_zakL2_eq_standard_frame_coefficient {d : ℕ} (hd : 0 < d)
    (f g : SignalSpace d) (a : StandardPhaseIndex d) :
    @inner ℂ _ _ (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f)
        (rectCharacterMulZakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) a
          (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g)) =
      @inner ℂ _ _ f (timeFreqShiftL2 (standardPhasePoint a).1 (standardPhasePoint a).2 g) := by
  simpa [standardPhasePoint] using
    (inner_zakL2_eq_l2_frame_coefficient
      (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f g a.1 a.2)

/-! ### One-window coefficient identity for `C_Z` windows -/

private def unitPhaseCoordBox (d : ℕ) : Set (RealCoord d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1

private theorem unitPhaseCoordBox_isCompact {d : ℕ} :
    IsCompact (unitPhaseCoordBox d) := by
  simpa [unitPhaseCoordBox] using
    (isCompact_univ_pi fun _ : Fin d => isCompact_Icc)

private theorem phaseRep_one_mem_unitPhaseCoordBox {d : ℕ} (z : PhaseTorus d) :
    phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z ∈
      unitPhaseCoordBox d ×ˢ unitPhaseCoordBox d := by
  rcases phaseRep_mem_fundamentalRectangle
    (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z with ⟨hx, hω⟩
  constructor
  · intro i _
    by_cases hi : (i : ℕ) + 1 = d
    · have hi_mem :
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).1 i ∈
            Set.Ico (0 : ℝ) 1 := by
        simpa [Q, hi] using hx i
      exact ⟨hi_mem.1, hi_mem.2.le⟩
    · have hi_mem :
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).1 i ∈
            Set.Ico (0 : ℝ) 1 := by
        simpa [Q, hi] using hx i
      exact ⟨hi_mem.1, hi_mem.2.le⟩
  · intro i _
    by_cases hi : (i : ℕ) + 1 = d
    · have hi_mem :
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).2 i ∈
            Set.Ico (0 : ℝ) 1 := by
        simpa [Qdual, hi] using hω i
      exact ⟨hi_mem.1, hi_mem.2.le⟩
    · have hi_mem :
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).2 i ∈
            Set.Ico (0 : ℝ) 1 := by
        simpa [Qdual, hi] using hω i
      exact ⟨hi_mem.1, hi_mem.2.le⟩

/-- Torus representative of a `C_Z` window in the standard `q = 1` model. -/
def czTorus {d : ℕ} (g : CZWindow d) : PhaseTorus d → ℂ :=
  fun z => g.Z (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z)

private theorem exists_czTorus_bound {d : ℕ} (g : CZWindow d) :
    ∃ C, ∀ z : PhaseTorus d, ‖czTorus g z‖ ≤ C := by
  let S : Set (RealCoord d) := unitPhaseCoordBox d
  have hcompact : IsCompact (S ×ˢ S) :=
    (unitPhaseCoordBox_isCompact (d := d)).prod (unitPhaseCoordBox_isCompact (d := d))
  have hcont : ContinuousOn g.Z (S ×ˢ S) := g.continuous_Z.continuousOn
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (f := g.Z) hcont
  refine ⟨C, fun z => ?_⟩
  simpa [czTorus, S] using hC
    (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z)
    (phaseRep_one_mem_unitPhaseCoordBox z)

private theorem czTorus_conj_memLp_top {d : ℕ} (hd : 0 < d) (g : CZWindow d) :
    MeasureTheory.MemLp (fun z : PhaseTorus d => star (czTorus g z))
      ⊤ (phaseTorusMeasure d) := by
  have hmeas :
      MeasureTheory.AEStronglyMeasurable (czTorus g) (phaseTorusMeasure d) := by
    exact (MeasureTheory.Lp.aestronglyMeasurable
      (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal)).congr
        (g.zak_ae_eq hd)
  obtain ⟨C, hC⟩ := exists_czTorus_bound g
  refine MeasureTheory.memLp_top_of_bound hmeas.star C ?_
  exact Filter.Eventually.of_forall fun z => by
    simpa [norm_star] using hC z

private def czTorusConjTop {d : ℕ} (hd : 0 < d) (g : CZWindow d) :
    MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
  (czTorus_conj_memLp_top hd g).toLp fun z => star (czTorus g z)

private theorem czTorusConjTop_ae_eq {d : ℕ} (hd : 0 < d) (g : CZWindow d) :
    (czTorusConjTop hd g : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d]
      fun z => star (czTorus g z) := by
  exact MeasureTheory.MemLp.coeFn_toLp (czTorus_conj_memLp_top hd g)

private def standardOneWindowKernel {d : ℕ} (hd : 0 < d)
    (g : CZWindow d) (f : SignalSpace d) : ZakCodomain d :=
  czTorusConjTop hd g •
    zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f

private theorem standardOneWindowKernel_ae_eq {d : ℕ} (hd : 0 < d)
    (g : CZWindow d) (f : SignalSpace d) :
    (standardOneWindowKernel hd g f : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d]
      fun z => star (czTorus g z) *
        ((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
          ZakCodomain d) : PhaseTorus d → ℂ) z := by
  have hsmul :
      ((standardOneWindowKernel hd g f : ZakCodomain d) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
        fun z => (czTorusConjTop hd g : PhaseTorus d → ℂ) z *
          ((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z := by
    simpa [standardOneWindowKernel] using
      MeasureTheory.Lp.coeFn_lpSMul (czTorusConjTop hd g)
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f)
  refine hsmul.trans ?_
  filter_upwards [czTorusConjTop_ae_eq hd g] with z hz
  simp [hz]

private theorem standardOneWindow_rectFourierCoeff_eq_conj_inner {d : ℕ}
    (hd : 0 < d) (g : CZWindow d) (f : SignalSpace d) (nm : StandardPhaseIndex d) :
    rectFourierCoeff (standardOneWindowKernel hd g f) nm =
      star (@inner ℂ _ _
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f)
        (rectCharacterMulZakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) nm
          (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal))) := by
  rw [rectFourierCoeff_eq_mFourierCoeff]
  rw [UnitAddTorus.mFourierCoeff, MeasureTheory.L2.inner_def]
  trans ∫ z : PhaseTorus d,
      star
        (inner ℂ
          (((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z)
          (((rectCharacterMulZakL2 (d := d) (q := 1)
            (show 0 < (1 : ℕ) by norm_num) nm
            (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
              hd g.toSignal) : ZakCodomain d) : PhaseTorus d → ℂ) z))
        ∂ phaseTorusMeasure d
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [standardOneWindowKernel_ae_eq hd g f,
      rectCharacterMulZakL2_ae_eq (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) nm
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd g.toSignal),
      g.zak_ae_eq hd] with z hzK hzχ hzG
    simp only [hzK, hzχ, hzG, czTorus, RCLike.inner_apply]
    rw [UnitAddTorus.mFourier_neg, rectCharacter_eq_mFourier]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · exact integral_conj (μ := phaseTorusMeasure d)
      (f := fun z : PhaseTorus d =>
        inner ℂ
          (((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z)
          (((rectCharacterMulZakL2 (d := d) (q := 1)
            (show 0 < (1 : ℕ) by norm_num) nm
            (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
              hd g.toSignal) : ZakCodomain d) : PhaseTorus d → ℂ) z))

private theorem standardOneWindow_coeff_sq_eq_rectFourierCoeff_sq {d : ℕ}
    (hd : 0 < d) (g : CZWindow d) (f : SignalSpace d) (nm : StandardPhaseIndex d) :
    ‖@inner ℂ _ _ f
        (timeFreqShiftL2 (standardPhasePoint nm).1 (standardPhasePoint nm).2 g.toSignal)‖ ^ 2 =
      ‖rectFourierCoeff (standardOneWindowKernel hd g f) nm‖ ^ 2 := by
  rw [← inner_zakL2_eq_standard_frame_coefficient hd f g.toSignal nm,
    standardOneWindow_rectFourierCoeff_eq_conj_inner hd g f nm, norm_star]

private theorem standardOneWindowKernel_norm_sq_ae_eq {d : ℕ}
    (hd : 0 < d) (g : CZWindow d) (f : SignalSpace d) :
    (fun z : PhaseTorus d =>
        ‖((standardOneWindowKernel hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2)
      =ᵐ[phaseTorusMeasure d]
      fun z : PhaseTorus d =>
        ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
          ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 * ‖czTorus g z‖ ^ 2 := by
  filter_upwards [standardOneWindowKernel_ae_eq hd g f] with z hz
  rw [hz, norm_mul]
  rw [norm_star]
  ring

private theorem standardOneWindow_coeff_sq_summable {d : ℕ}
    (hd : 0 < d) (g : CZWindow d) (f : SignalSpace d) :
    Summable fun nm : StandardPhaseIndex d =>
      ‖@inner ℂ _ _ f
        (timeFreqShiftL2 (standardPhasePoint nm).1 (standardPhasePoint nm).2 g.toSignal)‖ ^ 2 := by
  have hparseval := hasSum_sq_rectFourierCoeff (standardOneWindowKernel hd g f)
  exact hparseval.summable.congr fun nm =>
    (standardOneWindow_coeff_sq_eq_rectFourierCoeff_sq hd g f nm).symm

private theorem standardOneWindow_coeff_sq_sum_eq_kernel_integral {d : ℕ}
    (hd : 0 < d) (g : CZWindow d) (f : SignalSpace d) :
    ∑' nm : StandardPhaseIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (standardPhasePoint nm).1 (standardPhasePoint nm).2 g.toSignal)‖ ^ 2
      = ∫ z : PhaseTorus d,
          ‖((standardOneWindowKernel hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
          ∂ phaseTorusMeasure d := by
  have hparseval := hasSum_sq_rectFourierCoeff (standardOneWindowKernel hd g f)
  calc
    ∑' nm : StandardPhaseIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (standardPhasePoint nm).1 (standardPhasePoint nm).2 g.toSignal)‖ ^ 2
      = ∑' nm : StandardPhaseIndex d,
          ‖rectFourierCoeff (standardOneWindowKernel hd g f) nm‖ ^ 2 := by
          refine tsum_congr fun nm => ?_
          exact standardOneWindow_coeff_sq_eq_rectFourierCoeff_sq hd g f nm
    _ = ∫ z : PhaseTorus d,
          ‖((standardOneWindowKernel hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
          ∂ phaseTorusMeasure d := hparseval.tsum_eq

theorem standardOneWindow_coeff_sq_sum_eq_energy_integral {d : ℕ}
    (hd : 0 < d) (g : CZWindow d) (f : SignalSpace d) :
    ∑' nm : StandardPhaseIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (standardPhasePoint nm).1 (standardPhasePoint nm).2 g.toSignal)‖ ^ 2
      = ∫ z : PhaseTorus d,
          ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 * ‖czTorus g z‖ ^ 2
          ∂ phaseTorusMeasure d := by
  calc
    ∑' nm : StandardPhaseIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (standardPhasePoint nm).1 (standardPhasePoint nm).2 g.toSignal)‖ ^ 2
      = ∫ z : PhaseTorus d,
          ‖((standardOneWindowKernel hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
          ∂ phaseTorusMeasure d := standardOneWindow_coeff_sq_sum_eq_kernel_integral hd g f
    _ = ∫ z : PhaseTorus d,
          ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 * ‖czTorus g z‖ ^ 2
          ∂ phaseTorusMeasure d := by
          apply MeasureTheory.integral_congr_ae
          exact standardOneWindowKernel_norm_sq_ae_eq hd g f

/-! ### Multiwindow coefficient identity -/

/-- Torus representative of the finite standard-lattice `C_Z` energy. -/
def standardCZEnergyTorus {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) : PhaseTorus d → ℝ :=
  fun z => ∑ i : Fin r × Fin N, ‖czTorus (shifted i) z‖ ^ 2

theorem standardCZEnergyTorus_comp_phaseToTorus {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) (p : PhaseSpace d) :
    standardCZEnergyTorus shifted
        (phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) p)
      = standardCZEnergy shifted p := by
  classical
  unfold standardCZEnergyTorus standardCZEnergy czTorus
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases exists_phaseRep_phaseToTorus_shifts
    (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) p with ⟨n, m, hp⟩
  let p0 : PhaseSpace d :=
    phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
      (phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) p)
  have hp_shift : phaseShift n m p0 = p := by
    rw [hp]
    simp [p0, phaseShift]
  have hnorm : ‖(shifted i).Z p‖ = ‖(shifted i).Z p0‖ := by
    rw [← hp_shift]
    rw [(shifted i).quasiperiodic_Z n m p0]
    simp [norm_twistPhase]
  rw [← hnorm]

private theorem standardCZEnergyTorus_nonneg {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) (z : PhaseTorus d) :
    0 ≤ standardCZEnergyTorus shifted z := by
  unfold standardCZEnergyTorus
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem standardCZEnergyTorus_aestronglyMeasurable {d r N : ℕ}
    (hd : 0 < d) (shifted : Fin r × Fin N → CZWindow d) :
    MeasureTheory.AEStronglyMeasurable (standardCZEnergyTorus shifted)
      (phaseTorusMeasure d) := by
  classical
  have hterm :
      ∀ i : Fin r × Fin N,
        MeasureTheory.AEStronglyMeasurable
          (fun z : PhaseTorus d => ‖czTorus (shifted i) z‖ ^ 2)
          (phaseTorusMeasure d) := by
    intro i
    have hcz :
        MeasureTheory.AEStronglyMeasurable (czTorus (shifted i))
          (phaseTorusMeasure d) := by
      exact (MeasureTheory.Lp.aestronglyMeasurable
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
          (shifted i).toSignal)).congr ((shifted i).zak_ae_eq hd)
    have hnorm :
        MeasureTheory.AEStronglyMeasurable
          (fun z : PhaseTorus d => ‖czTorus (shifted i) z‖)
          (phaseTorusMeasure d) := hcz.norm
    simpa [pow_two] using hnorm.mul hnorm
  unfold standardCZEnergyTorus
  let s : Finset (Fin r × Fin N) := Finset.univ
  change AEStronglyMeasurable
    (fun z : PhaseTorus d => ∑ i ∈ s, ‖czTorus (shifted i) z‖ ^ 2)
    (phaseTorusMeasure d)
  clear_value s
  induction s using Finset.induction_on with
  | empty =>
      simpa using
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : PhaseTorus d => (0 : ℝ)) (phaseTorusMeasure d))
  | @insert a s ha ih =>
      simpa [Finset.sum_insert, ha] using (hterm a).add ih

private theorem exists_standardCZEnergyTorus_bound {d r N : ℕ}
    (shifted : Fin r × Fin N → CZWindow d) :
    ∃ C, ∀ z : PhaseTorus d, standardCZEnergyTorus shifted z ≤ C := by
  classical
  choose C hC using fun i : Fin r × Fin N => exists_czTorus_bound (shifted i)
  refine ⟨∑ i : Fin r × Fin N, (max (C i) 0) ^ 2, fun z => ?_⟩
  unfold standardCZEnergyTorus
  refine Finset.sum_le_sum ?_
  intro i _
  have hnorm : ‖czTorus (shifted i) z‖ ≤ max (C i) 0 :=
    le_trans (hC i z) (le_max_left (C i) 0)
  nlinarith [norm_nonneg (czTorus (shifted i) z)]

private theorem standardCZEnergyTorus_integrable {d r N : ℕ}
    (hd : 0 < d) (shifted : Fin r × Fin N → CZWindow d) :
    MeasureTheory.Integrable (standardCZEnergyTorus shifted) (phaseTorusMeasure d) := by
  have hmeas :
      MeasureTheory.AEStronglyMeasurable (standardCZEnergyTorus shifted)
        (phaseTorusMeasure d) :=
    standardCZEnergyTorus_aestronglyMeasurable hd shifted
  obtain ⟨C, hC⟩ := exists_standardCZEnergyTorus_bound shifted
  have hbound : ∀ᵐ z ∂ phaseTorusMeasure d, |standardCZEnergyTorus shifted z| ≤ C := by
    filter_upwards with z
    have hz := hC z
    have hnonneg : 0 ≤ standardCZEnergyTorus shifted z :=
      standardCZEnergyTorus_nonneg shifted z
    simpa [abs_of_nonneg hnonneg] using hz
  exact memLp_one_iff_integrable.mp <| MeasureTheory.MemLp.of_bound hmeas C hbound

/-- Coefficient identity for a finite `C_Z` multiwindow family over the standard lattice. -/
theorem standardCZ_coeff_sq_sum_eq_energy_integral {d r N : ℕ}
    (hd : 0 < d) (shifted : Fin r × Fin N → CZWindow d) (f : SignalSpace d) :
    ∑' i : FiniteIndexFamilyIndex d r N,
        ‖@inner ℂ _ _ f (shiftedStandardCZMultiGaborFamily shifted i)‖ ^ 2
      = ∫ z : PhaseTorus d,
          ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d := by
  classical
  let J := Fin r × Fin N
  let e : J × StandardPhaseIndex d ≃ FiniteIndexFamilyIndex d r N :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun i => ((i.1, i.2.1), i.2.2)
      left_inv := by
        intro p
        cases p
        rfl
      right_inv := by
        intro i
        cases i
        rfl }
  let coeffPair : J × StandardPhaseIndex d → ℝ := fun p =>
    ‖@inner ℂ _ _ f (shiftedStandardCZMultiGaborFamily shifted (e p))‖ ^ 2
  have hleft :
      ∑' i : FiniteIndexFamilyIndex d r N,
          ‖@inner ℂ _ _ f (shiftedStandardCZMultiGaborFamily shifted i)‖ ^ 2 =
        ∑' p : J × StandardPhaseIndex d, coeffPair p := by
    symm
    unfold coeffPair
    exact e.tsum_eq fun i : FiniteIndexFamilyIndex d r N =>
      ‖@inner ℂ _ _ f (shiftedStandardCZMultiGaborFamily shifted i)‖ ^ 2
  have hrow :
      ∀ j : J, Summable fun nm : StandardPhaseIndex d => coeffPair (j, nm) := by
    intro j
    simpa [coeffPair, e, shiftedStandardCZMultiGaborFamily] using
      standardOneWindow_coeff_sq_summable hd (shifted j) f
  have houter :
      Summable fun j : J => ∑' nm : StandardPhaseIndex d, coeffPair (j, nm) := by
    refine summable_of_ne_finset_zero (s := Finset.univ) ?_
    intro j hj
    exact (hj (Finset.mem_univ j)).elim
  let coeffSigmaNN : Sigma (fun _ : J => StandardPhaseIndex d) → NNReal := fun s =>
    ⟨coeffPair (s.1, s.2), by positivity⟩
  let coeffPairNN : J × StandardPhaseIndex d → NNReal := fun p => ⟨coeffPair p, by positivity⟩
  have hrowNN : ∀ j : J, Summable fun nm : StandardPhaseIndex d => coeffSigmaNN ⟨j, nm⟩ := by
    intro j
    exact NNReal.summable_coe.mp <| by
      simpa [coeffSigmaNN, coeffPairNN] using hrow j
  have houterNN :
      Summable fun j : J => ∑' nm : StandardPhaseIndex d, coeffSigmaNN ⟨j, nm⟩ := by
    have houterReal :
        Summable fun j : J =>
          ((∑' nm : StandardPhaseIndex d, coeffSigmaNN ⟨j, nm⟩ : NNReal) : ℝ) := by
      simpa [coeffSigmaNN, coeffPairNN, NNReal.coe_tsum] using houter
    exact NNReal.summable_coe.mp houterReal
  have htotalNN : Summable coeffSigmaNN := by
    exact (NNReal.summable_sigma).2 ⟨hrowNN, houterNN⟩
  have htotalPairNN : Summable coeffPairNN := by
    let es : Sigma (fun _ : J => StandardPhaseIndex d) ≃ J × StandardPhaseIndex d :=
      Equiv.sigmaEquivProd J (StandardPhaseIndex d)
    have hsigmaProd :
        Summable fun s : Sigma (fun _ : J => StandardPhaseIndex d) => coeffPairNN (es s) := by
      simpa [coeffSigmaNN, coeffPairNN, es] using htotalNN
    exact (es.summable_iff).1 hsigmaProd
  have htotal : Summable coeffPair := by
    simpa [coeffPairNN] using (NNReal.summable_coe.mpr htotalPairNN)
  have hprod :
      ∑' p : J × StandardPhaseIndex d, coeffPair p =
        ∑' j : J, ∑' nm : StandardPhaseIndex d, coeffPair (j, nm) := by
    simpa using (Summable.tsum_prod' htotal hrow)
  have hrowIntegral :
      ∀ j : J,
        ∑' nm : StandardPhaseIndex d, coeffPair (j, nm) =
          ∫ z : PhaseTorus d,
            ‖((standardOneWindowKernel hd (shifted j) f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d := by
    intro j
    simpa [coeffPair, e, shiftedStandardCZMultiGaborFamily] using
      standardOneWindow_coeff_sq_sum_eq_kernel_integral hd (shifted j) f
  have hkernelInt :
      ∀ j : J,
        MeasureTheory.Integrable
          (fun z : PhaseTorus d =>
            ‖((standardOneWindowKernel hd (shifted j) f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2)
          (phaseTorusMeasure d) := by
    intro j
    simpa using
      (MeasureTheory.Lp.memLp (standardOneWindowKernel hd (shifted j) f)).integrable_norm_pow'
  let lhsTerm := fun j : J => fun z : PhaseTorus d =>
    ‖((standardOneWindowKernel hd (shifted j) f : ZakCodomain d) :
      PhaseTorus d → ℂ) z‖ ^ 2
  let rhsTerm := fun j : J => fun z : PhaseTorus d =>
    ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
      ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 * ‖czTorus (shifted j) z‖ ^ 2
  have hterm :
      ∀ j : J, ∀ᵐ z ∂ phaseTorusMeasure d, lhsTerm j z = rhsTerm j z := by
    intro j
    simpa [lhsTerm, rhsTerm] using standardOneWindowKernel_norm_sq_ae_eq hd (shifted j) f
  have hsumKernelAe :
      ∀ᵐ z ∂ phaseTorusMeasure d,
        ∑ j : J, lhsTerm j z =
          ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 * standardCZEnergyTorus shifted z := by
    have hsum :
        ∀ᵐ z ∂ phaseTorusMeasure d, ∑ j : J, lhsTerm j z = ∑ j : J, rhsTerm j z := by
      classical
      let s : Finset J := Finset.univ
      change ∀ᵐ z ∂ phaseTorusMeasure d, ∑ j ∈ s, lhsTerm j z = ∑ j ∈ s, rhsTerm j z
      clear_value s
      induction s using Finset.induction_on with
      | empty =>
          exact Filter.Eventually.of_forall fun _ => by simp
      | @insert a s ha ih =>
          have hae : ∀ᵐ z ∂ phaseTorusMeasure d, lhsTerm a z = rhsTerm a z := hterm a
          filter_upwards [ih, hae] with z hz hza
          simp [Finset.sum_insert, ha, hz, hza]
    filter_upwards [hsum] with z hz
    calc
      ∑ j : J, lhsTerm j z = ∑ j : J, rhsTerm j z := hz
      _ = ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 * standardCZEnergyTorus shifted z := by
        symm
        simpa [rhsTerm, standardCZEnergyTorus] using
          (Finset.mul_sum Finset.univ
            (fun j : J => ‖czTorus (shifted j) z‖ ^ 2)
            (‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
              ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2))
  calc
    ∑' i : FiniteIndexFamilyIndex d r N,
        ‖@inner ℂ _ _ f (shiftedStandardCZMultiGaborFamily shifted i)‖ ^ 2
      = ∑' p : J × StandardPhaseIndex d, coeffPair p := hleft
    _ = ∑' j : J, ∑' nm : StandardPhaseIndex d, coeffPair (j, nm) := hprod
    _ = ∑ j : J, ∑' nm : StandardPhaseIndex d, coeffPair (j, nm) := by
          rw [tsum_fintype]
    _ = ∑ j : J,
          ∫ z : PhaseTorus d,
            ‖((standardOneWindowKernel hd (shifted j) f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hrowIntegral j
    _ = ∫ z : PhaseTorus d, ∑ j : J, lhsTerm j z ∂ phaseTorusMeasure d := by
          symm
          simpa [lhsTerm] using MeasureTheory.integral_finset_sum Finset.univ
            (fun j _ => hkernelInt j)
    _ = ∫ z : PhaseTorus d,
          ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d := by
          apply MeasureTheory.integral_congr_ae
          exact hsumKernelAe

/-! ### From standard-lattice frame bounds to a torus energy lower bound -/

private theorem zakL2_one_norm_sq_integral_eq_norm_sq {d : ℕ} (hd : 0 < d)
    (f : SignalSpace d) :
    ∫ z : PhaseTorus d,
        ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
          ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d
      = ‖f‖ ^ 2 := by
  have hInnerInt :
      Integrable
        (fun z : PhaseTorus d =>
          inner ℂ
            (((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
              ZakCodomain d) : PhaseTorus d → ℂ) z)
            (((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
              ZakCodomain d) : PhaseTorus d → ℂ) z))
        (phaseTorusMeasure d) := by
    simpa using MeasureTheory.L2.integrable_inner
      (f := (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
        ZakCodomain d))
      (g := (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
        ZakCodomain d))
  calc
    ∫ z : PhaseTorus d,
        ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
          ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d
      = ∫ z : PhaseTorus d,
          RCLike.re
            (inner ℂ
              (((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
                ZakCodomain d) : PhaseTorus d → ℂ) z)
              (((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
                ZakCodomain d) : PhaseTorus d → ℂ) z))
          ∂ phaseTorusMeasure d := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with z
            rw [RCLike.inner_apply, RCLike.mul_re]
            simp [RCLike.norm_sq_eq_def]
    _ = RCLike.re
        (@inner ℂ _ _
          (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d)
          (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
            ZakCodomain d)) := by
          exact integral_re hInnerInt
    _ = ‖(zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
          ZakCodomain d)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [pow_two]
    _ = ‖f‖ ^ 2 := by
          rw [(zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).norm_map]

/-- Exact standard Zak energy `1` gives Parseval frame bounds for the shifted standard
multiwindow family. -/
theorem standard_shifted_parseval_of_energy_eq_one {d r N : ℕ} (hd : 0 < d)
    (shifted : Fin r × Fin N → CZWindow d)
    (henergy : ∀ p : PhaseSpace d, standardCZEnergy shifted p = 1) :
    HasFrameBounds (shiftedStandardCZMultiGaborFamily shifted) 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro f
  let hq : 0 < (1 : ℕ) := by norm_num
  have htorus : ∀ z : PhaseTorus d, standardCZEnergyTorus shifted z = 1 := by
    intro z
    calc
      standardCZEnergyTorus shifted z =
          standardCZEnergyTorus shifted
            (phaseToTorus (d := d) (q := 1) hq (phaseRep (d := d) (q := 1) hq z)) := by
            rw [phaseToTorus_phaseRep]
      _ = standardCZEnergy shifted (phaseRep (d := d) (q := 1) hq z) := by
            rw [standardCZEnergyTorus_comp_phaseToTorus]
      _ = 1 := henergy _
  have hcoeff := standardCZ_coeff_sq_sum_eq_energy_integral hd shifted f
  have hintegral :
      (∫ z : PhaseTorus d,
          ‖((zakL2 (d := d) (q := 1) hq hd f : ZakCodomain d) :
            PhaseTorus d → ℂ) z‖ ^ 2 *
            standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d)
        = ‖f‖ ^ 2 := by
    calc
      (∫ z : PhaseTorus d,
          ‖((zakL2 (d := d) (q := 1) hq hd f : ZakCodomain d) :
            PhaseTorus d → ℂ) z‖ ^ 2 *
            standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d)
        = ∫ z : PhaseTorus d,
            ‖((zakL2 (d := d) (q := 1) hq hd f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with z
            rw [htorus z]
            ring
      _ = ‖f‖ ^ 2 := zakL2_one_norm_sq_integral_eq_norm_sq hd f
  have hsum :
      ∑' i : FiniteIndexFamilyIndex d r N,
          ‖@inner ℂ _ _ f (shiftedStandardCZMultiGaborFamily shifted i)‖ ^ 2 =
        ‖f‖ ^ 2 := by
    rw [hcoeff, hintegral]
  constructor
  · rw [hsum]
    nlinarith
  · rw [hsum]
    nlinarith

private theorem standardCZ_frameBounds_setIntegral_lower {d r N : ℕ} (hd : 0 < d)
    (shifted : Fin r × Fin N → CZWindow d) {s : Set (PhaseTorus d)}
    (hs : MeasurableSet s) (hμs : phaseTorusMeasure d s ≠ ⊤) {A B : ℝ}
    (h : HasFrameBounds (shiftedStandardCZMultiGaborFamily shifted) A B) :
    A * (phaseTorusMeasure d).real s ≤
      ∫ z in s, standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d := by
  rcases h with ⟨_hA, _hAB, hframe⟩
  let ind : ZakCodomain d := indicatorConstLp 2 hs hμs (1 : ℂ)
  let f0 : SignalSpace d :=
    (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).symm ind
  have hcoeff := standardCZ_coeff_sq_sum_eq_energy_integral hd shifted f0
  have hframe0 := hframe f0
  have hnorm : ‖f0‖ ^ 2 = (phaseTorusMeasure d).real s := by
    dsimp [f0, ind]
    calc
      ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).symm
          (indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d))‖ ^ 2 =
          ‖(indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d)‖ ^ 2 := by
            rw [← (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
              hd).symm.norm_map]
      _ = (phaseTorusMeasure d).real s := by
            have hsq :
                (((‖(indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d)‖ ^ 2 : ℝ) :
                  ℂ)) = (((phaseTorusMeasure d).real s : ℝ) : ℂ) := by
              simpa [inner_self_eq_norm_sq_to_K, Set.inter_self] using
                (MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
                  (μ := phaseTorusMeasure d) hs hs hμs hμs)
            exact_mod_cast hsq
  have hind :
      ∫ z : PhaseTorus d,
        ‖((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
          ((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).symm
            (indicatorConstLp 2 hs hμs (1 : ℂ))) : ZakCodomain d) :
            PhaseTorus d → ℂ) z‖ ^ 2 * standardCZEnergyTorus shifted z
          ∂ phaseTorusMeasure d
        = ∫ z in s, standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d := by
    rw [(zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd).apply_symm_apply]
    calc
      ∫ z : PhaseTorus d,
          ‖((indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d) :
            PhaseTorus d → ℂ) z‖ ^ 2 * standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d
        = ∫ z : PhaseTorus d,
            s.indicator (standardCZEnergyTorus shifted) z ∂ phaseTorusMeasure d := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards
              [@indicatorConstLp_coeFn _ _ _ 2 (phaseTorusMeasure d) _ s hs hμs (1 : ℂ)]
              with z hz
            by_cases hzs : z ∈ s
            · simp [hz, hzs]
            · simp [hz, hzs]
      _ = ∫ z in s, standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d := by
            exact MeasureTheory.integral_indicator hs
  have hlow := hframe0.1
  rw [hcoeff, hind, hnorm] at hlow
  exact hlow

private theorem standardCZ_frameBounds_ae_energy_lower {d r N : ℕ} (hd : 0 < d)
    (shifted : Fin r × Fin N → CZWindow d) {A B : ℝ}
    (h : HasFrameBounds (shiftedStandardCZMultiGaborFamily shifted) A B) :
    ∀ᵐ z ∂ phaseTorusMeasure d, A ≤ standardCZEnergyTorus shifted z := by
  have hEInt := standardCZEnergyTorus_integrable hd shifted
  refine MeasureTheory.ae_le_of_forall_setIntegral_le (MeasureTheory.integrable_const A) hEInt ?_
  intro s hs hμs
  calc
    ∫ z in s, A ∂ phaseTorusMeasure d = A * (phaseTorusMeasure d).real s := by
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
        smul_eq_mul, mul_comm]
    _ ≤ ∫ z in s, standardCZEnergyTorus shifted z ∂ phaseTorusMeasure d :=
      standardCZ_frameBounds_setIntegral_lower hd shifted hs hμs.ne h

/-! ### Pointwise positivity of the raw standard energy -/

theorem standardCZEnergy_ge_everywhere_of_standard_frameBounds {d r N : ℕ} (hd : 0 < d)
    (shifted : Fin r × Fin N → CZWindow d) {A B : ℝ}
    (h : HasFrameBounds (shiftedStandardCZMultiGaborFamily shifted) A B) :
    ∀ p : PhaseSpace d, A ≤ standardCZEnergy shifted p := by
  let hq : 0 < (1 : ℕ) := by norm_num
  have hrect_meas : MeasurableSet (Q hq ×ˢ Qdual hq : Set (PhaseSpace d)) := by
    have hQ : MeasurableSet (Q hq : Set (RealCoord d)) := by
      rw [Q]
      measurability
    have hQdual : MeasurableSet (Qdual hq : Set (RealCoord d)) := by
      rw [Qdual]
      measurability
    exact hQ.prod hQdual
  have hrect_closure :
      Q hq ×ˢ Qdual hq ⊆ closure (interior (Q hq ×ˢ Qdual hq : Set (PhaseSpace d))) := by
    intro p hp
    rcases hp with ⟨hx, hω⟩
    have hx' : p.1 ∈ closure (interior (Q hq : Set (RealCoord d))) := by
      have hEq :
          Q hq = Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1 := by
        ext x
        constructor
        · intro hx i _
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Q, hi] using hx i
          · simpa [Q, hi] using hx i
        · intro hx i
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Q, hi] using hx i (by simp)
          · simpa [Q, hi] using hx i (by simp)
      rw [hEq, interior_pi_set Set.finite_univ, closure_pi_set]
      intro i _
      have hxi : p.1 i ∈ Set.Ico (0 : ℝ) 1 := by
        by_cases hi : (i : ℕ) + 1 = d
        · simpa [Q, hi] using hx i
        · simpa [Q, hi] using hx i
      simpa using (Ico_subset_closure_interior (0 : ℝ) (1 : ℝ)) hxi
    have hω' : p.2 ∈ closure (interior (Qdual hq : Set (RealCoord d))) := by
      have hEq :
          Qdual hq = Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1 := by
        ext x
        constructor
        · intro hx i _
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Qdual, hi] using hx i
          · simpa [Qdual, hi] using hx i
        · intro hx i
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Qdual, hi] using hx i (by simp)
          · simpa [Qdual, hi] using hx i (by simp)
      rw [hEq, interior_pi_set Set.finite_univ, closure_pi_set]
      intro i _
      have hωi : p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
        by_cases hi : (i : ℕ) + 1 = d
        · simpa [Qdual, hi] using hω i
        · simpa [Qdual, hi] using hω i
      simpa using (Ico_subset_closure_interior (0 : ℝ) (1 : ℝ)) hωi
    simpa [interior_prod_eq, closure_prod_eq] using ⟨hx', hω'⟩
  have hrect_box :
      Q hq ×ˢ Qdual hq ⊆ unitPhaseCoordBox d ×ˢ unitPhaseCoordBox d := by
    intro p hp
    rcases hp with ⟨hx, hω⟩
    refine ⟨?_, ?_⟩
    · intro i _
      by_cases hi : (i : ℕ) + 1 = d
      · have hi_mem : p.1 i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [Q, hi] using hx i
        exact ⟨hi_mem.1, hi_mem.2.le⟩
      · have hi_mem : p.1 i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [Q, hi] using hx i
        exact ⟨hi_mem.1, hi_mem.2.le⟩
    · intro i _
      by_cases hi : (i : ℕ) + 1 = d
      · have hi_mem : p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [Qdual, hi] using hω i
        exact ⟨hi_mem.1, hi_mem.2.le⟩
      · have hi_mem : p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [Qdual, hi] using hω i
        exact ⟨hi_mem.1, hi_mem.2.le⟩
  have hAE := standardCZ_frameBounds_ae_energy_lower hd shifted h
  let defectTorus : PhaseTorus d → ℝ := fun z => max (A - standardCZEnergyTorus shifted z) 0
  have hdefectTorusInt : Integrable defectTorus (phaseTorusMeasure d) := by
    have hmeas : AEStronglyMeasurable defectTorus (phaseTorusMeasure d) := by
      let φ : ℝ → ℝ := fun t => max (A - t) 0
      have hφ : Continuous φ := by
        continuity
      exact hφ.comp_aestronglyMeasurable
        (standardCZEnergyTorus_aestronglyMeasurable hd shifted)
    obtain ⟨C, hC⟩ := exists_standardCZEnergyTorus_bound shifted
    have hbound : ∀ᵐ z ∂ phaseTorusMeasure d, |defectTorus z| ≤ (|A| + C) := by
      filter_upwards with z
      have hz : standardCZEnergyTorus shifted z ≤ C := hC z
      have hnonneg : 0 ≤ standardCZEnergyTorus shifted z :=
        standardCZEnergyTorus_nonneg shifted z
      dsimp [defectTorus]
      have hmax_nonneg : 0 ≤ max (A - standardCZEnergyTorus shifted z) 0 :=
        le_max_right _ _
      have hmax_le_abs :
          max (A - standardCZEnergyTorus shifted z) 0 ≤
            |A - standardCZEnergyTorus shifted z| := by
        refine max_le ?_ ?_
        · exact le_abs_self _
        · exact abs_nonneg _
      have hsub : |A - standardCZEnergyTorus shifted z| ≤ |A| + C := by
        refine abs_le.mpr ?_
        constructor
        · have hAlo : -|A| ≤ A := neg_abs_le A
          linarith
        · have hAhi : A ≤ |A| := le_abs_self A
          linarith
      rw [abs_of_nonneg hmax_nonneg]
      exact le_trans hmax_le_abs hsub
    exact memLp_one_iff_integrable.mp <| MeasureTheory.MemLp.of_bound hmeas (|A| + C) hbound
  have hdefectTorusAeZero : defectTorus =ᵐ[phaseTorusMeasure d] 0 := by
    filter_upwards [hAE] with z hz
    dsimp [defectTorus]
    simp [hz]
  let defectRaw : PhaseSpace d → ℝ := fun p => max (A - standardCZEnergy shifted p) 0
  have hrectAeZero : defectRaw =ᵐ[MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)] 0 := by
    have hrectIntZero : ∫ p in (Q hq ×ˢ Qdual hq), defectRaw p = 0 := by
      have hmp := phaseToTorus_measurePreserving hq defectTorus hdefectTorusInt
      have hzeroTorus : ∫ z : PhaseTorus d, defectTorus z ∂ phaseTorusMeasure d = 0 := by
        rw [MeasureTheory.integral_congr_ae hdefectTorusAeZero]
        simp
      calc
        ∫ p in (Q hq ×ˢ Qdual hq), defectRaw p
            = ∫ p in (Q hq ×ˢ Qdual hq), defectTorus (phaseToTorus hq p) := by
                apply MeasureTheory.integral_congr_ae
                filter_upwards [MeasureTheory.self_mem_ae_restrict hrect_meas] with p hp
                simp [defectTorus, defectRaw, standardCZEnergyTorus_comp_phaseToTorus]
        _ = ∫ z : PhaseTorus d, defectTorus z ∂ phaseTorusMeasure d := by
              exact hmp.symm
        _ = 0 := hzeroTorus
    have hdefectRawNonneg :
        0 ≤ᵐ[MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)] defectRaw := by
      filter_upwards with p
      dsimp [defectRaw]
      positivity
    have hdefectRawCont : Continuous defectRaw := by
      dsimp [defectRaw]
      exact (continuous_const.sub (standardCZEnergy_continuous shifted)).max continuous_const
    have hcompactBox :
        IsCompact (unitPhaseCoordBox d ×ˢ unitPhaseCoordBox d : Set (PhaseSpace d)) := by
      exact (unitPhaseCoordBox_isCompact (d := d)).prod (unitPhaseCoordBox_isCompact (d := d))
    have hrect_lt_top :
        MeasureTheory.volume (Q hq ×ˢ Qdual hq : Set (PhaseSpace d)) < ⊤ := by
      exact lt_of_le_of_lt (MeasureTheory.measure_mono hrect_box) hcompactBox.measure_lt_top
    letI :
        IsFiniteMeasure
          (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq : Set (PhaseSpace d))) :=
      ⟨by simpa using hrect_lt_top⟩
    have hboxBound :
        ∃ C, ∀ p ∈ (unitPhaseCoordBox d ×ˢ unitPhaseCoordBox d : Set (PhaseSpace d)),
          |defectRaw p| ≤ C := by
      obtain ⟨C, hC⟩ := hcompactBox.exists_bound_of_continuousOn
        (f := defectRaw) hdefectRawCont.continuousOn
      exact ⟨C, hC⟩
    obtain ⟨C, hC⟩ := hboxBound
    have hdefectRawMeas :
        AEStronglyMeasurable defectRaw
          (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)) := by
      exact hdefectRawCont.aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self
    have hdefectRawInt :
        Integrable defectRaw (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)) := by
      have hbound :
          ∀ᵐ p ∂ MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq), |defectRaw p| ≤ C := by
        filter_upwards [MeasureTheory.self_mem_ae_restrict hrect_meas] with p hp
        exact hC p (hrect_box hp)
      exact memLp_one_iff_integrable.mp <| MeasureTheory.MemLp.of_bound hdefectRawMeas C hbound
    exact (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hdefectRawNonneg hdefectRawInt).mp
      hrectIntZero
  have hdefectRawCont : Continuous defectRaw := by
    dsimp [defectRaw]
    exact (continuous_const.sub (standardCZEnergy_continuous shifted)).max continuous_const
  intro p
  let p0 : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  have hp0_mem : p0 ∈ Q hq ×ˢ Qdual hq := phaseRep_mem_fundamentalRectangle hq (phaseToTorus hq p)
  have hdefectEq :
      Set.EqOn defectRaw 0 (Q hq ×ˢ Qdual hq : Set (PhaseSpace d)) := by
    exact MeasureTheory.Measure.eqOn_of_ae_eq hrectAeZero
      hdefectRawCont.continuousOn continuousOn_const
      hrect_closure
  have hp0zero : defectRaw p0 = 0 := hdefectEq hp0_mem
  have hp0ge : A ≤ standardCZEnergy shifted p0 := by
    by_contra hp0lt
    have hlt : standardCZEnergy shifted p0 < A := lt_of_not_ge hp0lt
    have hpos : 0 < defectRaw p0 := by
      dsimp [defectRaw]
      simp [hlt.le, sub_pos.mpr hlt]
    linarith
  have hpEq : standardCZEnergy shifted p0 = standardCZEnergy shifted p := by
    simpa [p0, standardCZEnergyTorus] using
      (standardCZEnergyTorus_comp_phaseToTorus shifted p)
  rw [hpEq] at hp0ge
  exact hp0ge

theorem standardFrameEnergyTarget (d : ℕ) : StandardFrameEnergyTarget d := by
  intro hd r N shifted hFrame p
  rcases hFrame with ⟨A, B, hAB⟩
  have hd0 : 0 < d := lt_trans (by norm_num : (0 : ℕ) < 1) hd
  have hge :
      A ≤ standardCZEnergy shifted p :=
    standardCZEnergy_ge_everywhere_of_standard_frameBounds
      (d := d) (r := r) (N := N) hd0 shifted hAB p
  simpa [standardCZEnergy] using hAB.1.trans_le hge

end

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
