/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.ZakTransformL2
import SchwartzGaborFrames.Common.TorusPositivity
import SchwartzGaborFrames.Project.ReductionToCriticalMultiwindow

/-!
# Project/FrameCriterionPositivity

Project-specific Zak-energy function built from shifted windows, and the
theorem that a `Λ_q` frame hypothesis forces that energy positive everywhere.
-/

namespace SchwartzGaborFrames
namespace Project

open Common MeasureTheory

noncomputable section

local instance : MeasureTheory.MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

local instance :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  instIsProbabilityMeasureUnitAddCircleVolume

local instance :
    MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  instIsAddHaarMeasureUnitAddCircleVolume

/-! ### Definition block A: Zak energy of the shifted window family -/

def shiftedWindowEnergyRaw {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) : ℝ :=
  ∑ r : Fin q, zakNormSqRaw hq (shiftedWindowSchwartz g r) p

theorem shiftedWindowEnergyRaw_continuous {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) :
    Continuous (shiftedWindowEnergyRaw hq g) := by
  unfold shiftedWindowEnergyRaw
  classical
  simpa using continuous_finset_sum (Finset.univ)
    (fun r _ => zakNormSqRaw_continuous hq (shiftedWindowSchwartz g r))

theorem shiftedWindowEnergyRaw_shift_time {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (n : Fin d → ℤ) (x ω : RealCoord d) :
    shiftedWindowEnergyRaw hq g (x + lambdaOfInt hq n, ω) = shiftedWindowEnergyRaw hq g (x, ω) := by
  classical
  unfold shiftedWindowEnergyRaw
  refine Finset.sum_congr rfl ?_
  intro r _
  exact zakNormSqRaw_shift_time hq (shiftedWindowSchwartz g r) n x ω

theorem shiftedWindowEnergyRaw_shift_freq {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (m : Fin d → ℤ) (x ω : RealCoord d) :
    shiftedWindowEnergyRaw hq g (x, ω + muOfInt hq m) = shiftedWindowEnergyRaw hq g (x, ω) := by
  classical
  unfold shiftedWindowEnergyRaw
  refine Finset.sum_congr rfl ?_
  intro r _
  exact zakNormSqRaw_shift_freq hq (shiftedWindowSchwartz g r) m x ω

def shiftedWindowEnergyTorus {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (z : PhaseTorus d) : ℝ :=
  shiftedWindowEnergyRaw hq g (phaseRep hq z)

theorem shiftedWindowEnergyTorus_comp_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    shiftedWindowEnergyTorus hq g (phaseToTorus hq p) = shiftedWindowEnergyRaw hq g p := by
  classical
  unfold shiftedWindowEnergyTorus shiftedWindowEnergyRaw
  refine Finset.sum_congr rfl ?_
  intro r _
  simpa using
    (zakNormSqRaw_phaseRep_phaseToTorus hq (shiftedWindowSchwartz g r) p).symm

private theorem shiftedWindowEnergyRaw_nonneg {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    0 ≤ shiftedWindowEnergyRaw hq g p := by
  unfold shiftedWindowEnergyRaw
  refine Finset.sum_nonneg ?_
  intro r _
  simp [zakNormSqRaw]

private theorem shiftedWindowEnergyTorus_nonneg {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (z : PhaseTorus d) :
    0 ≤ shiftedWindowEnergyTorus hq g z := by
  exact shiftedWindowEnergyRaw_nonneg hq g (phaseRep hq z)

private theorem shiftedWindowEnergyTorus_ae_eq_zakL2_sum {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    shiftedWindowEnergyTorus hq g =ᵐ[phaseTorusMeasure d]
      fun z => ∑ r : Fin q,
        ‖((zakL2 hq hd ((shiftedWindowSchwartz g r).toLp 2 MeasureTheory.volume) :
            ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 := by
  classical
  let lhsTerm := fun r : Fin q => fun z : PhaseTorus d =>
    zakNormSqRaw hq (shiftedWindowSchwartz g r) (phaseRep hq z)
  let rhsTerm := fun r : Fin q => fun z : PhaseTorus d =>
    ‖((zakL2 hq hd ((shiftedWindowSchwartz g r).toLp 2 MeasureTheory.volume) :
        ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
  have hterm :
      ∀ r : Fin q, ∀ᵐ z ∂ phaseTorusMeasure d, lhsTerm r z = rhsTerm r z := by
    intro r
    filter_upwards [zakL2_eq_zakTorus_ae hq hd (shiftedWindowSchwartz g r)] with z hz
    simp [lhsTerm, rhsTerm, zakTorus, zakNormSqRaw, hz]
  have hsum :
      ∀ᵐ z ∂ phaseTorusMeasure d, ∑ r : Fin q, lhsTerm r z = ∑ r : Fin q, rhsTerm r z := by
    classical
    let s : Finset (Fin q) := Finset.univ
    change ∀ᵐ z ∂ phaseTorusMeasure d, ∑ r ∈ s, lhsTerm r z = ∑ r ∈ s, rhsTerm r z
    clear_value s
    induction s using Finset.induction_on with
    | empty =>
        exact Filter.Eventually.of_forall fun _ => by simp
    | @insert a s ha ih =>
        filter_upwards [ih, hterm a] with z hz hza
        simp [Finset.sum_insert, ha, hz, hza]
  filter_upwards [hsum] with z hz
  simpa [shiftedWindowEnergyTorus, shiftedWindowEnergyRaw, lhsTerm, rhsTerm] using hz

private theorem shiftedWindowEnergyTorus_aestronglyMeasurable {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    AEStronglyMeasurable (shiftedWindowEnergyTorus hq g) (phaseTorusMeasure d) := by
  classical
  let rhsTerm := fun r : Fin q => fun z : PhaseTorus d =>
    ‖((zakL2 hq hd ((shiftedWindowSchwartz g r).toLp 2 MeasureTheory.volume) :
        ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
  have hterm :
      ∀ r : Fin q, AEStronglyMeasurable (rhsTerm r) (phaseTorusMeasure d) := by
    intro r
    have hZak :
        AEStronglyMeasurable
          (fun z : PhaseTorus d =>
            (((zakL2 hq hd ((shiftedWindowSchwartz g r).toLp 2 MeasureTheory.volume) :
              ZakCodomain d) : PhaseTorus d → ℂ) z))
          (phaseTorusMeasure d) := by
      exact MeasureTheory.Lp.aestronglyMeasurable
        (zakL2 hq hd ((shiftedWindowSchwartz g r).toLp 2 MeasureTheory.volume))
    have hNorm :
        AEStronglyMeasurable
          (fun z : PhaseTorus d =>
            ‖((zakL2 hq hd ((shiftedWindowSchwartz g r).toLp 2 MeasureTheory.volume) :
                ZakCodomain d) : PhaseTorus d → ℂ) z‖)
          (phaseTorusMeasure d) := hZak.norm
    simpa [rhsTerm, pow_two] using hNorm.mul hNorm
  have hsum :
      AEStronglyMeasurable
        (fun z : PhaseTorus d => ∑ r : Fin q, rhsTerm r z)
        (phaseTorusMeasure d) := by
    classical
    let s : Finset (Fin q) := Finset.univ
    change AEStronglyMeasurable
      (fun z : PhaseTorus d => ∑ r ∈ s, rhsTerm r z)
      (phaseTorusMeasure d)
    clear_value s
    induction s using Finset.induction_on with
    | empty =>
        simpa using
          (aestronglyMeasurable_const :
            AEStronglyMeasurable (fun _ : PhaseTorus d => (0 : ℝ)) (phaseTorusMeasure d))
    | @insert a s ha ih =>
        simpa [Finset.sum_insert, ha] using (hterm a).add ih
  exact hsum.congr (shiftedWindowEnergyTorus_ae_eq_zakL2_sum hq hd g).symm

private theorem zakL2_norm_sq_integral_eq_norm_sq {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SignalSpace d) :
    ∫ z : PhaseTorus d, ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
      ∂ phaseTorusMeasure d
      = ‖f‖ ^ 2 := by
  have hInnerInt :
      Integrable
          (fun z : PhaseTorus d =>
          inner ℂ
            (((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z)
            (((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z))
        (phaseTorusMeasure d) := by
    simpa using MeasureTheory.L2.integrable_inner
      (f := (zakL2 hq hd f : ZakCodomain d)) (g := (zakL2 hq hd f : ZakCodomain d))
  calc
    ∫ z : PhaseTorus d, ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
        ∂ phaseTorusMeasure d
      = ∫ z : PhaseTorus d,
          RCLike.re
            (inner ℂ
              (((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z)
              (((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z))
          ∂ phaseTorusMeasure d := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with z
            rw [RCLike.inner_apply, RCLike.mul_re]
            simp [RCLike.norm_sq_eq_def]
    _ = RCLike.re (@inner ℂ _ _ (zakL2 hq hd f : ZakCodomain d) (zakL2 hq hd f)) := by
          exact integral_re hInnerInt
    _ = ‖(zakL2 hq hd f : ZakCodomain d)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [pow_two]
    _ = ‖f‖ ^ 2 := by
          rw [(zakL2 hq hd).norm_map]

/-! ### Private helper block: bounded Zak representatives -/

private def phaseCoordBox (d q : ℕ) : Set (RealCoord d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) q

private theorem phaseCoordBox_isCompact {d q : ℕ} :
    IsCompact (phaseCoordBox d q) := by
  simpa [phaseCoordBox] using
    (isCompact_univ_pi fun _ : Fin d => isCompact_Icc)

private theorem phaseRep_mem_phaseCoordBox {d q : ℕ} (hq : 0 < q) (z : PhaseTorus d) :
    phaseRep hq z ∈ phaseCoordBox d q ×ˢ phaseCoordBox d q := by
  rcases phaseRep_mem_fundamentalRectangle hq z with ⟨hx, hω⟩
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast hq
  have hq_one : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt hq
  have hq_inv : ((q : ℝ)⁻¹) ≤ q := by
    have hq_inv_one : ((q : ℝ)⁻¹) ≤ 1 := by
      simpa [one_div] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hq_one
    exact le_trans hq_inv_one hq_one
  refine ⟨?_, ?_⟩
  · intro i _
    by_cases hi : (i : ℕ) + 1 = d
    · have hi_mem : (phaseRep hq z).1 i ∈ Set.Ico (0 : ℝ) q := by
        simpa [Q, hi] using hx i
      rcases hi_mem with ⟨h0, hq'⟩
      exact ⟨h0, hq'.le⟩
    · have hi_mem : (phaseRep hq z).1 i ∈ Set.Ico (0 : ℝ) 1 := by
        simpa [Q, hi] using hx i
      rcases hi_mem with ⟨h0, h1⟩
      exact ⟨h0, le_trans h1.le hq_one⟩
  · intro i _
    by_cases hi : (i : ℕ) + 1 = d
    · have hi_mem : (phaseRep hq z).2 i ∈ Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) := by
        simpa [Qdual, hi] using hω i
      rcases hi_mem with ⟨h0, hq'⟩
      exact ⟨h0, le_trans hq'.le hq_inv⟩
    · have hi_mem : (phaseRep hq z).2 i ∈ Set.Ico (0 : ℝ) 1 := by
        simpa [Qdual, hi] using hω i
      rcases hi_mem with ⟨h0, h1⟩
      exact ⟨h0, le_trans h1.le hq_one⟩

private theorem exists_shiftedWindowEnergyTorus_bound {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) :
    ∃ C, ∀ z : PhaseTorus d, shiftedWindowEnergyTorus hq g z ≤ C := by
  let S : Set (RealCoord d) := phaseCoordBox d q
  have hcompact : IsCompact (S ×ˢ S) :=
    (phaseCoordBox_isCompact (d := d) (q := q)).prod
      (phaseCoordBox_isCompact (d := d) (q := q))
  have hcont : ContinuousOn (shiftedWindowEnergyRaw hq g) (S ×ˢ S) := by
    simpa using ((shiftedWindowEnergyRaw_continuous hq g).continuousOn :
      ContinuousOn (shiftedWindowEnergyRaw hq g) (S ×ˢ S))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (f := shiftedWindowEnergyRaw hq g) hcont
  refine ⟨C, fun z => ?_⟩
  have hzabs : |shiftedWindowEnergyRaw hq g (phaseRep hq z)| ≤ C := by
    simpa [Real.norm_eq_abs, shiftedWindowEnergyTorus, S] using
      hC (phaseRep hq z) (phaseRep_mem_phaseCoordBox hq z)
  have hnonneg : 0 ≤ shiftedWindowEnergyRaw hq g (phaseRep hq z) :=
    shiftedWindowEnergyRaw_nonneg hq g (phaseRep hq z)
  exact (abs_le.mp hzabs).2

private theorem shiftedWindowEnergyTorus_integrable {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    Integrable (shiftedWindowEnergyTorus hq g) (phaseTorusMeasure d) := by
  have hmeas :
      AEStronglyMeasurable (shiftedWindowEnergyTorus hq g) (phaseTorusMeasure d) :=
    shiftedWindowEnergyTorus_aestronglyMeasurable hq hd g
  obtain ⟨C, hC⟩ := exists_shiftedWindowEnergyTorus_bound hq g
  have hbound : ∀ᵐ z ∂ phaseTorusMeasure d, |shiftedWindowEnergyTorus hq g z| ≤ C := by
    filter_upwards with z
    have hz := hC z
    have hnonneg : 0 ≤ shiftedWindowEnergyTorus hq g z :=
      shiftedWindowEnergyTorus_nonneg hq g z
    simpa [abs_of_nonneg hnonneg] using hz
  exact memLp_one_iff_integrable.mp <| MeasureTheory.MemLp.of_bound hmeas C hbound

private theorem exists_zakTorus_bound {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) :
    ∃ C, ∀ z : PhaseTorus d, ‖zakTorus hq g z‖ ≤ C := by
  let S : Set (RealCoord d) := phaseCoordBox d q
  have hcompact : IsCompact (S ×ˢ S) :=
    (phaseCoordBox_isCompact (d := d) (q := q)).prod
      (phaseCoordBox_isCompact (d := d) (q := q))
  have hcont : ContinuousOn (fun p : PhaseSpace d => zakRaw hq g p) (S ×ˢ S) := by
    simpa using ((zakRaw_contDiff hq g).continuous.continuousOn :
      ContinuousOn (fun p : PhaseSpace d => zakRaw hq g p) (S ×ˢ S))
  obtain ⟨C, hC⟩ :=
    hcompact.exists_bound_of_continuousOn (f := fun p : PhaseSpace d => zakRaw hq g p) hcont
  refine ⟨C, fun z => ?_⟩
  simpa [zakTorus, S] using hC (phaseRep hq z) (phaseRep_mem_phaseCoordBox hq z)

private theorem zakTorus_conj_memLp_top {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    MeasureTheory.MemLp (fun z : PhaseTorus d => star (zakTorus hq g z))
      ⊤ (phaseTorusMeasure d) := by
  have hmeas :
      MeasureTheory.AEStronglyMeasurable (fun z : PhaseTorus d => zakTorus hq g z)
        (phaseTorusMeasure d) := by
    exact (MeasureTheory.Lp.aestronglyMeasurable
      (zakL2 hq hd (g.toLp 2 MeasureTheory.volume))).congr (zakL2_eq_zakTorus_ae hq hd g)
  obtain ⟨C, hC⟩ := exists_zakTorus_bound hq g
  refine MeasureTheory.memLp_top_of_bound hmeas.star C ?_
  exact Filter.Eventually.of_forall fun z => by
    simpa [norm_star] using hC z

private def zakTorusConjTop {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
  (zakTorus_conj_memLp_top hq hd g).toLp fun z => star (zakTorus hq g z)

private theorem zakTorusConjTop_ae_eq {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) :
    (zakTorusConjTop hq hd g : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d]
      fun z => star (zakTorus hq g z) := by
  exact MeasureTheory.MemLp.coeFn_toLp (zakTorus_conj_memLp_top hq hd g)

private def oneWindowKernel {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) : ZakCodomain d :=
  zakTorusConjTop hq hd g • zakL2 hq hd f

private theorem oneWindowKernel_ae_eq {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) :
    (oneWindowKernel hq hd g f : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d]
      fun z => star (zakTorus hq g z) * ((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z := by
  have hsmul :
      ((oneWindowKernel hq hd g f : ZakCodomain d) : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d]
        fun z => (zakTorusConjTop hq hd g : PhaseTorus d → ℂ) z *
          ((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z := by
    simpa [oneWindowKernel] using
      MeasureTheory.Lp.coeFn_lpSMul (zakTorusConjTop hq hd g) (zakL2 hq hd f)
  refine hsmul.trans ?_
  filter_upwards [zakTorusConjTop_ae_eq hq hd g] with z hz
  simp [hz]

private theorem oneWindow_rectFourierCoeff_eq_conj_inner {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) (nm : PhaseIntIndex d) :
    rectFourierCoeff (oneWindowKernel hq hd g f) nm =
      star (@inner ℂ _ _ (zakL2 hq hd f)
        (rectCharacterMulZakL2 hq nm (zakL2 hq hd (g.toLp 2 MeasureTheory.volume)))) := by
  rw [rectFourierCoeff_eq_mFourierCoeff]
  rw [UnitAddTorus.mFourierCoeff, MeasureTheory.L2.inner_def]
  trans ∫ z : PhaseTorus d,
      star
        (inner ℂ (((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z)
          (((rectCharacterMulZakL2 hq nm
            (zakL2 hq hd (g.toLp 2 MeasureTheory.volume)) : ZakCodomain d) :
            PhaseTorus d → ℂ) z)) ∂ phaseTorusMeasure d
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [oneWindowKernel_ae_eq hq hd g f, rectCharacterMulZakL2_ae_eq hq nm
      (zakL2 hq hd (g.toLp 2 MeasureTheory.volume)), zakL2_eq_zakTorus_ae hq hd g]
      with z hzK hzχ hzG
    simp only [hzK, hzχ, hzG, RCLike.inner_apply]
    rw [UnitAddTorus.mFourier_neg, rectCharacter_eq_mFourier]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · exact integral_conj (μ := phaseTorusMeasure d)
      (f := fun z : PhaseTorus d =>
        inner ℂ (((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z)
          (((rectCharacterMulZakL2 hq nm
            (zakL2 hq hd (g.toLp 2 MeasureTheory.volume)) : ZakCodomain d) :
            PhaseTorus d → ℂ) z))

private theorem oneWindow_coeff_sq_eq_rectFourierCoeff_sq {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) (nm : PhaseIntIndex d) :
    ‖@inner ℂ _ _ f
        (timeFreqShiftL2
          (lambdaOfInt hq nm.1)
          (muOfInt hq nm.2)
          (g.toLp 2 MeasureTheory.volume))‖ ^ 2 =
      ‖rectFourierCoeff (oneWindowKernel hq hd g f) nm‖ ^ 2 := by
  rw [← inner_zakL2_eq_frame_coefficient hq hd f g nm.1 nm.2,
    oneWindow_rectFourierCoeff_eq_conj_inner hq hd g f nm, norm_star]

private theorem oneWindow_coeff_sq_summable {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) :
    Summable fun nm : PhaseIntIndex d =>
      ‖@inner ℂ _ _ f
        (timeFreqShiftL2
          (lambdaOfInt hq nm.1)
          (muOfInt hq nm.2)
          (g.toLp 2 MeasureTheory.volume))‖ ^ 2 := by
  have hparseval := hasSum_sq_rectFourierCoeff (oneWindowKernel hq hd g f)
  refine hparseval.summable.congr ?_
  intro nm
  exact (oneWindow_coeff_sq_eq_rectFourierCoeff_sq hq hd g f nm).symm

private theorem oneWindow_coeff_sq_sum_eq_kernel_integral {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) :
    ∑' nm : PhaseIntIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (lambdaOfInt hq nm.1) (muOfInt hq nm.2)
            (g.toLp 2 MeasureTheory.volume))‖ ^ 2
      = ∫ z : PhaseTorus d, ‖((oneWindowKernel hq hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
          ∂ phaseTorusMeasure d := by
  have hparseval := hasSum_sq_rectFourierCoeff (oneWindowKernel hq hd g f)
  calc
    ∑' nm : PhaseIntIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (lambdaOfInt hq nm.1) (muOfInt hq nm.2)
            (g.toLp 2 MeasureTheory.volume))‖ ^ 2
      = ∑' nm : PhaseIntIndex d, ‖rectFourierCoeff (oneWindowKernel hq hd g f) nm‖ ^ 2 := by
          refine tsum_congr fun nm => ?_
          exact oneWindow_coeff_sq_eq_rectFourierCoeff_sq hq hd g f nm
    _ = ∫ z : PhaseTorus d, ‖((oneWindowKernel hq hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
          ∂ phaseTorusMeasure d := hparseval.tsum_eq

private theorem oneWindowKernel_norm_sq_ae_eq {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) :
    ∀ᵐ z ∂ phaseTorusMeasure d,
      ‖((oneWindowKernel hq hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 =
        ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
          zakNormSqRaw hq g (phaseRep hq z) := by
  filter_upwards [oneWindowKernel_ae_eq hq hd g f] with z hzK
  rw [hzK, norm_mul]
  simp [zakNormSqRaw, zakTorus, pow_two, mul_assoc, mul_left_comm, mul_comm]

private theorem oneWindow_coeff_sq_sum_eq_energy_integral {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) :
    ∑' nm : PhaseIntIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (lambdaOfInt hq nm.1) (muOfInt hq nm.2)
            (g.toLp 2 MeasureTheory.volume))‖ ^ 2
      = ∫ z : PhaseTorus d,
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            zakNormSqRaw hq g (phaseRep hq z) ∂ phaseTorusMeasure d := by
  calc
    ∑' nm : PhaseIntIndex d,
        ‖@inner ℂ _ _ f
          (timeFreqShiftL2 (lambdaOfInt hq nm.1) (muOfInt hq nm.2)
            (g.toLp 2 MeasureTheory.volume))‖ ^ 2
      = ∫ z : PhaseTorus d, ‖((oneWindowKernel hq hd g f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
          ∂ phaseTorusMeasure d := oneWindow_coeff_sq_sum_eq_kernel_integral hq hd g f
    _ = ∫ z : PhaseTorus d,
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            zakNormSqRaw hq g (phaseRep hq z) ∂ phaseTorusMeasure d := by
          apply MeasureTheory.integral_congr_ae
          exact oneWindowKernel_norm_sq_ae_eq hq hd g f

/-! ### Public theorem block B: coefficient identity -/

/--
Coefficient identity for the critical family.

For `f : SignalSpace d`, the squared coefficient sum of `criticalFamilySchwartz hq g`
equals the integral over the phase torus of
`‖zakL2 hq f z‖^2 * shiftedWindowEnergyTorus hq g z`.

Proof plan (per blueprint Public theorem block B):
- Rewrite the critical-family coefficients through `inner_zakL2_eq_frame_coefficient`.
- Apply torus Parseval in the rectangular indexing language
  (`hasSum_sq_rectFourierCoeff`).
- Sum over `r : Fin q` (using the private one-window lemma
  `oneWindow_coeff_sq_sum_eq_energy_integral`).

Risk: convention-sensitive (rectCharacter inner-product conjugate flip vs. Zak's
exponential sign). This is the most convention-sensitive analytic theorem.
-/
theorem critical_coeff_sq_sum_eq_energy_integral {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) (f : SignalSpace d) :
    ∑' (i : criticalIndex d q),
        ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g i)‖ ^ 2
      = ∫ z : PhaseTorus d,
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
            * shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
  classical
  let e : Fin q × PhaseIntIndex d ≃ criticalIndex d q :=
    { toFun := fun p => (p.1, p.2.1, p.2.2)
      invFun := fun i => (i.1, (i.2.1, i.2.2))
      left_inv := by
        intro p
        cases p
        rfl
      right_inv := by
        intro i
        cases i
        rfl }
  let coeffPair : Fin q × PhaseIntIndex d → ℝ := fun p =>
    ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g (e p))‖ ^ 2
  have hleft :
      ∑' (i : criticalIndex d q), ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g i)‖ ^ 2 =
        ∑' p : Fin q × PhaseIntIndex d, coeffPair p := by
    symm
    unfold coeffPair
    exact e.tsum_eq fun i : criticalIndex d q =>
      ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g i)‖ ^ 2
  have hrow :
      ∀ r : Fin q, Summable fun nm : PhaseIntIndex d => coeffPair (r, nm) := by
    intro r
    simpa [coeffPair, e, criticalFamilySchwartz, criticalFamily, shiftedWindowSignal,
      shiftedWindowSchwartz, translateSchwartz_toLp] using
      oneWindow_coeff_sq_summable hq hd (shiftedWindowSchwartz g r) f
  have houter :
      Summable fun r : Fin q => ∑' nm : PhaseIntIndex d, coeffPair (r, nm) := by
    refine summable_of_ne_finset_zero (s := Finset.univ) ?_
    intro r hr
    exact (hr (Finset.mem_univ r)).elim
  let coeffSigmaNN : Sigma (fun _ : Fin q => PhaseIntIndex d) → NNReal := fun s =>
    ⟨coeffPair (s.1, s.2), by positivity⟩
  let coeffPairNN : Fin q × PhaseIntIndex d → NNReal := fun p => ⟨coeffPair p, by positivity⟩
  have hrowNN : ∀ r : Fin q, Summable fun nm : PhaseIntIndex d => coeffSigmaNN ⟨r, nm⟩ := by
    intro r
    exact NNReal.summable_coe.mp <| by
      simpa [coeffSigmaNN, coeffPairNN] using hrow r
  have houterNN :
      Summable fun r : Fin q => ∑' nm : PhaseIntIndex d, coeffSigmaNN ⟨r, nm⟩ := by
    have houterReal :
        Summable fun r : Fin q =>
          ((∑' nm : PhaseIntIndex d, coeffSigmaNN ⟨r, nm⟩ : NNReal) : ℝ) := by
      simpa [coeffSigmaNN, coeffPairNN, NNReal.coe_tsum] using houter
    exact NNReal.summable_coe.mp houterReal
  have htotalNN : Summable coeffSigmaNN := by
    exact (NNReal.summable_sigma).2 ⟨hrowNN, houterNN⟩
  have htotalPairNN : Summable coeffPairNN := by
    let es : Sigma (fun _ : Fin q => PhaseIntIndex d) ≃ Fin q × PhaseIntIndex d :=
      Equiv.sigmaEquivProd (Fin q) (PhaseIntIndex d)
    have hsigmaProd :
        Summable fun s : Sigma (fun _ : Fin q => PhaseIntIndex d) => coeffPairNN (es s) := by
      simpa [coeffSigmaNN, coeffPairNN, es] using htotalNN
    exact (es.summable_iff).1 hsigmaProd
  have htotal : Summable coeffPair := by
    simpa [coeffPairNN] using (NNReal.summable_coe.mpr htotalPairNN)
  have hprod :
      ∑' p : Fin q × PhaseIntIndex d, coeffPair p =
        ∑' r : Fin q, ∑' nm : PhaseIntIndex d, coeffPair (r, nm) := by
    simpa using (Summable.tsum_prod' htotal hrow)
  have hrowIntegral :
      ∀ r : Fin q,
        ∑' nm : PhaseIntIndex d, coeffPair (r, nm) =
          ∫ z : PhaseTorus d,
            ‖((oneWindowKernel hq hd (shiftedWindowSchwartz g r) f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d := by
    intro r
    simpa [coeffPair, e, criticalFamilySchwartz, criticalFamily, shiftedWindowSignal,
      shiftedWindowSchwartz, translateSchwartz_toLp] using
      oneWindow_coeff_sq_sum_eq_kernel_integral hq hd (shiftedWindowSchwartz g r) f
  have hkernelInt :
      ∀ r : Fin q,
        MeasureTheory.Integrable
          (fun z : PhaseTorus d =>
            ‖((oneWindowKernel hq hd (shiftedWindowSchwartz g r) f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2)
          (phaseTorusMeasure d) := by
    intro r
    simpa using
      (MeasureTheory.Lp.memLp
        (oneWindowKernel hq hd (shiftedWindowSchwartz g r) f)).integrable_norm_pow'
  let lhsTerm := fun r : Fin q => fun z : PhaseTorus d =>
    ‖((oneWindowKernel hq hd (shiftedWindowSchwartz g r) f : ZakCodomain d) :
        PhaseTorus d → ℂ) z‖ ^ 2
  let rhsTerm := fun r : Fin q => fun z : PhaseTorus d =>
    ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
      zakNormSqRaw hq (shiftedWindowSchwartz g r) (phaseRep hq z)
  have hterm :
      ∀ r : Fin q, ∀ᵐ z ∂ phaseTorusMeasure d, lhsTerm r z = rhsTerm r z := by
    intro r
    simpa [lhsTerm, rhsTerm] using
      oneWindowKernel_norm_sq_ae_eq hq hd (shiftedWindowSchwartz g r) f
  have hsumKernelAe :
      ∀ᵐ z ∂ phaseTorusMeasure d,
        ∑ r : Fin q, lhsTerm r z =
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            shiftedWindowEnergyTorus hq g z := by
    have hsum :
        ∀ᵐ z ∂ phaseTorusMeasure d, ∑ r : Fin q, lhsTerm r z = ∑ r : Fin q, rhsTerm r z := by
      classical
      let s : Finset (Fin q) := Finset.univ
      change ∀ᵐ z ∂ phaseTorusMeasure d, ∑ r ∈ s, lhsTerm r z = ∑ r ∈ s, rhsTerm r z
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
      ∑ r : Fin q, lhsTerm r z = ∑ r : Fin q, rhsTerm r z := hz
      _ = ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            shiftedWindowEnergyTorus hq g z := by
        symm
        simpa [rhsTerm, shiftedWindowEnergyTorus, shiftedWindowEnergyRaw] using
          (Finset.mul_sum Finset.univ
            (fun r : Fin q => zakNormSqRaw hq (shiftedWindowSchwartz g r) (phaseRep hq z))
            (‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2))
  calc
    ∑' (i : criticalIndex d q), ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g i)‖ ^ 2
      = ∑' p : Fin q × PhaseIntIndex d, coeffPair p := hleft
    _ = ∑' r : Fin q, ∑' nm : PhaseIntIndex d, coeffPair (r, nm) := hprod
    _ = ∑ r : Fin q, ∑' nm : PhaseIntIndex d, coeffPair (r, nm) := by
          rw [tsum_fintype]
    _ = ∑ r : Fin q,
          ∫ z : PhaseTorus d,
            ‖((oneWindowKernel hq hd (shiftedWindowSchwartz g r) f : ZakCodomain d) :
              PhaseTorus d → ℂ) z‖ ^ 2 ∂ phaseTorusMeasure d := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          exact hrowIntegral r
    _ = ∫ z : PhaseTorus d, ∑ r : Fin q, lhsTerm r z ∂ phaseTorusMeasure d := by
          symm
          simpa [lhsTerm] using MeasureTheory.integral_finset_sum Finset.univ
            (fun r _ => hkernelInt r)
    _ = ∫ z : PhaseTorus d,
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            shiftedWindowEnergyTorus hq g z
            ∂ phaseTorusMeasure d := by
          apply MeasureTheory.integral_congr_ae
          exact hsumKernelAe

private theorem critical_frameBounds_setIntegral_lower {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) {s : Set (PhaseTorus d)} (hs : MeasurableSet s)
    (hμs : phaseTorusMeasure d s ≠ ⊤) {A B : ℝ}
    (h : HasFrameBounds (criticalFamilySchwartz hq g) A B) :
    A * (phaseTorusMeasure d).real s ≤
      ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
  rcases h with ⟨_hA, _hAB, hframe⟩
  let ind : ZakCodomain d := indicatorConstLp 2 hs hμs (1 : ℂ)
  let f0 : SignalSpace d := (zakL2 hq hd).symm ind
  have hcoeff := critical_coeff_sq_sum_eq_energy_integral hq hd g f0
  have hframe0 := hframe f0
  have hnorm : ‖f0‖ ^ 2 = (phaseTorusMeasure d).real s := by
    dsimp [f0, ind]
    calc
      ‖((zakL2 hq hd).symm (indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d))‖ ^ 2 =
          ‖(indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d)‖ ^ 2 := by
            rw [← (zakL2 hq hd).symm.norm_map]
      _ = (phaseTorusMeasure d).real s := by
            have hsq :
                (((‖(indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d)‖ ^ 2 : ℝ) : ℂ)) =
                  (((phaseTorusMeasure d).real s : ℝ) : ℂ) := by
              simpa [inner_self_eq_norm_sq_to_K, Set.inter_self] using
                (MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
                  (μ := phaseTorusMeasure d) hs hs hμs hμs)
            exact_mod_cast hsq
  have hind :
      ∫ z : PhaseTorus d,
        ‖((zakL2 hq hd ((zakL2 hq hd).symm (indicatorConstLp 2 hs hμs (1 : ℂ))) :
            ZakCodomain d) :
            PhaseTorus d → ℂ) z‖ ^ 2 * shiftedWindowEnergyTorus hq g z
          ∂ phaseTorusMeasure d
        = ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
    rw [(zakL2 hq hd).apply_symm_apply]
    calc
      ∫ z : PhaseTorus d,
          ‖((indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d
        = ∫ z : PhaseTorus d,
            s.indicator (shiftedWindowEnergyTorus hq g) z ∂ phaseTorusMeasure d := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards
              [@indicatorConstLp_coeFn _ _ _ 2 (phaseTorusMeasure d) _ s hs hμs (1 : ℂ)]
              with z hz
            by_cases hzs : z ∈ s
            · simp [hz, hzs]
            · simp [hz, hzs]
      _ = ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
            exact MeasureTheory.integral_indicator hs
  have hlow := hframe0.1
  rw [hcoeff, hind, hnorm] at hlow
  exact hlow

private theorem critical_frameBounds_setIntegral_upper {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (g : SchwartzMap (RealCoord d) ℂ) {s : Set (PhaseTorus d)} (hs : MeasurableSet s)
    (hμs : phaseTorusMeasure d s ≠ ⊤) {A B : ℝ}
    (h : HasFrameBounds (criticalFamilySchwartz hq g) A B) :
    ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d ≤
      B * (phaseTorusMeasure d).real s := by
  rcases h with ⟨_hA, _hAB, hframe⟩
  let ind : ZakCodomain d := indicatorConstLp 2 hs hμs (1 : ℂ)
  let f0 : SignalSpace d := (zakL2 hq hd).symm ind
  have hcoeff := critical_coeff_sq_sum_eq_energy_integral hq hd g f0
  have hframe0 := hframe f0
  have hnorm : ‖f0‖ ^ 2 = (phaseTorusMeasure d).real s := by
    dsimp [f0, ind]
    calc
      ‖((zakL2 hq hd).symm (indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d))‖ ^ 2 =
          ‖(indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d)‖ ^ 2 := by
            rw [← (zakL2 hq hd).symm.norm_map]
      _ = (phaseTorusMeasure d).real s := by
            have hsq :
                (((‖(indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d)‖ ^ 2 : ℝ) : ℂ)) =
                  (((phaseTorusMeasure d).real s : ℝ) : ℂ) := by
              simpa [inner_self_eq_norm_sq_to_K, Set.inter_self] using
                (MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
                  (μ := phaseTorusMeasure d) hs hs hμs hμs)
            exact_mod_cast hsq
  have hind :
      ∫ z : PhaseTorus d,
        ‖((zakL2 hq hd ((zakL2 hq hd).symm (indicatorConstLp 2 hs hμs (1 : ℂ))) :
            ZakCodomain d) :
            PhaseTorus d → ℂ) z‖ ^ 2 * shiftedWindowEnergyTorus hq g z
          ∂ phaseTorusMeasure d
        = ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
    rw [(zakL2 hq hd).apply_symm_apply]
    calc
      ∫ z : PhaseTorus d,
          ‖((indicatorConstLp 2 hs hμs (1 : ℂ) : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d
        = ∫ z : PhaseTorus d,
            s.indicator (shiftedWindowEnergyTorus hq g) z ∂ phaseTorusMeasure d := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards
              [@indicatorConstLp_coeFn _ _ _ 2 (phaseTorusMeasure d) _ s hs hμs (1 : ℂ)]
              with z hz
            by_cases hzs : z ∈ s
            · simp [hz, hzs]
            · simp [hz, hzs]
      _ = ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
            exact MeasureTheory.integral_indicator hs
  have hupp := hframe0.2
  rw [hcoeff, hind, hnorm] at hupp
  exact hupp

/-! ### Public theorem block C: critical frame criterion -/

theorem critical_hasFrameBounds_iff_ae_shiftedWindowEnergy_bounds
    {d q : ℕ} (hq : 0 < q) (hd : 0 < d) (g : SchwartzMap (RealCoord d) ℂ) (A B : ℝ) :
    HasFrameBounds (criticalFamilySchwartz hq g) A B ↔
      (0 < A ∧ A ≤ B ∧
        ∀ᵐ z ∂ phaseTorusMeasure d,
          A ≤ shiftedWindowEnergyTorus hq g z ∧ shiftedWindowEnergyTorus hq g z ≤ B) := by
  constructor
  · intro hFrame
    rcases hFrame with ⟨hA, hAB, hframe⟩
    have hFrame' : HasFrameBounds (criticalFamilySchwartz hq g) A B := ⟨hA, hAB, hframe⟩
    refine ⟨hA, hAB, ?_⟩
    have hEInt := shiftedWindowEnergyTorus_integrable hq hd g
    have hAae :
        ∀ᵐ z ∂ phaseTorusMeasure d, A ≤ shiftedWindowEnergyTorus hq g z := by
      refine
        MeasureTheory.ae_le_of_forall_setIntegral_le (MeasureTheory.integrable_const A) hEInt ?_
      intro s hs hμs
      calc
        ∫ z in s, A ∂ phaseTorusMeasure d = A * (phaseTorusMeasure d).real s := by
          rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
            smul_eq_mul, mul_comm]
        _ ≤ ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d :=
          critical_frameBounds_setIntegral_lower hq hd g hs hμs.ne hFrame'
    have hBae :
        ∀ᵐ z ∂ phaseTorusMeasure d, shiftedWindowEnergyTorus hq g z ≤ B := by
      refine
        MeasureTheory.ae_le_of_forall_setIntegral_le hEInt (MeasureTheory.integrable_const B) ?_
      intro s hs hμs
      calc
        ∫ z in s, shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d
          ≤ B * (phaseTorusMeasure d).real s :=
            critical_frameBounds_setIntegral_upper hq hd g hs hμs.ne hFrame'
        _ = ∫ z in s, B ∂ phaseTorusMeasure d := by
          rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
            smul_eq_mul, mul_comm]
    exact hAae.and hBae
  · rintro ⟨hA, hAB, hAE⟩
    refine ⟨hA, hAB, ?_⟩
    intro f
    have hsqInt := zakL2_norm_sq_integral_eq_norm_sq hq hd f
    have hnormInt :
        Integrable fun z : PhaseTorus d =>
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 := by
      simpa [phaseTorusMeasure] using (MeasureTheory.Lp.memLp (zakL2 hq hd f)).integrable_norm_pow'
    obtain ⟨C, hC⟩ := exists_shiftedWindowEnergyTorus_bound hq g
    have hEmeas :
        AEStronglyMeasurable (shiftedWindowEnergyTorus hq g) (phaseTorusMeasure d) :=
      shiftedWindowEnergyTorus_aestronglyMeasurable hq hd g
    have hEbound : ∀ᵐ z ∂ phaseTorusMeasure d, ‖shiftedWindowEnergyTorus hq g z‖ ≤ C := by
      filter_upwards with z
      have hz := hC z
      have hnonneg : 0 ≤ shiftedWindowEnergyTorus hq g z :=
        shiftedWindowEnergyTorus_nonneg hq g z
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hz
    have hprodInt :
        Integrable fun z : PhaseTorus d =>
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
            shiftedWindowEnergyTorus hq g z := by
      exact hnormInt.mul_bdd hEmeas hEbound
    have hlowAE :
        ∀ᵐ z ∂ phaseTorusMeasure d,
          A * ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 ≤
            ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
              shiftedWindowEnergyTorus hq g z := by
      filter_upwards [hAE] with z hz
      have hnonneg :
          0 ≤ ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 := by
        positivity
      simpa [mul_comm A] using mul_le_mul_of_nonneg_left hz.1 hnonneg
    have huppAE :
        ∀ᵐ z ∂ phaseTorusMeasure d,
          ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
              shiftedWindowEnergyTorus hq g z ≤
            B * ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 := by
      filter_upwards [hAE] with z hz
      have hnonneg :
          0 ≤ ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 := by
        positivity
      simpa [mul_comm B] using mul_le_mul_of_nonneg_left hz.2 hnonneg
    constructor
    · calc
        A * ‖f‖ ^ 2 =
            A * ∫ z : PhaseTorus d,
              ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
                ∂ phaseTorusMeasure d := by
                rw [hsqInt]
        _ = ∫ z : PhaseTorus d,
              A * ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
                ∂ phaseTorusMeasure d := by
                rw [MeasureTheory.integral_const_mul]
        _ ≤ ∫ z : PhaseTorus d,
              ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
                shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d := by
                exact MeasureTheory.integral_mono_ae (hnormInt.const_mul A) hprodInt hlowAE
        _ = ∑' i : criticalIndex d q, ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g i)‖ ^ 2 := by
                symm
                exact critical_coeff_sq_sum_eq_energy_integral hq hd g f
    · calc
        ∑' i : criticalIndex d q, ‖@inner ℂ _ _ f (criticalFamilySchwartz hq g i)‖ ^ 2
          = ∫ z : PhaseTorus d,
              ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2 *
                shiftedWindowEnergyTorus hq g z ∂ phaseTorusMeasure d :=
              critical_coeff_sq_sum_eq_energy_integral hq hd g f
        _ ≤ ∫ z : PhaseTorus d,
              B * ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
                ∂ phaseTorusMeasure d := by
                exact MeasureTheory.integral_mono_ae hprodInt (hnormInt.const_mul B) huppAE
        _ = B * ∫ z : PhaseTorus d,
              ‖((zakL2 hq hd f : ZakCodomain d) : PhaseTorus d → ℂ) z‖ ^ 2
                ∂ phaseTorusMeasure d := by
                rw [MeasureTheory.integral_const_mul]
        _ = B * ‖f‖ ^ 2 := by
                rw [hsqInt]

/-! ### Public theorem block D: raw continuity and positivity -/

theorem shiftedWindowEnergyRaw_pos_everywhere_of_critical_frameBounds
    {d q : ℕ} (hq : 0 < q) (hd : 0 < d) {g : SchwartzMap (RealCoord d) ℂ} {A B : ℝ}
    (h : HasFrameBounds (criticalFamilySchwartz hq g) A B) :
    ∀ p : PhaseSpace d, A ≤ shiftedWindowEnergyRaw hq g p := by
  /-
  This is the corrected theorem surface from the blueprint: the AE lower bound
  lives on the torus representative `shiftedWindowEnergyTorus`, while the
  everywhere conclusion is stated for the genuinely continuous raw energy on
  Euclidean phase space.
  -/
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
          Q hq =
            Set.pi Set.univ fun i : Fin d =>
              if (i : ℕ) + 1 = d then Set.Ico (0 : ℝ) (q : ℝ) else Set.Ico (0 : ℝ) 1 := by
        ext x
        constructor
        · intro hx i _
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Q, Set.pi, hi] using hx i
          · simpa [Q, Set.pi, hi] using hx i
        · intro hx i
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Q, hi] using hx i (by simp)
          · simpa [Q, hi] using hx i (by simp)
      rw [hEq, interior_pi_set Set.finite_univ, closure_pi_set]
      intro i _
      by_cases hi : (i : ℕ) + 1 = d
      · have hxi : p.1 i ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
          simpa [hi] using hx i
        simpa [hi] using (Ico_subset_closure_interior (0 : ℝ) (q : ℝ)) hxi
      · have hxi : p.1 i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
          simpa [hi] using hx i
        simpa [hi] using (Ico_subset_closure_interior (0 : ℝ) (1 : ℝ)) hxi
    have hω' : p.2 ∈ closure (interior (Qdual hq : Set (RealCoord d))) := by
      have hEq :
          Qdual hq =
            Set.pi Set.univ fun i : Fin d =>
              if (i : ℕ) + 1 = d then Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) else Set.Ico (0 : ℝ) 1 := by
        ext x
        constructor
        · intro hx i _
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Qdual, Set.pi, hi] using hx i
          · simpa [Qdual, Set.pi, hi] using hx i
        · intro hx i
          by_cases hi : (i : ℕ) + 1 = d
          · simpa [Qdual, hi] using hx i (by simp)
          · simpa [Qdual, hi] using hx i (by simp)
      rw [hEq, interior_pi_set Set.finite_univ, closure_pi_set]
      intro i _
      by_cases hi : (i : ℕ) + 1 = d
      · have hωi : p.2 i ∈ Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) := by
          simpa [hi] using hω i
        simpa [hi] using (Ico_subset_closure_interior (0 : ℝ) ((q : ℝ)⁻¹)) hωi
      · have hωi : p.2 i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
          simpa [hi] using hω i
        simpa [hi] using (Ico_subset_closure_interior (0 : ℝ) (1 : ℝ)) hωi
    simpa [interior_prod_eq, closure_prod_eq] using ⟨hx', hω'⟩
  have hrect_box :
      Q hq ×ˢ Qdual hq ⊆ phaseCoordBox d q ×ˢ phaseCoordBox d q := by
    intro p hp
    rcases hp with ⟨hx, hω⟩
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast hq
    have hq_one : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.succ_le_of_lt hq
    have hq_inv : ((q : ℝ)⁻¹) ≤ q := by
      have hq_inv_one : ((q : ℝ)⁻¹) ≤ 1 := by
        simpa [one_div] using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hq_one
      exact le_trans hq_inv_one hq_one
    refine ⟨?_, ?_⟩
    · intro i _
      by_cases hi : (i : ℕ) + 1 = d
      · have hi_mem : p.1 i ∈ Set.Ico (0 : ℝ) q := by
          simpa [Q, hi] using hx i
        rcases hi_mem with ⟨h0, hq'⟩
        exact ⟨h0, hq'.le⟩
      · have hi_mem : p.1 i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [Q, hi] using hx i
        rcases hi_mem with ⟨h0, h1⟩
        exact ⟨h0, le_trans h1.le hq_one⟩
    · intro i _
      by_cases hi : (i : ℕ) + 1 = d
      · have hi_mem : p.2 i ∈ Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) := by
          simpa [Qdual, hi] using hω i
        rcases hi_mem with ⟨h0, hq'⟩
        exact ⟨h0, le_trans hq'.le hq_inv⟩
      · have hi_mem : p.2 i ∈ Set.Ico (0 : ℝ) 1 := by
          simpa [Qdual, hi] using hω i
        rcases hi_mem with ⟨h0, h1⟩
        exact ⟨h0, le_trans h1.le hq_one⟩
  rcases (critical_hasFrameBounds_iff_ae_shiftedWindowEnergy_bounds hq hd g A B).mp h with
    ⟨_hA, _hAB, hAE⟩
  let defectTorus : PhaseTorus d → ℝ := fun z => max (A - shiftedWindowEnergyTorus hq g z) 0
  have hdefectTorusInt : Integrable defectTorus (phaseTorusMeasure d) := by
    have hmeas : AEStronglyMeasurable defectTorus (phaseTorusMeasure d) := by
      let φ : ℝ → ℝ := fun t => max (A - t) 0
      have hφ : Continuous φ := by
        continuity
      exact hφ.comp_aestronglyMeasurable (shiftedWindowEnergyTorus_aestronglyMeasurable hq hd g)
    obtain ⟨C, hC⟩ := exists_shiftedWindowEnergyTorus_bound hq g
    have hbound : ∀ᵐ z ∂ phaseTorusMeasure d, |defectTorus z| ≤ (|A| + C) := by
      filter_upwards with z
      have hz : shiftedWindowEnergyTorus hq g z ≤ C := hC z
      have hnonneg : 0 ≤ shiftedWindowEnergyTorus hq g z :=
        shiftedWindowEnergyTorus_nonneg hq g z
      dsimp [defectTorus]
      have hmax_nonneg : 0 ≤ max (A - shiftedWindowEnergyTorus hq g z) 0 := le_max_right _ _
      have hmax_le_abs :
          max (A - shiftedWindowEnergyTorus hq g z) 0 ≤
            |A - shiftedWindowEnergyTorus hq g z| := by
        refine max_le ?_ ?_
        · exact le_abs_self _
        · exact abs_nonneg _
      have hsub : |A - shiftedWindowEnergyTorus hq g z| ≤ |A| + C := by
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
    simp [hz.1]
  let defectRaw : PhaseSpace d → ℝ := fun p => max (A - shiftedWindowEnergyRaw hq g p) 0
  have hrectAeZero : defectRaw =ᵐ[MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)] 0 := by
    have hrectIntZero : ∫ p in (Q hq ×ˢ Qdual hq), defectRaw p = 0 := by
      have hdefectTorusIntVol : Integrable defectTorus := by
        simpa [phaseTorusMeasure] using hdefectTorusInt
      have hmp := phaseToTorus_measurePreserving hq defectTorus hdefectTorusIntVol
      have hzeroTorus : ∫ z : PhaseTorus d, defectTorus z ∂ phaseTorusMeasure d = 0 := by
        rw [MeasureTheory.integral_congr_ae hdefectTorusAeZero]
        simp
      calc
        ∫ p in (Q hq ×ˢ Qdual hq), defectRaw p
            = ∫ p in (Q hq ×ˢ Qdual hq), defectTorus (phaseToTorus hq p) := by
                apply MeasureTheory.integral_congr_ae
                filter_upwards [MeasureTheory.self_mem_ae_restrict hrect_meas] with p hp
                simp [defectTorus, defectRaw, shiftedWindowEnergyTorus_comp_phaseToTorus]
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
      exact (continuous_const.sub (shiftedWindowEnergyRaw_continuous hq g)).max continuous_const
    have hcompactBox :
        IsCompact (phaseCoordBox d q ×ˢ phaseCoordBox d q : Set (PhaseSpace d)) := by
      exact (phaseCoordBox_isCompact (d := d) (q := q)).prod
        (phaseCoordBox_isCompact (d := d) (q := q))
    have hrect_lt_top :
        MeasureTheory.volume (Q hq ×ˢ Qdual hq : Set (PhaseSpace d)) < ⊤ := by
      exact lt_of_le_of_lt (MeasureTheory.measure_mono hrect_box) hcompactBox.measure_lt_top
    letI :
        IsFiniteMeasure
          (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq : Set (PhaseSpace d))) :=
      ⟨by simpa using hrect_lt_top⟩
    have hboxBound :
        ∃ C, ∀ p ∈ (phaseCoordBox d q ×ˢ phaseCoordBox d q : Set (PhaseSpace d)),
          |defectRaw p| ≤ C := by
      obtain ⟨C, hC⟩ := hcompactBox.exists_bound_of_continuousOn
        (f := defectRaw) hdefectRawCont.continuousOn
      exact ⟨C, hC⟩
    obtain ⟨C, hC⟩ := hboxBound
    have hdefectRawMeas :
        AEStronglyMeasurable defectRaw (MeasureTheory.volume.restrict (Q hq ×ˢ Qdual hq)) := by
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
    exact (continuous_const.sub (shiftedWindowEnergyRaw_continuous hq g)).max continuous_const
  intro p
  let p0 : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  have hp0_mem : p0 ∈ Q hq ×ˢ Qdual hq := phaseRep_mem_fundamentalRectangle hq (phaseToTorus hq p)
  have hdefectEq :
      Set.EqOn defectRaw 0 (Q hq ×ˢ Qdual hq : Set (PhaseSpace d)) := by
    exact MeasureTheory.Measure.eqOn_of_ae_eq hrectAeZero
      hdefectRawCont.continuousOn continuousOn_const
      hrect_closure
  have hp0zero : defectRaw p0 = 0 := hdefectEq hp0_mem
  have hp0ge : A ≤ shiftedWindowEnergyRaw hq g p0 := by
    by_contra hp0lt
    have hlt : shiftedWindowEnergyRaw hq g p0 < A := lt_of_not_ge hp0lt
    have hpos : 0 < defectRaw p0 := by
      dsimp [defectRaw]
      simp [hlt.le, sub_pos.mpr hlt]
    linarith
  have hpEq : shiftedWindowEnergyRaw hq g p0 = shiftedWindowEnergyRaw hq g p := by
    simpa [p0, shiftedWindowEnergyTorus] using (shiftedWindowEnergyTorus_comp_phaseToTorus hq g p)
  rw [hpEq] at hp0ge
  exact hp0ge

theorem shiftedWindowEnergyRaw_pos_everywhere_of_lambdaQ_frameBounds
    {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) {g : SchwartzMap (RealCoord d) ℂ}
    (hFrame : IsFrame (lambdaQFamilySchwartz hq g)) :
    ∀ p : PhaseSpace d, 0 < shiftedWindowEnergyRaw hq g p := by
  have hd : 0 < d := lt_of_lt_of_le hq hqd
  have hFrameEquiv :
      IsFrame (lambdaQFamily hq (g.toLp 2 MeasureTheory.volume)) ↔
        IsFrame (criticalFamily hq (g.toLp 2 MeasureTheory.volume)) :=
    lambdaQ_isFrame_iff_critical_isFrame (d := d) (q := q) hq hd (g.toLp 2 MeasureTheory.volume)
  have hCritical :
      IsFrame (criticalFamilySchwartz hq g) := by
    simpa [criticalFamilySchwartz, lambdaQFamilySchwartz] using
      hFrameEquiv.mp hFrame
  rcases hCritical with ⟨A, B, hAB⟩
  have hA : 0 < A := hAB.1
  intro p
  exact hA.trans_le (shiftedWindowEnergyRaw_pos_everywhere_of_critical_frameBounds hq hd hAB p)

end

end Project
end SchwartzGaborFrames
