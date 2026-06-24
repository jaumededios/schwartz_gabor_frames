/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.ZakTransformBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Common/ZakTransformL2

Unitary `L²` extension of the Schwartz-level Zak transform.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex MeasureTheory
open MeasureTheory Filter

/-! ### Definition block A: `L²` Zak transform -/

abbrev ZakCodomain (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d)

/-! ### Private helper block: measurable representative and Schwartz forward map -/

theorem phaseRep_measurable {d q : ℕ} (hq : 0 < q) :
    Measurable (phaseRep (d := d) hq) := by
  classical
  unfold phaseRep
  have htime : Measurable (fun z : PhaseTorus d =>
      fun i : Fin d =>
        if hlast : (i : ℕ) + 1 = d then
          (q : ℝ) * (((AddCircle.measurableEquivIco (1 : ℝ) 0)
            (z ⟨i, by have := i.isLt; omega⟩)).1 : ℝ)
        else
          (((AddCircle.measurableEquivIco (1 : ℝ) 0)
            (z ⟨i, by have := i.isLt; omega⟩)).1 : ℝ)) :=
    measurable_pi_lambda _ <| fun i => by
      by_cases hlast : (i : ℕ) + 1 = d
      · let k : PhaseTorusIndex d := ⟨i, by have := i.isLt; omega⟩
        have hrep : Measurable (fun z : PhaseTorus d =>
            (((AddCircle.measurableEquivIco (1 : ℝ) 0) (z k)).1 : ℝ)) := by
          exact measurable_subtype_coe.comp
            ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
              (measurable_pi_apply k))
        simpa [k, hlast] using (measurable_const.mul hrep)
      · let k : PhaseTorusIndex d := ⟨i, by have := i.isLt; omega⟩
        have hrep : Measurable (fun z : PhaseTorus d =>
            (((AddCircle.measurableEquivIco (1 : ℝ) 0) (z k)).1 : ℝ)) := by
          exact measurable_subtype_coe.comp
            ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
              (measurable_pi_apply k))
        simpa [k, hlast] using hrep
  have hfreq : Measurable (fun z : PhaseTorus d =>
      fun j : Fin d =>
        if hlast : (j : ℕ) + 1 = d then
          ((q : ℝ))⁻¹ * (((AddCircle.measurableEquivIco (1 : ℝ) 0)
            (z ⟨j + d, by have := j.isLt; omega⟩)).1 : ℝ)
        else
          (((AddCircle.measurableEquivIco (1 : ℝ) 0)
            (z ⟨j + d, by have := j.isLt; omega⟩)).1 : ℝ)) :=
    measurable_pi_lambda _ <| fun j => by
      by_cases hlast : (j : ℕ) + 1 = d
      · let k : PhaseTorusIndex d := ⟨j + d, by have := j.isLt; omega⟩
        have hrep : Measurable (fun z : PhaseTorus d =>
            (((AddCircle.measurableEquivIco (1 : ℝ) 0) (z k)).1 : ℝ)) := by
          exact measurable_subtype_coe.comp
            ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
              (measurable_pi_apply k))
        simpa [k, hlast] using (measurable_const.mul hrep)
      · let k : PhaseTorusIndex d := ⟨j + d, by have := j.isLt; omega⟩
        have hrep : Measurable (fun z : PhaseTorus d =>
            (((AddCircle.measurableEquivIco (1 : ℝ) 0) (z k)).1 : ℝ)) := by
          exact measurable_subtype_coe.comp
            ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
              (measurable_pi_apply k))
        simpa [k, hlast] using hrep
  exact htime.prodMk hfreq

private theorem dotProduct_measurable {α : Type} [MeasurableSpace α] {d : ℕ}
    {f g : α → RealCoord d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dotProduct (f a) (g a) := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private theorem lambdaOfInt_measurable {α : Type} [MeasurableSpace α] {d q : ℕ}
    (hq : 0 < q) {nfun : α → Fin d → ℤ} (hn : Measurable nfun) :
    Measurable fun a => lambdaOfInt hq (nfun a) := by
  unfold lambdaOfInt
  refine measurable_pi_lambda _ fun i => ?_
  have hint : Measurable fun a => ((nfun a i : ℤ) : ℝ) := by
    exact Int.cast_continuous.measurable.comp ((measurable_pi_apply i).comp hn)
  by_cases hi : (i : ℕ) + 1 = d
  · simpa [hi] using measurable_const.mul hint
  · simpa [hi] using hint

/-- The representative-dependent modulation factor on the Zak torus is a bounded measurable
`L∞` multiplier. For nonintegral frequencies this is not a continuous torus character; it is the
fundamental-rectangle representative needed for arbitrary real time-frequency shifts. -/
theorem modulationPhase_phaseRep_memLp_top {d q : ℕ} (hq : 0 < q) (ω : RealCoord d) :
    MeasureTheory.MemLp (fun z : PhaseTorus d => modulationPhase ω (phaseRep hq z).1)
      ⊤ (phaseTorusMeasure d) := by
  have hmeas :
      AEStronglyMeasurable
        (fun z : PhaseTorus d => modulationPhase ω (phaseRep hq z).1)
        (phaseTorusMeasure d) := by
    exact (modulationPhase_continuous ω).aestronglyMeasurable.comp_measurable
      (phaseRep_measurable hq).fst
  refine MeasureTheory.memLp_top_of_bound hmeas 1 ?_
  exact Filter.Eventually.of_forall fun z => by
    exact (norm_modulationPhase ω (phaseRep hq z).1).le

/-- `L∞` version of the representative-dependent modulation factor. -/
noncomputable def modulationPhasePhaseRepLp {d q : ℕ} (hq : 0 < q) (ω : RealCoord d) :
    MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
  (modulationPhase_phaseRep_memLp_top hq ω).toLp
    fun z : PhaseTorus d => modulationPhase ω (phaseRep hq z).1

theorem modulationPhasePhaseRepLp_ae_eq {d q : ℕ} (hq : 0 < q) (ω : RealCoord d) :
    ((modulationPhasePhaseRepLp hq ω :
        MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d)) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d => modulationPhase ω (phaseRep hq z).1 := by
  simpa [modulationPhasePhaseRepLp] using
    (MeasureTheory.MemLp.coeFn_toLp (modulationPhase_phaseRep_memLp_top hq ω))

/-- Pullback on `L²(PhaseTorus d)` by subtraction of a fixed torus point. -/
noncomputable def phaseTorusSubLI {d : ℕ} (c : PhaseTorus d) :
    ZakCodomain d →ₗᵢ[ℂ] ZakCodomain d :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
    (fun z : PhaseTorus d => z - c) (phaseTorus_sub_measurePreserving c)

theorem phaseTorusSubLI_ae_eq {d : ℕ} (c : PhaseTorus d) (F : ZakCodomain d) :
    ((phaseTorusSubLI c F : ZakCodomain d) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d] fun z => (F : PhaseTorus d → ℂ) (z - c) := by
  simpa [phaseTorusSubLI] using
    (MeasureTheory.Lp.coeFn_compMeasurePreserving F (phaseTorus_sub_measurePreserving c))

/-- The floor-valued Zak rewrapping phase produced when an arbitrary real-shifted point leaves
the standard fundamental rectangle. -/
noncomputable def zakRealShiftRewrapPhase {d : ℕ} (x ω : RealCoord d) :
    PhaseTorus d → ℂ :=
  fun z =>
    let hq : 0 < (1 : ℕ) := by norm_num
    let p : PhaseSpace d := ((phaseRep hq z).1 - x, (phaseRep hq z).2 - ω)
    Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (lambdaOfInt hq (phaseRepTimeShift hq p))
        (phaseRep hq (phaseToTorus hq p)).2 : ℂ))

theorem zakRealShiftRewrapPhase_measurable {d : ℕ} (x ω : RealCoord d) :
    Measurable (zakRealShiftRewrapPhase x ω) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let pfun : PhaseTorus d → PhaseSpace d :=
    fun z => ((phaseRep hq z).1 - x, (phaseRep hq z).2 - ω)
  have hp1 : Measurable fun z : PhaseTorus d => (phaseRep hq z).1 - x :=
    (phaseRep_measurable hq).fst.sub measurable_const
  have hp2 : Measurable fun z : PhaseTorus d => (phaseRep hq z).2 - ω :=
    (phaseRep_measurable hq).snd.sub measurable_const
  have hp : Measurable pfun := hp1.prodMk hp2
  have hn : Measurable fun z : PhaseTorus d => phaseRepTimeShift hq (pfun z) :=
    (phaseRepTimeShift_measurable hq).comp hp
  have hzrep : Measurable fun z : PhaseTorus d => phaseRep hq (phaseToTorus hq (pfun z)) :=
    (phaseRep_measurable hq).comp ((phaseToTorus_continuous hq).measurable.comp hp)
  have hLam : Measurable fun z : PhaseTorus d => lambdaOfInt hq (phaseRepTimeShift hq (pfun z)) :=
    lambdaOfInt_measurable hq hn
  have hdot : Measurable fun z : PhaseTorus d =>
      dotProduct (lambdaOfInt hq (phaseRepTimeShift hq (pfun z)))
        (phaseRep hq (phaseToTorus hq (pfun z))).2 :=
    dotProduct_measurable hLam hzrep.snd
  unfold zakRealShiftRewrapPhase
  change Measurable fun z : PhaseTorus d =>
    Complex.exp (2 * Real.pi * Complex.I *
      (dotProduct (lambdaOfInt hq (phaseRepTimeShift hq (pfun z)))
        (phaseRep hq (phaseToTorus hq (pfun z))).2 : ℂ))
  measurability

theorem norm_zakRealShiftRewrapPhase {d : ℕ} (x ω : RealCoord d) (z : PhaseTorus d) :
    ‖zakRealShiftRewrapPhase x ω z‖ = 1 := by
  unfold zakRealShiftRewrapPhase
  simp [Complex.norm_exp]

/-- Representative-level multiplier for the arbitrary real time-frequency shift formula on the
standard Zak torus. -/
noncomputable def zakRealShiftMultiplier {d : ℕ} (x ω : RealCoord d) :
    PhaseTorus d → ℂ :=
  fun z =>
    modulationPhase ω
      (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).1 *
      zakRealShiftRewrapPhase x ω z

theorem zakRealShiftMultiplier_measurable {d : ℕ} (x ω : RealCoord d) :
    Measurable (zakRealShiftMultiplier x ω) := by
  have hmod :
      Measurable fun z : PhaseTorus d =>
        modulationPhase ω
          (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z).1 :=
    (modulationPhase_continuous ω).measurable.comp
      (phaseRep_measurable (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)).fst
  simpa [zakRealShiftMultiplier] using hmod.mul (zakRealShiftRewrapPhase_measurable x ω)

theorem norm_zakRealShiftMultiplier {d : ℕ} (x ω : RealCoord d) (z : PhaseTorus d) :
    ‖zakRealShiftMultiplier x ω z‖ = 1 := by
  simp [zakRealShiftMultiplier, norm_zakRealShiftRewrapPhase]

theorem zakRealShiftMultiplier_memLp_top {d : ℕ} (x ω : RealCoord d) :
    MeasureTheory.MemLp (zakRealShiftMultiplier x ω) ⊤ (phaseTorusMeasure d) := by
  refine MeasureTheory.memLp_top_of_bound
    (zakRealShiftMultiplier_measurable x ω).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun z => by
    exact (norm_zakRealShiftMultiplier x ω z).le

/-- `L∞` version of the arbitrary real-shift Zak multiplier. -/
noncomputable def zakRealShiftMultiplierLp {d : ℕ} (x ω : RealCoord d) :
    MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
  (zakRealShiftMultiplier_memLp_top x ω).toLp (zakRealShiftMultiplier x ω)

theorem zakRealShiftMultiplierLp_ae_eq {d : ℕ} (x ω : RealCoord d) :
    ((zakRealShiftMultiplierLp x ω : MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d)) :
        PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d] zakRealShiftMultiplier x ω := by
  simpa [zakRealShiftMultiplierLp] using
    (MeasureTheory.MemLp.coeFn_toLp (zakRealShiftMultiplier_memLp_top x ω))

/-- L²-side operator predicted by the arbitrary real Zak time-frequency shift formula. -/
noncomputable def realShiftZakL2 {d : ℕ} (x ω : RealCoord d) (F : ZakCodomain d) :
    ZakCodomain d :=
  let hq : 0 < (1 : ℕ) := by norm_num
  let c : PhaseTorus d := phaseToTorus hq (x, ω)
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
    (2 : ENNReal) (2 : ENNReal) (zakRealShiftMultiplierLp x ω)) (phaseTorusSubLI c F)

theorem realShiftZakL2_ae_eq {d : ℕ} (x ω : RealCoord d) (F : ZakCodomain d) :
    ((realShiftZakL2 x ω F : ZakCodomain d) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z =>
          zakRealShiftMultiplier x ω z *
            (F : PhaseTorus d → ℂ)
              (z - phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) (x, ω)) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let c : PhaseTorus d := phaseToTorus hq (x, ω)
  let χ : MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) := zakRealShiftMultiplierLp x ω
  have hsmul :
      (((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
        (2 : ENNReal) (2 : ENNReal) χ) (phaseTorusSubLI c F) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
        fun z => χ z * ((phaseTorusSubLI c F : ZakCodomain d) : PhaseTorus d → ℂ) z := by
    simpa using MeasureTheory.Lp.coeFn_lpSMul χ (phaseTorusSubLI c F)
  refine hsmul.trans ?_
  filter_upwards [zakRealShiftMultiplierLp_ae_eq x ω, phaseTorusSubLI_ae_eq c F] with
    z hzχ hzsub
  simp [χ, c, hzχ, hzsub]

private theorem zakTorus_measurable {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    Measurable (zakTorus hq f) := by
  unfold zakTorus
  exact ((zakRaw_contDiff hq f).continuous.measurable.comp (phaseRep_measurable hq))

private noncomputable def qClosedBox {d q : ℕ} (_hq : 0 < q) : Set (RealCoord d) :=
  Set.pi Set.univ (fun i : Fin d =>
    if (i : ℕ) + 1 = d then Set.Icc (0 : ℝ) q else Set.Icc (0 : ℝ) 1)

private noncomputable def qDualClosedBox {d q : ℕ} (_hq : 0 < q) : Set (RealCoord d) :=
  Set.pi Set.univ (fun i : Fin d =>
    if (i : ℕ) + 1 = d then Set.Icc (0 : ℝ) ((q : ℝ)⁻¹) else Set.Icc (0 : ℝ) 1)

private theorem Q_subset_qClosedBox {d q : ℕ} (hq : 0 < q) :
    Q (d := d) hq ⊆ qClosedBox (d := d) hq := by
  intro x hx i _
  change x i ∈ if (i : ℕ) + 1 = d then Set.Icc (0 : ℝ) q else Set.Icc (0 : ℝ) 1
  by_cases hlast : (i : ℕ) + 1 = d
  · have hi : x i ∈ Set.Ico (0 : ℝ) q := by
      simpa [Q, hlast] using (hx i)
    simpa [hlast] using Set.Ico_subset_Icc_self hi
  · have hi : x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
      simpa [Q, hlast] using (hx i)
    simpa [hlast] using Set.Ico_subset_Icc_self hi

private theorem Qdual_subset_qDualClosedBox {d q : ℕ} (hq : 0 < q) :
    Qdual (d := d) hq ⊆ qDualClosedBox (d := d) hq := by
  intro x hx i _
  change x i ∈
    if (i : ℕ) + 1 = d then Set.Icc (0 : ℝ) ((q : ℝ)⁻¹) else Set.Icc (0 : ℝ) 1
  by_cases hlast : (i : ℕ) + 1 = d
  · have hi : x i ∈ Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) := by
      simpa [Qdual, hlast] using (hx i)
    simpa [hlast] using Set.Ico_subset_Icc_self hi
  · have hi : x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
      simpa [Qdual, hlast] using (hx i)
    simpa [hlast] using Set.Ico_subset_Icc_self hi

private theorem isCompact_qClosedBox {d q : ℕ} (hq : 0 < q) :
    IsCompact (qClosedBox (d := d) hq) := by
  simpa [qClosedBox] using
    (isCompact_univ_pi fun i : Fin d => by
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [hlast] using (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) q))
      · simpa [hlast] using (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 : ℝ))))

private theorem isCompact_qDualClosedBox {d q : ℕ} (hq : 0 < q) :
    IsCompact (qDualClosedBox (d := d) hq) := by
  simpa [qDualClosedBox] using
    (isCompact_univ_pi fun i : Fin d => by
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [hlast] using
          (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) ((q : ℝ)⁻¹)))
      · simpa [hlast] using (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 : ℝ))))

private theorem volume_Q_eq_of_pos {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    volume (Q (d := d) hq) = q := by
  let b : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then q else 1
  have hQ :
      Q (d := d) hq = Set.pi Set.univ (fun i : Fin d => Set.Ico (0 : ℝ) (b i)) := by
    ext x
    constructor
    · intro hx i hi
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [Q, b, hlast] using hx i
      · simpa [Q, b, hlast] using hx i
    · intro hx i
      by_cases hlast : (i : ℕ) + 1 = d
      · simpa [Q, b, hlast] using hx i (by simp)
      · simpa [Q, b, hlast] using hx i (by simp)
  rw [hQ, Real.volume_pi_Ico]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_prod_of_nonneg]
  · simpa [b] using congrArg ENNReal.ofReal (prod_w_eq_scale hd (q : ℝ))
  · intro i hi
    by_cases hlast : (i : ℕ) + 1 = d
    · simp [b, hlast]
    · simp [b, hlast]

private theorem zakTorus_memLp {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    MeasureTheory.MemLp (zakTorus hq f) 2 (phaseTorusMeasure d) := by
  have hcompact : IsCompact (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) :=
    (isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    ((zakRaw_contDiff hq f).continuous.continuousOn)
  have hbound : ∀ z : PhaseTorus d, ‖zakTorus hq f z‖ ≤ C := by
    intro z
    have hzmem : phaseRep hq z ∈ qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq := by
      rcases phaseRep_mem_fundamentalRectangle hq z with ⟨hx, hω⟩
      exact ⟨Q_subset_qClosedBox hq hx, Qdual_subset_qDualClosedBox hq hω⟩
    simpa [zakTorus] using hC (phaseRep hq z) hzmem
  have hmeas : MeasureTheory.AEStronglyMeasurable (zakTorus hq f) (phaseTorusMeasure d) :=
    (zakTorus_measurable hq f).aestronglyMeasurable
  exact MeasureTheory.MemLp.of_bound hmeas C (Filter.Eventually.of_forall hbound)

private noncomputable def zakSchwartzToLp {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) : ZakCodomain d :=
  (zakTorus_memLp hq f).toLp (zakTorus hq f)

private theorem zakSchwartzToLp_ae_eq {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    (zakSchwartzToLp hq f : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] zakTorus hq f := by
  simpa [zakSchwartzToLp] using (MeasureTheory.MemLp.coeFn_toLp (zakTorus_memLp hq f))

private theorem zakTorus_timeFreqShift_eq_rectCharacter_mul {d q : ℕ} (hq : 0 < q)
    (g : SchwartzMap (RealCoord d) ℂ) (n m : Fin d → ℤ) :
    zakTorus hq (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) g) =
      fun z => rectCharacter (n, m) z * zakTorus hq g z := by
  funext z
  have hchar :
      rectCharacter (n, m) z =
        Complex.exp (2 * Real.pi * Complex.I *
          (((dotProduct (muOfInt hq m) (phaseRep hq z).1 -
              dotProduct (lambdaOfInt hq n) (phaseRep hq z).2) : ℝ) : ℂ)) := by
    simpa [phaseToTorus_phaseRep hq z] using
      (SchwartzGaborFrames.Common.rectCharacter_phaseToTorus hq n m
        (phaseRep hq z).1 (phaseRep hq z).2)
  rw [zakTorus, zakTorus]
  rw [zakRaw_timeFreqShift hq g n m (phaseRep hq z).1 (phaseRep hq z).2]
  rw [hchar]
  have hphase :
      zakRaw hq g ((phaseRep hq z).1, (phaseRep hq z).2) = zakRaw hq g (phaseRep hq z) := rfl
  rw [hphase]
  apply congrArg (fun w : ℂ => w * zakRaw hq g (phaseRep hq z))
  apply congrArg Complex.exp
  have hsub :
      ((dotProduct (muOfInt hq m) (phaseRep hq z).1 : ℝ) -
          dotProduct (lambdaOfInt hq n) (phaseRep hq z).2 : ℝ) =
        dotProduct (muOfInt hq m) (phaseRep hq z).1 -
          dotProduct (lambdaOfInt hq n) (phaseRep hq z).2 := rfl
  have hsubC :
      (((dotProduct (muOfInt hq m) (phaseRep hq z).1 : ℝ) : ℂ) -
          ((dotProduct (lambdaOfInt hq n) (phaseRep hq z).2 : ℝ) : ℂ)) =
        ((dotProduct (muOfInt hq m) (phaseRep hq z).1 -
            dotProduct (lambdaOfInt hq n) (phaseRep hq z).2 : ℝ) : ℂ) := by
    exact_mod_cast hsub
  exact congrArg (fun t : ℂ => 2 * ↑Real.pi * Complex.I * t) hsubC

private theorem zakTorus_timeFreqShift_real_eq_realShiftMultiplier {d : ℕ}
    (g : SchwartzMap (RealCoord d) ℂ) (x ω : RealCoord d) :
    zakTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
        (timeFreqShiftSchwartz x ω g) =
      fun z : PhaseTorus d =>
        zakRealShiftMultiplier x ω z *
          zakTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) g
            (z - phaseToTorus (d := d) (q := 1)
              (show 0 < (1 : ℕ) by norm_num) (x, ω)) := by
  funext z
  let hq : 0 < (1 : ℕ) := by norm_num
  let pz : PhaseSpace d := phaseRep hq z
  let p : PhaseSpace d := (pz.1 - x, pz.2 - ω)
  have hraw := zakRaw_timeFreqShift_real hq g x ω pz.1 pz.2
  have hrewrap := zakRaw_eq_rewrap_phase_zakTorus_phaseToTorus hq g p
  have htorus : phaseToTorus hq p = z - phaseToTorus hq (x, ω) := by
    simpa [p, pz, hq] using phaseToTorus_one_sub_phaseRep x ω z
  calc
    zakTorus hq (timeFreqShiftSchwartz x ω g) z =
        zakRaw hq (timeFreqShiftSchwartz x ω g) pz := rfl
    _ = modulationPhase ω pz.1 * zakRaw hq g p := by
        simpa [p, pz] using hraw
    _ = modulationPhase ω pz.1 *
          (zakRealShiftRewrapPhase x ω z * zakTorus hq g (phaseToTorus hq p)) := by
        rw [hrewrap]
        simp [zakRealShiftRewrapPhase, p, pz]
    _ = zakRealShiftMultiplier x ω z *
          zakTorus hq g (z - phaseToTorus hq (x, ω)) := by
        rw [htorus]
        simp [zakRealShiftMultiplier]
        ring


private noncomputable def timeBasis {d q : ℕ} (hq : 0 < q) :
    Module.Basis (Fin d) ℝ (RealCoord d) := by
  let w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then (q : ℝ) else 1
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    by_cases hi : (i : ℕ) + 1 = d
    · simp [w, hi, Nat.cast_ne_zero.mpr hq.ne']
    · simp [w, hi]
  exact (Pi.basisFun ℝ (Fin d)).isUnitSMul hw

private theorem timeBasis_apply {d q : ℕ} (hq : 0 < q) (i : Fin d) :
    (timeBasis hq i : RealCoord d) =
      if (i : ℕ) + 1 = d then Pi.single i (q : ℝ) else Pi.single i (1 : ℝ) := by
  classical
  let w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then (q : ℝ) else 1
  have hw : ∀ i, IsUnit (w i) := by
    intro j
    by_cases hj : (j : ℕ) + 1 = d
    · simp [w, hj, Nat.cast_ne_zero.mpr hq.ne']
    · simp [w, hj]
  change (((Pi.basisFun ℝ (Fin d)).isUnitSMul hw) i : RealCoord d) = _
  rw [Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]
  funext j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) + 1 = d
    · simp [w, hi]
    · simp [w, hi]
  · by_cases hi : (i : ℕ) + 1 = d
    · simp [w, hi, hij]
    · simp [w, hi, hij]

private theorem timeBasis_repr_apply {d q : ℕ} (hq : 0 < q) (x : RealCoord d) (i : Fin d) :
    (timeBasis hq).repr x i = if (i : ℕ) + 1 = d then ((q : ℝ)⁻¹) * x i else x i := by
  classical
  let w : Fin d → ℝ := fun i => if (i : ℕ) + 1 = d then (q : ℝ) else 1
  have hw : ∀ i, IsUnit (w i) := by
    intro j
    by_cases hj : (j : ℕ) + 1 = d
    · simp [w, hj, Nat.cast_ne_zero.mpr hq.ne']
    · simp [w, hj]
  change (((Pi.basisFun ℝ (Fin d)).isUnitSMul hw).repr x) i = _
  rw [Module.Basis.repr_isUnitSMul]
  by_cases hi : (i : ℕ) + 1 = d
  · rw [Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul]
    simp [w, hi]
  · simp [w, hi]

private theorem Q_eq_timeBasis_fundamentalDomain {d q : ℕ} (hq : 0 < q) :
    Q (d := d) hq = ZSpan.fundamentalDomain (timeBasis hq) := by
  ext x
  rw [ZSpan.mem_fundamentalDomain]
  constructor
  · intro hx i
    by_cases hi : (i : ℕ) + 1 = d
    · have hxi : x i ∈ Set.Ico (0 : ℝ) (q : ℝ) := by
        simpa [Q, hi] using hx i
      have hq0 : (0 : ℝ) < q := by
        exact_mod_cast hq
      have : ((q : ℝ)⁻¹) * x i ∈ Set.Ico (0 : ℝ) 1 := by
        constructor
        · exact mul_nonneg
            (inv_nonneg.mpr (show (0 : ℝ) ≤ q by exact_mod_cast Nat.zero_le q)) hxi.1
        · have hx1' : x i < (q : ℝ) * 1 := by
            simpa using hxi.2
          exact (inv_mul_lt_iff₀ hq0).2 hx1'
      simpa [timeBasis_repr_apply hq x i, hi] using this
    · have hxi : x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
        simpa [Q, hi] using hx i
      simpa [timeBasis_repr_apply hq x i, hi] using hxi
  · intro hx i
    by_cases hi : (i : ℕ) + 1 = d
    · have hxi : ((q : ℝ)⁻¹) * x i ∈ Set.Ico (0 : ℝ) 1 := by
        simpa [timeBasis_repr_apply hq x i, hi] using hx i
      have hq0 : (0 : ℝ) < q := by
        exact_mod_cast hq
      have hx0 : 0 ≤ x i := by
        have := mul_nonneg hq0.le hxi.1
        simpa [mul_assoc, hq0.ne'] using this
      have hx1 : x i < q := by
        have := mul_lt_mul_of_pos_left hxi.2 hq0
        simpa [mul_assoc, hq0.ne', mul_one] using this
      simpa [Q, hi] using And.intro hx0 hx1
    · have hxi : x i ∈ Set.Ico (0 : ℝ) (1 : ℝ) := by
        simpa [timeBasis_repr_apply hq x i, hi] using hx i
      simpa [Q, hi] using hxi

private theorem timeLattice_eq_span_timeBasis {d q : ℕ} (hq : 0 < q) :
    timeLattice (d := d) hq =
      Submodule.span ℤ (Set.range (fun i : Fin d => (timeBasis hq i : RealCoord d))) := by
  unfold timeLattice
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simpa using (timeBasis_apply hq i)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simpa using (timeBasis_apply hq i).symm⟩

private theorem Q_isAddFundamentalDomain {d q : ℕ} (hq : 0 < q) :
    MeasureTheory.IsAddFundamentalDomain (timeLattice (d := d) hq) (Q (d := d) hq)
      MeasureTheory.volume := by
  rw [Q_eq_timeBasis_fundamentalDomain (d := d) hq, timeLattice_eq_span_timeBasis hq]
  simpa using
    (ZSpan.isAddFundamentalDomain (E := RealCoord d) (ι := Fin d) (b := timeBasis hq)
      MeasureTheory.volume)

instance instMeasurableConstVAddTimeLattice {d q : ℕ} (hq : 0 < q) :
    MeasurableConstVAdd (timeLattice (d := d) hq) (RealCoord d) where
  measurable_const_vadd v := by
    simpa [vadd_eq_add] using (measurable_const_add (v : RealCoord d))

private theorem lambdaOfInt_injective {d q : ℕ} (hq : 0 < q) :
    Function.Injective (lambdaOfInt (d := d) hq) := by
  intro n m hnm
  funext i
  have hi := congrFun hnm i
  by_cases hlast : (i : ℕ) + 1 = d
  · have hq0 : (q : ℝ) ≠ 0 := by
      exact_mod_cast hq.ne'
    have hmul : (q : ℝ) * (n i : ℝ) = (q : ℝ) * (m i : ℝ) := by
      simpa [lambdaOfInt, hlast] using hi
    have hcast : (n i : ℝ) = (m i : ℝ) := by
      exact mul_left_cancel₀ hq0 hmul
    exact_mod_cast hcast
  · have hcast : (n i : ℝ) = (m i : ℝ) := by
      simpa [lambdaOfInt, hlast] using hi
    exact_mod_cast hcast

private noncomputable def lambdaOfIntToTimeLattice {d q : ℕ} (hq : 0 < q) :
    (Fin d → ℤ) → timeLattice (d := d) hq :=
  fun n => ⟨lambdaOfInt hq n, by
    change lambdaOfInt hq n ∈ (↑(timeLattice (d := d) hq) : Set (RealCoord d))
    rw [← lambdaOfInt_range (d := d) hq]
    exact Set.mem_range_self n⟩

private theorem lambdaOfIntToTimeLattice_apply {d q : ℕ} (hq : 0 < q) (n : Fin d → ℤ) :
    ((lambdaOfIntToTimeLattice (d := d) hq n : timeLattice (d := d) hq) : RealCoord d) =
      lambdaOfInt hq n := rfl

private theorem lambdaOfIntToTimeLattice_bijective {d q : ℕ} (hq : 0 < q) :
    Function.Bijective (lambdaOfIntToTimeLattice (d := d) hq) := by
  refine ⟨?_, ?_⟩
  · intro n m hnm
    exact lambdaOfInt_injective hq <|
      by simpa [lambdaOfIntToTimeLattice] using congrArg Subtype.val hnm
  · intro v
    rcases v with ⟨v, hv⟩
    rcases (show v ∈ Set.range (lambdaOfInt (d := d) hq) from by
        simpa [lambdaOfInt_range (d := d) hq] using hv) with ⟨n, rfl⟩
    exact ⟨n, rfl⟩

private noncomputable def lambdaOfIntEquivTimeLattice {d q : ℕ} (hq : 0 < q) :
    (Fin d → ℤ) ≃ timeLattice (d := d) hq :=
  Equiv.ofBijective (lambdaOfIntToTimeLattice (d := d) hq) (lambdaOfIntToTimeLattice_bijective hq)

private theorem tsum_norm_sub_lambda_eq_tsum_norm_sub_timeLattice {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    (∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) =
      ∑' v : timeLattice (d := d) hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) := by
  calc
    (∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) =
        ∑' n : Fin d → ℤ,
          ‖f
              (x -
                (((lambdaOfIntEquivTimeLattice (d := d) hq) n :
                    timeLattice (d := d) hq) : RealCoord d))‖ ^
            (2 : ℕ) := by
          refine tsum_congr ?_
          intro n
          have he :
              (((lambdaOfIntEquivTimeLattice (d := d) hq) n : timeLattice (d := d) hq) :
                  RealCoord d) =
                lambdaOfInt hq n := by
            simpa [lambdaOfIntEquivTimeLattice] using
              lambdaOfIntToTimeLattice_apply (d := d) hq n
          rw [he]
    _ = ∑' v : timeLattice (d := d) hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) := by
          simpa using
            ((lambdaOfIntEquivTimeLattice (d := d) hq).tsum_eq
              (fun v => ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ)))

private theorem integral_tsum_norm_sub_timeLattice_eq_integral_normSq {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ∫ x in Q hq, ∑' v : timeLattice (d := d) hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) =
      ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) := by
  let F : timeLattice (d := d) hq → RealCoord d → ℝ :=
    fun v x => ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ)
  let e : ↥((timeLattice (d := d) hq).toAddSubgroup) ≃ timeLattice (d := d) hq :=
    { toFun := fun v => ⟨v.1, by exact v.2⟩
      invFun := fun v => ⟨v.1, by exact v.2⟩
      left_inv := by
        intro v
        cases v
        rfl
      right_inv := by
        intro v
        cases v
        rfl }
  haveI : Countable (timeLattice (d := d) hq) :=
    Countable.of_equiv (Fin d → ℤ) (lambdaOfIntEquivTimeLattice (d := d) hq)
  have hF_meas : ∀ v, AEStronglyMeasurable (F v) (volume.restrict (Q hq)) := by
    intro v
    exact
      (((f.continuous.comp (continuous_id.sub continuous_const)).norm).pow 2).aestronglyMeasurable
  have hf_int : Integrable (fun x : RealCoord d => ‖f x‖ ^ (2 : ℕ)) volume := by
    have hf_ae : AEStronglyMeasurable (fun x : RealCoord d => f x) volume :=
      f.integrable.aestronglyMeasurable
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hf_ae).mp (f.memLp 2 volume)
  have hg_nonneg : 0 ≤ᵐ[volume] fun x : RealCoord d => ‖f x‖ ^ (2 : ℕ) :=
    Filter.Eventually.of_forall fun x => by positivity
  have hlin_top :
      (∑' v : timeLattice (d := d) hq,
        ∫⁻ x in Q hq, ‖F v x‖ₑ ∂volume) ≠ ⊤ := by
    have hfd :
        MeasureTheory.IsAddFundamentalDomain
          ↥((timeLattice (d := d) hq).toAddSubgroup) (α := RealCoord d) (Q hq) volume := by
      simpa using (Q_isAddFundamentalDomain (d := d) hq)
    have hlin0 :
        ∫⁻ x : RealCoord d, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂volume =
          ∑' v : ↥((timeLattice (d := d) hq).toAddSubgroup),
            ∫⁻ x in Q hq, ENNReal.ofReal (‖f (-v +ᵥ x)‖ ^ (2 : ℕ)) ∂volume :=
      hfd.lintegral_eq_tsum' (f := fun x : RealCoord d => ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)))
    have hlin0' :
        ∫⁻ x : RealCoord d, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂volume =
          ∑' v : ↥((timeLattice (d := d) hq).toAddSubgroup),
            ∫⁻ x in Q hq, ENNReal.ofReal (‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ)) ∂volume := by
      refine hlin0.trans ?_
      refine tsum_congr ?_
      intro v
      refine MeasureTheory.lintegral_congr_ae ?_
      exact Filter.Eventually.of_forall fun x => by
        change ENNReal.ofReal (‖f (-v +ᵥ x)‖ ^ (2 : ℕ)) =
          ENNReal.ofReal (‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ))
        rw [show (-v +ᵥ x) = x - (v : RealCoord d) by
          change (-(v : RealCoord d)) + x = x + -(v : RealCoord d)
          simp [add_comm]]
    have hlin :
        ∑' v : timeLattice (d := d) hq, ∫⁻ x in Q hq, ‖F v x‖ₑ ∂volume =
          ∫⁻ x : RealCoord d, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂volume := by
      calc
        ∑' v : timeLattice (d := d) hq, ∫⁻ x in Q hq, ‖F v x‖ₑ ∂volume =
            ∑' v : ↥((timeLattice (d := d) hq).toAddSubgroup),
              ∫⁻ x in Q hq, ENNReal.ofReal (‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ)) ∂volume := by
          simpa [e, F] using
            (e.tsum_eq (fun v : timeLattice (d := d) hq =>
              ∫⁻ x in Q hq, ‖F v x‖ₑ ∂volume)).symm
        _ = ∫⁻ x : RealCoord d, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂volume := by
          exact hlin0'.symm
    rw [hlin]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hg_nonneg]
    simp
  have htsum := MeasureTheory.integral_tsum hF_meas hlin_top
  have hfd_int :
      ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) =
        ∑' v : timeLattice (d := d) hq, ∫ x in Q hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) := by
    have hfd :
        MeasureTheory.IsAddFundamentalDomain
          ↥((timeLattice (d := d) hq).toAddSubgroup) (α := RealCoord d) (Q hq) volume := by
      simpa using (Q_isAddFundamentalDomain (d := d) hq)
    have hfd_int0 :
        ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) =
          ∑' v : ↥((timeLattice (d := d) hq).toAddSubgroup),
            ∫ x in Q hq, ‖f (-v +ᵥ x)‖ ^ (2 : ℕ) := by
      exact hfd.integral_eq_tsum' (f := fun x : RealCoord d => ‖f x‖ ^ (2 : ℕ)) hf_int
    have hfd_int0' :
        ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) =
          ∑' v : ↥((timeLattice (d := d) hq).toAddSubgroup),
            ∫ x in Q hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) := by
      refine hfd_int0.trans ?_
      refine tsum_congr ?_
      intro v
      refine MeasureTheory.integral_congr_ae ?_
      exact Filter.Eventually.of_forall fun x => by
        change ‖f (-v +ᵥ x)‖ ^ (2 : ℕ) = ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ)
        rw [show (-v +ᵥ x) = x - (v : RealCoord d) by
          change (-(v : RealCoord d)) + x = x + -(v : RealCoord d)
          simp [add_comm]]
    calc
      ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) =
          ∑' v : ↥((timeLattice (d := d) hq).toAddSubgroup),
            ∫ x in Q hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) := hfd_int0'
      _ = ∑' v : timeLattice (d := d) hq, ∫ x in Q hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ) := by
          simpa [e] using
            (e.tsum_eq (fun v : timeLattice (d := d) hq =>
              ∫ x in Q hq, ‖f (x - (v : RealCoord d))‖ ^ (2 : ℕ)))
  rw [htsum]
  simpa [F, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hfd_int.symm

private theorem integral_tsum_norm_sub_lambda_eq_integral_normSq {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ∫ x in Q hq, ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ) =
      ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) := by
  rw [integral_congr_ae]
  · exact integral_tsum_norm_sub_timeLattice_eq_integral_normSq hq f
  · exact Filter.Eventually.of_forall fun x => by
      simpa using (tsum_norm_sub_lambda_eq_tsum_norm_sub_timeLattice hq f x)

private theorem summable_sub_lambda {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    Summable (fun n : Fin d → ℤ => f (x - lambdaOfInt hq n)) := by
  letI : DiscreteTopology (timeLattice (d := d) hq) := by
    rw [timeLattice_eq_span_timeBasis (d := d) hq]
    infer_instance
  let fneg : SchwartzMap (RealCoord d) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
  let fx : SchwartzMap (RealCoord d) ℂ := translateSchwartz x fneg
  have hfx : ∀ t : RealCoord d, fx t = f (x - t) := by
    intro t
    simp [fx, fneg, translateSchwartz_apply]
  have hcof :
      Tendsto ((↑) : timeLattice (d := d) hq → RealCoord d) cofinite (cocompact _) := by
    have hclosed : IsClosed (timeLattice (d := d) hq : Set (RealCoord d)) := by
      rw [← Submodule.coe_toAddSubgroup]
      exact AddSubgroup.isClosed_of_discrete
    exact hclosed.tendsto_coe_cofinite_of_isDiscrete
      (DiscreteTopology.isDiscrete (s := (timeLattice (d := d) hq : Set (RealCoord d))))
  have hbig :
      (fun v : timeLattice (d := d) hq => f (x - (v : RealCoord d))) =O[cofinite]
        (fun v => ‖(v : RealCoord d)‖ ^ (-(d + 1 : ℕ) : ℤ)) := by
    have hfx_big : fx =O[cocompact (RealCoord d)] (fun t => ‖t‖ ^ (-(d + 1 : ℕ) : ℤ)) :=
      fx.isBigO_cocompact_zpow (-(d + 1 : ℕ) : ℤ)
    exact (hfx_big.comp_tendsto hcof).congr
      (fun v => hfx (v : RealCoord d))
      (fun _ => rfl)
  have hsumL : Summable (fun v : timeLattice (d := d) hq => f (x - (v : RealCoord d))) := by
    refine summable_of_isBigO ?_ hbig
    have hfinrank_le : Module.finrank ℤ (timeLattice (d := d) hq) ≤ d := by
      rw [timeLattice_eq_span_timeBasis (d := d) hq]
      refine (finrank_span_le_card (R := ℤ)
        (s := Set.range (fun i : Fin d => (timeBasis (d := d) hq i : RealCoord d)))).trans ?_
      have hcard :
          (Finset.image
              (fun i : Fin d => (timeBasis (d := d) hq i : RealCoord d))
              Finset.univ).card = d := by
        simpa using Finset.card_image_of_injective
          (s := Finset.univ)
          (f := fun i : Fin d => (timeBasis (d := d) hq i : RealCoord d))
          (timeBasis (d := d) hq).injective
      simp [hcard]
    exact ZLattice.summable_norm_zpow (L := timeLattice (d := d) hq)
      (-(d + 1 : ℕ) : ℤ) (by
        have hlt : Module.finrank ℤ (timeLattice (d := d) hq) < d + 1 :=
          lt_of_le_of_lt hfinrank_le (Nat.lt_succ_self d)
        have hlt' : (Module.finrank ℤ (timeLattice (d := d) hq) : ℤ) < d + 1 := by
          exact_mod_cast hlt
        simpa using neg_lt_neg hlt')
  simpa using (lambdaOfIntEquivTimeLattice (d := d) hq).summable_iff.mpr hsumL

private theorem summable_normSq_sub_lambda {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    Summable (fun n : Fin d → ℤ => ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
  have hsumNorm : Summable (fun n : Fin d → ℤ => ‖f (x - lambdaOfInt hq n)‖) :=
    (summable_sub_lambda hq f x).norm
  obtain ⟨C, hC0, hC⟩ := f.decay 0 0
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hsumNorm.mul_left C)
  intro n
  have hbound := hC (x - lambdaOfInt hq n)
  have hbound' : ‖f (x - lambdaOfInt hq n)‖ ≤ C := by
    simpa [norm_iteratedFDeriv_zero] using hbound
  rw [pow_two]
  simpa [mul_comm] using
    mul_le_mul_of_nonneg_left hbound' (norm_nonneg (f (x - lambdaOfInt hq n)))

private theorem summable_zakRaw_terms {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) :
    Summable (fun n : Fin d → ℤ =>
      f (p.1 - lambdaOfInt hq n) *
        Complex.exp (2 * Real.pi * Complex.I *
          (dotProduct (lambdaOfInt hq n) p.2 : ℂ))) := by
  have hsumNorm :
      Summable (fun n : Fin d → ℤ => ‖f (p.1 - lambdaOfInt hq n)‖) :=
    (summable_sub_lambda hq f p.1).norm
  refine Summable.of_norm_bounded hsumNorm ?_
  intro n
  have hexp :
      ‖Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ))‖ = 1 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Complex.norm_exp_ofReal_mul_I
        (2 * Real.pi * dotProduct (lambdaOfInt hq n) p.2))
  rw [norm_mul, hexp, mul_one]

private theorem zakRaw_add {d q : ℕ} (hq : 0 < q)
    (f g : SchwartzMap (RealCoord d) ℂ) :
    zakRaw hq (f + g) = fun p => zakRaw hq f p + zakRaw hq g p := by
  funext p
  unfold zakRaw
  have hsplit :
      (fun n : Fin d → ℤ =>
        (f + g) (p.1 - lambdaOfInt hq n) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq n) p.2 : ℂ))) =
      (fun n : Fin d → ℤ =>
        f (p.1 - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) p.2 : ℂ)) +
          g (p.1 - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) p.2 : ℂ))) := by
    funext n
    change
      (f (p.1 - lambdaOfInt hq n) + g (p.1 - lambdaOfInt hq n)) *
          Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ)) =
        f (p.1 - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ)) +
          g (p.1 - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ))
    ring
  rw [hsplit]
  rw [Summable.tsum_add (summable_zakRaw_terms hq f p) (summable_zakRaw_terms hq g p)]
  ring

private theorem zakRaw_smul {d q : ℕ} (hq : 0 < q) (c : ℂ)
    (f : SchwartzMap (RealCoord d) ℂ) :
    zakRaw hq (c • f) = fun p => c * zakRaw hq f p := by
  funext p
  unfold zakRaw
  have hsplit :
      (fun n : Fin d → ℤ =>
        (c • f) (p.1 - lambdaOfInt hq n) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dotProduct (lambdaOfInt hq n) p.2 : ℂ))) =
      (fun n : Fin d → ℤ =>
        c *
          (f (p.1 - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I *
              (dotProduct (lambdaOfInt hq n) p.2 : ℂ)))) := by
    funext n
    change
      (c * f (p.1 - lambdaOfInt hq n)) *
          Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ)) =
        c *
          (f (p.1 - lambdaOfInt hq n) *
            Complex.exp (2 * Real.pi * Complex.I * (dotProduct (lambdaOfInt hq n) p.2 : ℂ)))
    ring
  rw [hsplit]
  rw [Summable.tsum_mul_left c (summable_zakRaw_terms hq f p)]
  ring

private theorem zakTorus_add {d q : ℕ} (hq : 0 < q)
    (f g : SchwartzMap (RealCoord d) ℂ) :
    zakTorus hq (f + g) = fun z => zakTorus hq f z + zakTorus hq g z := by
  funext z
  simpa [zakTorus] using congrFun (zakRaw_add hq f g) (phaseRep hq z)

private theorem zakTorus_smul {d q : ℕ} (hq : 0 < q) (c : ℂ)
    (f : SchwartzMap (RealCoord d) ℂ) :
    zakTorus hq (c • f) = fun z => c * zakTorus hq f z := by
  funext z
  simpa [zakTorus] using congrFun (zakRaw_smul hq c f) (phaseRep hq z)

private noncomputable def zakSchwartzLinear {d q : ℕ} (hq : 0 < q) :
    SchwartzMap (RealCoord d) ℂ →ₗ[ℂ] ZakCodomain d where
  toFun := zakSchwartzToLp hq
  map_add' f g := by
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    have hadd :
        zakTorus hq (f + g) =ᵐ[phaseTorusMeasure d] fun z =>
          zakTorus hq f z + zakTorus hq g z := by
      exact Filter.Eventually.of_forall fun z => congrFun (zakTorus_add hq f g) z
    have hsum :
        (fun z => zakTorus hq f z + zakTorus hq g z) =ᵐ[phaseTorusMeasure d]
          fun z =>
            (zakSchwartzToLp hq f : PhaseTorus d → ℂ) z +
              (zakSchwartzToLp hq g : PhaseTorus d → ℂ) z := by
      filter_upwards [(zakSchwartzToLp_ae_eq hq f).symm, (zakSchwartzToLp_ae_eq hq g).symm] with
        z hzf hzg
      simp [hzf, hzg]
    exact (zakSchwartzToLp_ae_eq hq (f + g)).trans
      (hadd.trans
        (hsum.trans
          (MeasureTheory.Lp.coeFn_add (zakSchwartzToLp hq f) (zakSchwartzToLp hq g)).symm))
  map_smul' c f := by
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    have hsmul_torus :
        zakTorus hq (c • f) =ᵐ[phaseTorusMeasure d] fun z => c * zakTorus hq f z := by
      exact Filter.Eventually.of_forall fun z => congrFun (zakTorus_smul hq c f) z
    have hsmul :
        (fun z => c * zakTorus hq f z) =ᵐ[phaseTorusMeasure d]
          fun z => c • (zakSchwartzToLp hq f : PhaseTorus d → ℂ) z := by
      filter_upwards [(zakSchwartzToLp_ae_eq hq f).symm] with z hzf
      simp [hzf, smul_eq_mul]
    exact (zakSchwartzToLp_ae_eq hq (c • f)).trans
      (hsmul_torus.trans
        (hsmul.trans (MeasureTheory.Lp.coeFn_smul c (zakSchwartzToLp hq f)).symm))

private theorem summable_zakSeries_terms {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    Summable (fun n : Fin d → ℤ =>
      ((Real.sqrt q : ℂ) * f (x - lambdaOfInt hq n)) •
        UnitAddTorus.mFourier (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)))) := by
  have hsum1 :
      Summable (fun n : Fin d → ℤ => (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq n)) :=
    (summable_sub_lambda hq f x).mul_left (Real.sqrt q : ℂ)
  have hsum1n :
      Summable (fun n : Fin d → ℤ => ‖(Real.sqrt q : ℂ) * f (x - lambdaOfInt hq n)‖) :=
    hsum1.norm
  refine Summable.of_norm_bounded hsum1n ?_
  intro n
  rw [norm_smul]
  rw [UnitAddTorus.mFourier_norm, mul_one]

private theorem normSq_sqrt_mul_nat (q : ℕ) (z : ℂ) :
    ‖(Real.sqrt q : ℂ) * z‖ ^ (2 : ℕ) = (q : ℝ) * ‖z‖ ^ (2 : ℕ) := by
  calc
    ‖(Real.sqrt q : ℂ) * z‖ ^ (2 : ℕ) = (‖(Real.sqrt q : ℂ)‖ * ‖z‖) ^ (2 : ℕ) := by
      rw [norm_mul]
    _ = ‖(Real.sqrt q : ℂ)‖ ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
      ring
    _ = (q : ℝ) * ‖z‖ ^ (2 : ℕ) := by
      simp [pow_two, show (0 : ℝ) ≤ q by positivity]

private noncomputable def zakSeriesTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) : C(PhaseTorus d, ℂ) :=
  ∑' n : Fin d → ℤ,
    ((Real.sqrt q : ℂ) * f (x - lambdaOfInt hq n)) •
      UnitAddTorus.mFourier (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)))

private theorem zakSeriesTorus_apply_phaseToTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x x' ω : RealCoord d) :
    zakSeriesTorus hq f x (phaseToTorus hq (x', ω)) = zakRaw hq f (x, ω) := by
  unfold zakSeriesTorus zakRaw
  rw [← ContinuousMap.tsum_apply (summable_zakSeries_terms hq f x) (phaseToTorus hq (x', ω))]
  have hmul :
      (∑' n : Fin d → ℤ,
        (((Real.sqrt q : ℂ) * f (x - lambdaOfInt hq n)) •
          UnitAddTorus.mFourier (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ))))
            (phaseToTorus hq (x', ω))) =
        (Real.sqrt q : ℂ) *
          ∑' n : Fin d → ℤ,
            f (x - lambdaOfInt hq n) *
              UnitAddTorus.mFourier (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)))
                (phaseToTorus hq (x', ω)) := by
    rw [← tsum_mul_left]
    refine tsum_congr ?_
    intro n
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hmul]
  congr 1
  refine tsum_congr ?_
  intro n
  have hmu0 : muOfInt hq (0 : Fin d → ℤ) = 0 := by
    ext i
    by_cases hi : (i : ℕ) + 1 = d <;> simp [muOfInt, hi]
  have hlambdaNeg : lambdaOfInt hq (-n) = -lambdaOfInt hq n := by
    ext i
    by_cases hi : (i : ℕ) + 1 = d <;> simp [lambdaOfInt, hi, mul_comm]
  rw [← rectCharacter_eq_mFourier]
  have hchar :
      rectCharacter (-n, (0 : Fin d → ℤ)) (phaseToTorus hq (x', ω)) =
        cexp (2 * ↑π * Complex.I * ↑(dotProduct (lambdaOfInt hq n) ω)) := by
    calc
      rectCharacter (-n, (0 : Fin d → ℤ)) (phaseToTorus hq (x', ω)) =
          cexp (2 * ↑π * Complex.I *
            (((dotProduct (muOfInt hq (0 : Fin d → ℤ)) x' -
                dotProduct (lambdaOfInt hq (-n)) ω) : ℝ) : ℂ)) := by
            simpa using rectCharacter_phaseToTorus hq (-n) (0 : Fin d → ℤ) x' ω
      _ = cexp (2 * ↑π * Complex.I * ↑(dotProduct (lambdaOfInt hq n) ω)) := by
        congr 3
        calc
          dotProduct (muOfInt hq (0 : Fin d → ℤ)) x' - dotProduct (lambdaOfInt hq (-n)) ω =
              dotProduct (0 : RealCoord d) x' - dotProduct (-lambdaOfInt hq n) ω := by
                rw [hmu0, hlambdaNeg]
          _ = 0 - dotProduct (-lambdaOfInt hq n) ω := by
            simp [dotProduct]
          _ = dotProduct (lambdaOfInt hq n) ω := by
            simp [sub_eq_add_neg, dotProduct]
  simpa using congrArg (fun z : ℂ => f (x - lambdaOfInt hq n) * z) hchar

private theorem rectFourierCoeff_zakSeriesTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) (j : PhaseIntIndex d) :
    rectFourierCoeff
        (ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ
          (zakSeriesTorus hq f x)) j =
      if j.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-j.1)) else 0 := by
  rw [rectFourierCoeff_eq_mFourierCoeff]
  let c : (Fin d → ℤ) → ℂ := fun n => (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq n)
  let F : MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d) :=
    ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ (zakSeriesTorus hq f x)
  have hsumC :
      HasSum
          (fun n : Fin d → ℤ =>
            c n • UnitAddTorus.mFourier (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ))))
          (zakSeriesTorus hq f x) := by
    simpa [zakSeriesTorus, c] using (summable_zakSeries_terms hq f x).hasSum
  have hsumL2 :
      HasSum
          (fun n : Fin d → ℤ =>
            c n • UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2
              (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ))))
          F := by
    simpa [F, c, phaseTorusMeasure] using
      ((ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ).hasSum hsumC)
  have hmap :=
    ((innerSL ℂ
      (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv j))) :
        MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d) →L[ℂ] ℂ).hasSum hsumL2
  have hinner :
      HasSum
          (fun n : Fin d → ℤ =>
            if phaseIntIndexEquiv j = phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) then c n else 0)
          (inner ℂ
            (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv j))
            F) := by
    refine hmap.congr_fun ?_
    intro n
    have hterm :
        inner ℂ
            (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv j))
            (c n • UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2
              (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)))) =
          if phaseIntIndexEquiv j = phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) then c n else 0 := by
      rw [inner_smul_right]
      have hor := orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier
        (phaseIntIndexEquiv j) (phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)))
      rw [hor]
      split_ifs <;> simp
    simpa [innerSL_apply_apply] using hterm.symm
  calc
    UnitAddTorus.mFourierCoeff (F : PhaseTorus d → ℂ) (phaseIntIndexEquiv j) =
        ∑' n : Fin d → ℤ,
          if phaseIntIndexEquiv j = phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) then c n else 0 := by
      calc
        UnitAddTorus.mFourierCoeff (F : PhaseTorus d → ℂ) (phaseIntIndexEquiv j) =
            (UnitAddTorus.mFourierBasis.repr F) (phaseIntIndexEquiv j) :=
          (UnitAddTorus.mFourierBasis_repr F (phaseIntIndexEquiv j)).symm
        _ =
            inner ℂ ((UnitAddTorus.mFourierBasis (d := PhaseTorusIndex d)) (phaseIntIndexEquiv j))
              F := by
          exact UnitAddTorus.mFourierBasis.repr_apply_apply F (phaseIntIndexEquiv j)
        _ = inner ℂ
            (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 (phaseIntIndexEquiv j)) F := by
          simp [UnitAddTorus.coe_mFourierBasis]
        _ = ∑' n : Fin d → ℤ,
            if phaseIntIndexEquiv j = phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) then c n else 0 :=
          hinner.tsum_eq.symm
    _ = if j.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-j.1)) else 0 := by
      classical
      by_cases hj0 : j.2 = 0
      · rcases j with ⟨j1, j2⟩
        have hj2 : j2 = 0 := hj0
        subst j2
        calc
          (∑' n : Fin d → ℤ,
            if phaseIntIndexEquiv (d := d) (j1, (0 : Fin d → ℤ)) =
                phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) then c n else 0) =
              if phaseIntIndexEquiv (d := d) (j1, (0 : Fin d → ℤ)) =
                  phaseIntIndexEquiv (-(-j1), (0 : Fin d → ℤ)) then c (-j1) else 0 := by
                exact tsum_eq_single (L := SummationFilter.unconditional (Fin d → ℤ)) (-j1)
                  (fun b hb => by
                    have h' :
                        phaseIntIndexEquiv (d := d) (j1, (0 : Fin d → ℤ)) ≠
                          phaseIntIndexEquiv (-b, (0 : Fin d → ℤ)) := by
                      intro hEq
                      apply hb
                      have hfst : j1 = -b := congrArg Prod.fst (phaseIntIndexEquiv.injective hEq)
                      simpa [eq_comm, neg_neg] using congrArg Neg.neg hfst
                    simp [h'])
          _ = if (j1, (0 : Fin d → ℤ)).2 = 0 then
                (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-j1)) else 0 := by
            simp [c]
      · rcases j with ⟨j1, j2⟩
        have hj2 : j2 ≠ 0 := hj0
        have hterm : ∀ n : Fin d → ℤ,
            (if phaseIntIndexEquiv (d := d) (j1, j2) =
                phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) then c n else 0 : ℂ) = 0 := by
          intro n
          have h' :
              phaseIntIndexEquiv (d := d) (j1, j2) ≠ phaseIntIndexEquiv (-n, (0 : Fin d → ℤ)) := by
            intro hEq
            apply hj2
            exact congrArg Prod.snd (phaseIntIndexEquiv.injective hEq)
          simp [h']
        rw [tsum_congr hterm]
        simp [hj0]

private theorem integral_zakSeriesTorus_normSq {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    ∫ z : PhaseTorus d, ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d =
      (q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ) := by
  let F : MeasureTheory.Lp ℂ 2 (phaseTorusMeasure d) :=
    ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ (zakSeriesTorus hq f x)
  have hparseval := hasSum_sq_rectFourierCoeff F
  have hcoeffsum :
      HasSum
        (fun j : PhaseIntIndex d =>
          ‖if j.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-j.1)) else 0‖ ^ (2 : ℕ))
        ((q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
    let a : (Fin d → ℤ) → ℝ := fun n => (q : ℝ) * ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)
    have ha :
        HasSum a ((q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
      have ha0 :
          HasSum (fun n : Fin d → ℤ => (q : ℝ) * ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ))
            (∑' n : Fin d → ℤ, (q : ℝ) * ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) :=
        ((summable_normSq_sub_lambda hq f x).mul_left (q : ℝ)).hasSum
      rw [tsum_mul_left] at ha0
      simpa [a] using ha0
    have hnormCoeff :
        ∀ n : Fin d → ℤ,
          ‖(Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-n))‖ ^ (2 : ℕ) = a (-n) := by
      intro n
      simpa [a] using normSq_sqrt_mul_nat q (f (x - lambdaOfInt hq (-n)))
    have hinner : ∀ n : Fin d → ℤ,
        HasSum
          (fun m : Fin d → ℤ =>
            ‖if m = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-n)) else 0‖ ^ (2 : ℕ))
          (a (-n)) := by
      intro n
      refine (hasSum_ite_eq (L := SummationFilter.unconditional (Fin d → ℤ))
        (0 : Fin d → ℤ) (a (-n))).congr_fun ?_
      intro m
      by_cases hm : m = 0
      · subst hm
        simpa using hnormCoeff n
      · simp [hm, a]
    have haNeg :
        HasSum (fun n : Fin d → ℤ => a (-n))
          ((q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
      simpa [Function.comp] using
        ((Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr ha)
    have hsumSigma :
        Summable
          (fun jm : Σ n : Fin d → ℤ, Fin d → ℤ =>
            ‖if jm.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-jm.1)) else 0‖ ^
              (2 : ℕ)) := by
      refine (summable_sigma_of_nonneg (fun _ => by positivity)).2 ?_
      refine ⟨fun n => (hinner n).summable, ?_⟩
      refine haNeg.summable.congr ?_
      intro n
      symm
      exact (hinner n).tsum_eq
    have hsigma :
        HasSum
          (fun jm : Σ n : Fin d → ℤ, Fin d → ℤ =>
            ‖if jm.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-jm.1)) else 0‖ ^
              (2 : ℕ))
          ((q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
      exact HasSum.sigma_of_hasSum haNeg hinner hsumSigma
    have hprod :
        HasSum
          (fun jm : (Fin d → ℤ) × (Fin d → ℤ) =>
            ‖if jm.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-jm.1)) else 0‖ ^
              (2 : ℕ))
          ((q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
      simpa [Function.comp] using
        ((Equiv.sigmaEquivProd (Fin d → ℤ) (Fin d → ℤ)).symm.hasSum_iff.mpr hsigma)
    simpa [PhaseIntIndex] using hprod
  have hparseval' :
      HasSum
        (fun j : PhaseIntIndex d =>
          ‖if j.2 = 0 then (Real.sqrt q : ℂ) * f (x - lambdaOfInt hq (-j.1)) else 0‖ ^ (2 : ℕ))
        (∫ z : PhaseTorus d, ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d) := by
    have hF_ae :
        (F : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] zakSeriesTorus hq f x := by
      simpa [F] using
        (ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) (𝕜 := ℂ)
          (zakSeriesTorus hq f x))
    have hF_int :
        ∫ t : PhaseTorus d, ‖(F : PhaseTorus d → ℂ) t‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d =
          ∫ z : PhaseTorus d, ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae] with z hz
      simp [hz]
    rw [← hF_int]
    simpa [F, rectFourierCoeff_zakSeriesTorus hq f x] using hparseval
  exact (HasSum.unique hcoeffsum hparseval').symm

private theorem integral_zakNormSqRaw_section_eq_tsum_norm_sub_lambda {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d) (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    ∫ ω in Qdual hq, zakNormSqRaw hq f (x, ω) =
      ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ) := by
  have htorus_int :
      Integrable (fun z : PhaseTorus d => ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ))
        (phaseTorusMeasure d) := by
    let G : C(PhaseTorus d, ℝ) := ⟨fun z => ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ),
      ((zakSeriesTorus hq f x).continuous.norm.pow 2)⟩
    have hG_int :
        Integrable
          (((ContinuousMap.toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) ℝ G :
              MeasureTheory.Lp ℝ 1 (phaseTorusMeasure d)) : PhaseTorus d → ℝ))
          (phaseTorusMeasure d) := by
      simpa [MeasureTheory.memLp_one_iff_integrable] using
        (MeasureTheory.Lp.memLp
          (ContinuousMap.toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) ℝ G))
    have hG_ae :
        (((ContinuousMap.toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) ℝ G :
          MeasureTheory.Lp ℝ 1 (phaseTorusMeasure d)) : PhaseTorus d → ℝ)) =ᵐ[phaseTorusMeasure d]
          (fun z : PhaseTorus d => ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ)) := by
      simpa [G] using
        (ContinuousMap.coeFn_toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) (𝕜 := ℝ) G)
    exact hG_int.congr hG_ae
  have hmp := phaseToTorus_measurePreserving hq
    (fun z : PhaseTorus d => ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ)) htorus_int
  have hrect :
      ∫ p in (Q hq ×ˢ Qdual hq), ‖zakSeriesTorus hq f x (phaseToTorus hq p)‖ ^ (2 : ℕ) =
        (q : ℝ) * ∫ ω in Qdual hq, zakNormSqRaw hq f (x, ω) := by
    have hωcont : Continuous fun ω : RealCoord d => zakNormSqRaw hq f (x, ω) := by
      simpa [Function.comp] using
        (zakNormSqRaw_continuous hq f).comp (continuous_const.prodMk continuous_id)
    have hcont : Continuous fun p : PhaseSpace d => zakNormSqRaw hq f (x, p.2) := by
      simpa [Function.comp] using
        hωcont.comp continuous_snd
    have hbox :
        IntegrableOn (fun p : PhaseSpace d => zakNormSqRaw hq f (x, p.2))
          (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) volume := by
      exact hcont.continuousOn.integrableOn_compact
        ((isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq))
    have hQ :
        IntegrableOn (fun p : PhaseSpace d => zakNormSqRaw hq f (x, p.2))
          (Q hq ×ˢ Qdual hq) volume := by
      refine hbox.mono_set ?_
      intro p hp
      exact ⟨Q_subset_qClosedBox hq hp.1, Qdual_subset_qDualClosedBox hq hp.2⟩
    calc
      ∫ p in (Q hq ×ˢ Qdual hq), ‖zakSeriesTorus hq f x (phaseToTorus hq p)‖ ^ (2 : ℕ) =
          ∫ p in (Q hq ×ˢ Qdual hq), zakNormSqRaw hq f (x, p.2) := by
        refine integral_congr_ae ?_
        refine Filter.Eventually.of_forall ?_
        intro p
        simpa [zakNormSqRaw] using congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
          (zakSeriesTorus_apply_phaseToTorus hq f x p.1 p.2)
      _ = ∫ x' in Q hq, ∫ ω in Qdual hq, zakNormSqRaw hq f (x, ω) := by
        exact setIntegral_prod (fun p : PhaseSpace d => zakNormSqRaw hq f (x, p.2)) hQ
      _ = (q : ℝ) * ∫ ω in Qdual hq, zakNormSqRaw hq f (x, ω) := by
        have hvolQ : volume (Q (d := d) hq) = q := volume_Q_eq_of_pos hq hd
        have hvolQ_real : volume.real (Q (d := d) hq) = q := by
          simpa [MeasureTheory.Measure.real_def] using congrArg ENNReal.toReal hvolQ
        rw [integral_const, measureReal_restrict_apply_univ, hvolQ_real, smul_eq_mul]
  calc
    ∫ ω in Qdual hq, zakNormSqRaw hq f (x, ω) =
        (q : ℝ)⁻¹ *
          ∫ z : PhaseTorus d, ‖zakSeriesTorus hq f x z‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d := by
      rw [hmp, hrect]
      field_simp [Nat.cast_ne_zero.mpr hq.ne']
    _ = (q : ℝ)⁻¹ * ((q : ℝ) * ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ)) := by
      rw [integral_zakSeriesTorus_normSq hq f x]
    _ = ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ) := by
      field_simp [Nat.cast_ne_zero.mpr hq.ne']

private theorem integral_zakNormSqRaw_eq_integral_tsum_norm_sub_lambda {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d) (f : SchwartzMap (RealCoord d) ℂ) :
    ∫ p in (Q hq ×ˢ Qdual hq), zakNormSqRaw hq f p =
      ∫ x in Q hq, ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ) := by
  have hcont : Continuous (zakNormSqRaw hq f) := zakNormSqRaw_continuous hq f
  have hbox :
      IntegrableOn (zakNormSqRaw hq f)
        (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) volume := by
    exact hcont.continuousOn.integrableOn_compact
      ((isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq))
  have hQ :
      IntegrableOn (zakNormSqRaw hq f) (Q hq ×ˢ Qdual hq) volume := by
    refine hbox.mono_set ?_
    intro p hp
    exact ⟨Q_subset_qClosedBox hq hp.1, Qdual_subset_qDualClosedBox hq hp.2⟩
  calc
    ∫ p in (Q hq ×ˢ Qdual hq), zakNormSqRaw hq f p =
        ∫ x in Q hq, ∫ ω in Qdual hq, zakNormSqRaw hq f (x, ω) := by
      exact setIntegral_prod (fun p : PhaseSpace d => zakNormSqRaw hq f p) hQ
    _ = ∫ x in Q hq, ∑' n : Fin d → ℤ, ‖f (x - lambdaOfInt hq n)‖ ^ (2 : ℕ) := by
      refine integral_congr_ae ?_
      exact Filter.Eventually.of_forall fun x =>
        integral_zakNormSqRaw_section_eq_tsum_norm_sub_lambda hq hd f x

private theorem integral_normSq_zakTorus_eq_integral_zakNormSqRaw {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ∫ z : PhaseTorus d, ‖zakTorus hq f z‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d =
      ∫ p in (Q hq ×ˢ Qdual hq), zakNormSqRaw hq f p := by
  have h_int :
      Integrable (fun z : PhaseTorus d => ‖zakTorus hq f z‖ ^ (2 : ℕ))
        (phaseTorusMeasure d) := by
    simpa [MeasureTheory.memLp_one_iff_integrable] using
      (zakTorus_memLp hq f).norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by simp)
  rw [phaseToTorus_measurePreserving hq
    (fun z : PhaseTorus d => ‖zakTorus hq f z‖ ^ (2 : ℕ)) h_int]
  refine integral_congr_ae ?_
  refine Filter.Eventually.of_forall ?_
  intro p
  simpa [zakNormSqRaw] using (zakTorus_normSq_comp_phaseToTorus hq f p)

private theorem integral_zakNormSqRaw_eq_integral_normSq {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d) (f : SchwartzMap (RealCoord d) ℂ) :
    ∫ p in (Q hq ×ˢ Qdual hq), zakNormSqRaw hq f p =
      ∫ x : RealCoord d, ‖f x‖ ^ (2 : ℕ) := by
  rw [integral_zakNormSqRaw_eq_integral_tsum_norm_sub_lambda hq hd f]
  exact integral_tsum_norm_sub_lambda_eq_integral_normSq hq f

private theorem norm_zakSchwartzToLp_eq_norm_toLp {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d) (f : SchwartzMap (RealCoord d) ℂ) :
    ‖zakSchwartzToLp hq f‖ = ‖f.toLp 2 MeasureTheory.volume‖ := by
  rw [zakSchwartzToLp, MeasureTheory.Lp.norm_toLp]
  rw [MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ENNReal) ≠ 0) (by simp) (zakTorus_memLp hq f)]
  norm_num
  rw [integral_normSq_zakTorus_eq_integral_zakNormSqRaw hq f]
  rw [integral_zakNormSqRaw_eq_integral_normSq hq hd f]
  rw [ENNReal.toReal_ofReal]
  · symm
    simpa using
      (SchwartzMap.norm_toLp' (f := f) (p := (2 : ENNReal))
        (μ := MeasureTheory.volume) (by norm_num : (2 : ENNReal) ≠ 0) (by simp))
  · positivity

private noncomputable def zakL2ForwardCLM {d q : ℕ} (hq : 0 < q) :
    SignalSpace d →L[ℂ] ZakCodomain d :=
  (zakSchwartzLinear hq).extendOfNorm
    (SchwartzMap.toLpCLM (𝕜 := ℂ) (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume))

private theorem zakL2Forward_eq_zakSchwartzToLp {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    zakL2ForwardCLM hq (f.toLp 2 MeasureTheory.volume) = zakSchwartzToLp hq f := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top
  · refine ⟨1, ?_⟩
    intro g
    rw [one_mul]
    exact (norm_zakSchwartzToLp_eq_norm_toLp hq hd g).le

private theorem norm_zakL2ForwardCLM_eq_norm {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SignalSpace d) :
    ‖zakL2ForwardCLM hq f‖ = ‖f‖ := by
  let p : SignalSpace d → Prop := fun f => ‖zakL2ForwardCLM hq f‖ = ‖f‖
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact (zakL2ForwardCLM hq).continuous.norm
    · exact continuous_norm
  · intro g
    dsimp [p]
    rw [zakL2Forward_eq_zakSchwartzToLp hq hd g, norm_zakSchwartzToLp_eq_norm_toLp hq hd g]

private theorem zakL2Forward_ae_eq_zakTorus {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ((zakL2ForwardCLM hq (f.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
      PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] zakTorus hq f := by
  rw [zakL2Forward_eq_zakSchwartzToLp hq hd f]
  exact zakSchwartzToLp_ae_eq hq f

private noncomputable def zakL2ForwardLI {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    SignalSpace d →ₗᵢ[ℂ] ZakCodomain d := by
  let L : SignalSpace d →ₗ[ℂ] ZakCodomain d := (zakL2ForwardCLM hq).toLinearMap
  have hIso : Isometry L := by
    exact AddMonoidHomClass.isometry_of_norm L (norm_zakL2ForwardCLM_eq_norm hq hd)
  exact L.toLinearIsometry hIso

private theorem zakL2ForwardLI_ae_eq_zakTorus {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ((zakL2ForwardLI hq hd (f.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
      PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] zakTorus hq f :=
  zakL2Forward_ae_eq_zakTorus hq hd f

private noncomputable def zakRectangleRep {d q : ℕ} (hq : 0 < q) (F : ZakCodomain d) :
    PhaseSpace d → ℂ :=
  fun p => (F : PhaseTorus d → ℂ) (phaseToTorus hq p)

private theorem integrable_normSq_zakCodomain {d : ℕ} (F : ZakCodomain d) :
    Integrable (fun z : PhaseTorus d => ‖(F : PhaseTorus d → ℂ) z‖ ^ (2 : ℕ))
      (phaseTorusMeasure d) := by
  simpa [MeasureTheory.memLp_one_iff_integrable] using
    (MeasureTheory.Lp.memLp F).norm_rpow
      (by norm_num : (2 : ENNReal) ≠ 0) (by simp)

private theorem integral_normSq_zakRectangleRep_eq {d q : ℕ} (hq : 0 < q) (F : ZakCodomain d) :
    ∫ p in (Q hq ×ˢ Qdual hq), ‖zakRectangleRep hq F p‖ ^ (2 : ℕ) =
      ∫ z : PhaseTorus d, ‖(F : PhaseTorus d → ℂ) z‖ ^ (2 : ℕ) ∂ phaseTorusMeasure d := by
  symm
  simpa [zakRectangleRep] using
    phaseToTorus_measurePreserving hq
      (fun z : PhaseTorus d => ‖(F : PhaseTorus d → ℂ) z‖ ^ (2 : ℕ))
      (integrable_normSq_zakCodomain F)

private theorem rectCharacterLp_ae_eq {d : ℕ} (nm : PhaseIntIndex d) :
    ((rectCharacterLp (d := d) nm : ZakCodomain d) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d] rectCharacter nm := by
  rw [rectCharacterLp_eq_mFourierLp]
  simpa [rectCharacter] using
    (UnitAddTorus.coeFn_mFourierLp (d := PhaseTorusIndex d) (p := (2 : ENNReal))
      (phaseIntIndexEquiv nm))

private theorem rectCharacter_zero_eq_one {d : ℕ} :
    rectCharacter (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) = fun _ => (1 : ℂ) := by
  funext z
  have hzero : phaseIntIndexEquiv (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) = 0 := by
    funext i
    simp [phaseIntIndexEquiv]
  simpa [rectCharacter, hzero] using
    congrArg (fun F : C(PhaseTorus d, ℂ) => F z)
      (UnitAddTorus.mFourier_zero (d := PhaseTorusIndex d))

private theorem rectCharacterLp_zero_eq_indicatorConstLp_univ {d : ℕ} :
    rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) =
      indicatorConstLp 2 MeasurableSet.univ
        (measure_ne_top (phaseTorusMeasure d) Set.univ) (1 : ℂ) := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  refine (rectCharacterLp_ae_eq ((0 : Fin d → ℤ), (0 : Fin d → ℤ))).trans ?_
  refine (Filter.EventuallyEq.of_eq rectCharacter_zero_eq_one).trans ?_
  simpa using
    (@indicatorConstLp_coeFn _ _ _ 2 (phaseTorusMeasure d) _ Set.univ MeasurableSet.univ
      (measure_ne_top (phaseTorusMeasure d) Set.univ) (1 : ℂ)).symm

private theorem integrable_zakSeriesTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    Integrable (zakSeriesTorus hq f x) (phaseTorusMeasure d) := by
  let G : C(PhaseTorus d, ℂ) := zakSeriesTorus hq f x
  have hG_int :
      Integrable (((ContinuousMap.toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) ℂ G :
        MeasureTheory.Lp ℂ 1 (phaseTorusMeasure d)) : PhaseTorus d → ℂ)) (phaseTorusMeasure d) := by
    simpa [MeasureTheory.memLp_one_iff_integrable] using
      (MeasureTheory.Lp.memLp
        (ContinuousMap.toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) ℂ G))
  have hG_ae :
      (((ContinuousMap.toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) ℂ G :
        MeasureTheory.Lp ℂ 1 (phaseTorusMeasure d)) : PhaseTorus d → ℂ)) =ᵐ[phaseTorusMeasure d]
        zakSeriesTorus hq f x := by
    simpa [G] using
      (ContinuousMap.coeFn_toLp (p := (1 : ENNReal)) (μ := phaseTorusMeasure d) (𝕜 := ℂ) G)
  exact hG_int.congr hG_ae

private theorem phaseToTorus_integral_zakSeriesTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    ∫ z : PhaseTorus d, zakSeriesTorus hq f x z ∂ phaseTorusMeasure d =
      ∫ p in (Q hq ×ˢ Qdual hq), zakSeriesTorus hq f x (phaseToTorus hq p) := by
  have htorus_int := integrable_zakSeriesTorus hq f x
  have hrect_cont :
      Continuous fun p : PhaseSpace d => zakSeriesTorus hq f x (phaseToTorus hq p) := by
    exact (zakSeriesTorus hq f x).continuous.comp (phaseToTorus_continuous hq)
  have hrect_int :
      IntegrableOn (fun p : PhaseSpace d => zakSeriesTorus hq f x (phaseToTorus hq p))
        (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) volume := by
    exact hrect_cont.continuousOn.integrableOn_compact
      ((isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq))
  have hrect_int' :
      IntegrableOn (fun p : PhaseSpace d => zakSeriesTorus hq f x (phaseToTorus hq p))
        (Q hq ×ˢ Qdual hq) volume := by
    refine hrect_int.mono_set ?_
    intro p hp
    exact ⟨Q_subset_qClosedBox hq hp.1, Qdual_subset_qDualClosedBox hq hp.2⟩
  have hre :=
    phaseToTorus_measurePreserving hq
      (fun z : PhaseTorus d => Complex.re (zakSeriesTorus hq f x z))
      htorus_int.re
  have him :=
    phaseToTorus_measurePreserving hq
      (fun z : PhaseTorus d => Complex.im (zakSeriesTorus hq f x z))
      htorus_int.im
  apply Complex.ext
  · calc
      Complex.re (∫ z : PhaseTorus d, zakSeriesTorus hq f x z ∂ phaseTorusMeasure d) =
          ∫ z : PhaseTorus d, Complex.re (zakSeriesTorus hq f x z) ∂ phaseTorusMeasure d := by
            simpa using (integral_re htorus_int).symm
      _ = ∫ p in (Q hq ×ˢ Qdual hq), Complex.re (zakSeriesTorus hq f x (phaseToTorus hq p)) := hre
      _ = Complex.re (∫ p in (Q hq ×ˢ Qdual hq), zakSeriesTorus hq f x (phaseToTorus hq p)) := by
            simpa using (integral_re hrect_int')
  · calc
      Complex.im (∫ z : PhaseTorus d, zakSeriesTorus hq f x z ∂ phaseTorusMeasure d) =
          ∫ z : PhaseTorus d, Complex.im (zakSeriesTorus hq f x z) ∂ phaseTorusMeasure d := by
            simpa using (integral_im htorus_int).symm
      _ = ∫ p in (Q hq ×ˢ Qdual hq), Complex.im (zakSeriesTorus hq f x (phaseToTorus hq p)) := him
      _ = Complex.im (∫ p in (Q hq ×ˢ Qdual hq), zakSeriesTorus hq f x (phaseToTorus hq p)) := by
            simpa using (integral_im hrect_int')

private theorem rectFourierCoeff_zero_eq_integral_zakSeriesTorus {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    rectFourierCoeff
        (ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ
          (zakSeriesTorus hq f x))
        ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) =
      ∫ z : PhaseTorus d, zakSeriesTorus hq f x z ∂ phaseTorusMeasure d := by
  rw [rectFourierCoeff_eq_mFourierCoeff]
  change ∫ z : PhaseTorus d,
      UnitAddTorus.mFourier
          (-phaseIntIndexEquiv ((0 : Fin d → ℤ), (0 : Fin d → ℤ))) z *
        ((ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ
          (zakSeriesTorus hq f x) : ZakCodomain d) : PhaseTorus d → ℂ) z ∂ phaseTorusMeasure d =
      _
  have htoLp :
      (((ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ
        (zakSeriesTorus hq f x) : ZakCodomain d) : PhaseTorus d → ℂ)) =ᵐ[phaseTorusMeasure d]
        zakSeriesTorus hq f x := by
    simpa using
      (ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) (𝕜 := ℂ)
        (zakSeriesTorus hq f x))
  refine integral_congr_ae ?_
  filter_upwards [htoLp] with z hz
  have hzero : UnitAddTorus.mFourier
      (-phaseIntIndexEquiv (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))) z = 1 := by
    have hindex : phaseIntIndexEquiv (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) = 0 := by
      funext i
      simp [phaseIntIndexEquiv]
    simpa [hindex] using
      congrArg (fun F : C(PhaseTorus d, ℂ) => F z)
        (UnitAddTorus.mFourier_zero (d := PhaseTorusIndex d))
  calc
    UnitAddTorus.mFourier (-phaseIntIndexEquiv (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))) z *
        ((ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ
          (zakSeriesTorus hq f x) : ZakCodomain d) : PhaseTorus d → ℂ) z
      = ((ContinuousMap.toLp (p := (2 : ENNReal)) (μ := phaseTorusMeasure d) ℂ
          (zakSeriesTorus hq f x) : ZakCodomain d) : PhaseTorus d → ℂ) z := by
            simp [hzero]
    _ = zakSeriesTorus hq f x z := hz

private theorem integral_zakSeriesTorus_eq_sqrt_mul {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    ∫ z : PhaseTorus d, zakSeriesTorus hq f x z ∂ phaseTorusMeasure d =
      (Real.sqrt q : ℂ) * f x := by
  have hcoeff :=
    rectFourierCoeff_zakSeriesTorus hq f x ((0 : Fin d → ℤ), (0 : Fin d → ℤ))
  rw [rectFourierCoeff_zero_eq_integral_zakSeriesTorus hq f x] at hcoeff
  simpa using hcoeff

/-- Integrating a Schwartz raw Zak section over the dual fundamental rectangle recovers the
original Schwartz function, up to the expected `q` normalization. -/
theorem integral_zakRaw_section_eq_inv_sqrt_mul {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) (x : RealCoord d) :
    ∫ ω in Qdual hq, zakRaw hq f (x, ω) = (Real.sqrt q : ℂ)⁻¹ * f x := by
  have hrect :
      ∫ p in (Q hq ×ˢ Qdual hq), zakSeriesTorus hq f x (phaseToTorus hq p) =
        ((q : ℝ) : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω) := by
    have hωcont : Continuous fun ω : RealCoord d => zakRaw hq f (x, ω) := by
      simpa [Function.comp] using
        (zakRaw_contDiff hq f).continuous.comp (continuous_const.prodMk continuous_id)
    have hcont : Continuous fun p : PhaseSpace d => zakRaw hq f (x, p.2) := by
      simpa [Function.comp] using hωcont.comp continuous_snd
    have hbox :
        IntegrableOn (fun p : PhaseSpace d => zakRaw hq f (x, p.2))
          (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) volume := by
      exact hcont.continuousOn.integrableOn_compact
        ((isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq))
    have hQ :
        IntegrableOn (fun p : PhaseSpace d => zakRaw hq f (x, p.2))
          (Q hq ×ˢ Qdual hq) volume := by
      refine hbox.mono_set ?_
      intro p hp
      exact ⟨Q_subset_qClosedBox hq hp.1, Qdual_subset_qDualClosedBox hq hp.2⟩
    calc
      ∫ p in (Q hq ×ˢ Qdual hq), zakSeriesTorus hq f x (phaseToTorus hq p) =
          ∫ p in (Q hq ×ˢ Qdual hq), zakRaw hq f (x, p.2) := by
        refine integral_congr_ae ?_
        refine Filter.Eventually.of_forall ?_
        intro p
        simpa using zakSeriesTorus_apply_phaseToTorus hq f x p.1 p.2
      _ = ∫ x' in Q hq, ∫ ω in Qdual hq, zakRaw hq f (x, ω) := by
        exact setIntegral_prod (fun p : PhaseSpace d => zakRaw hq f (x, p.2)) hQ
      _ = ((q : ℝ) : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω) := by
        have hvolQ : volume (Q (d := d) hq) = q := volume_Q_eq_of_pos hq hd
        have hvolQ_real : volume.real (Q (d := d) hq) = q := by
          simpa [MeasureTheory.Measure.real_def] using congrArg ENNReal.toReal hvolQ
        rw [integral_const, measureReal_restrict_apply_univ, hvolQ_real]
        change (((q : ℝ) : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω)) =
          (((q : ℝ) : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω))
        rfl
  have hsqrt_ne : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.2 (show (0 : ℝ) < q by exact_mod_cast hq)
  have hmain :
      (Real.sqrt q : ℂ) * ((Real.sqrt q : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω)) =
        (Real.sqrt q : ℂ) * f x := by
    calc
      (Real.sqrt q : ℂ) * ((Real.sqrt q : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω)) =
          ((q : ℝ) : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω) := by
            have hsq : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = ((q : ℝ) : ℂ) := by
              have hsqR : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := by
                nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)]
              exact_mod_cast hsqR
            rw [← mul_assoc, hsq]
      _ = ∫ p in (Q hq ×ˢ Qdual hq), zakSeriesTorus hq f x (phaseToTorus hq p) := hrect.symm
      _ = ∫ z : PhaseTorus d, zakSeriesTorus hq f x z ∂ phaseTorusMeasure d := by
            rw [phaseToTorus_integral_zakSeriesTorus hq f x]
      _ = (Real.sqrt q : ℂ) * f x := integral_zakSeriesTorus_eq_sqrt_mul hq f x
  have hcancel :
      (Real.sqrt q : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω) = f x := by
    exact mul_left_cancel₀ hsqrt_ne hmain
  calc
    ∫ ω in Qdual hq, zakRaw hq f (x, ω) =
        (Real.sqrt q : ℂ)⁻¹ * ((Real.sqrt q : ℂ) * ∫ ω in Qdual hq, zakRaw hq f (x, ω)) := by
          field_simp [hsqrt_ne]
    _ = (Real.sqrt q : ℂ)⁻¹ * f x := by rw [hcancel]

theorem measurableSet_Q {d q : ℕ} (hq : 0 < q) :
    MeasurableSet (Q (d := d) hq) := by
  have hQ :
      Q (d := d) hq = Set.pi Set.univ
        (fun i : Fin d =>
          if (i : ℕ) + 1 = d then Set.Ico (0 : ℝ) (q : ℝ) else Set.Ico (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx i
      by_cases hi : (i : ℕ) + 1 = d
      · simpa [Q, hi, Set.mem_Ico] using hx i
      · simpa [Q, hi, Set.mem_Ico] using hx i
    · intro hx i
      by_cases hi : (i : ℕ) + 1 = d
      · simpa [Q, hi, Set.mem_Ico] using hx i
      · simpa [Q, hi, Set.mem_Ico] using hx i
  rw [hQ]
  exact MeasurableSet.univ_pi fun i => by
    by_cases hi : (i : ℕ) + 1 = d
    · simp [hi]
    · simp [hi]

theorem measurableSet_Qdual {d q : ℕ} (hq : 0 < q) :
    MeasurableSet (Qdual (d := d) hq) := by
  have hQ :
      Qdual (d := d) hq = Set.pi Set.univ
        (fun i : Fin d =>
          if (i : ℕ) + 1 = d then Set.Ico (0 : ℝ) ((q : ℝ)⁻¹) else Set.Ico (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx i
      by_cases hi : (i : ℕ) + 1 = d
      · simpa [Qdual, hi, Set.mem_Ico] using hx i
      · simpa [Qdual, hi, Set.mem_Ico] using hx i
    · intro hx i
      by_cases hi : (i : ℕ) + 1 = d
      · simpa [Qdual, hi, Set.mem_Ico] using hx i
      · simpa [Qdual, hi, Set.mem_Ico] using hx i
  rw [hQ]
  exact MeasurableSet.univ_pi fun i => by
    by_cases hi : (i : ℕ) + 1 = d
    · simp [hi]
    · simp [hi]

/-- Continuous complex-valued functions are integrable over the dual fundamental rectangle. -/
theorem integrableOn_Qdual_of_continuous {d q : ℕ} (hq : 0 < q)
    {f : RealCoord d → ℂ} (hf : Continuous f) :
    IntegrableOn f (Qdual (d := d) hq) volume := by
  have hbox : IntegrableOn f (qDualClosedBox (d := d) hq) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_qDualClosedBox hq)
  exact hbox.mono_set (Qdual_subset_qDualClosedBox hq)

/-- Continuous functions into any complete normed real vector space are integrable over the dual
fundamental rectangle. -/
theorem integrableOn_Qdual_of_continuous_normed {d q : ℕ} (hq : 0 < q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : RealCoord d → E} (hf : Continuous f) :
    IntegrableOn f (Qdual (d := d) hq) volume := by
  have hbox : IntegrableOn f (qDualClosedBox (d := d) hq) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_qDualClosedBox hq)
  exact hbox.mono_set (Qdual_subset_qDualClosedBox hq)

/-- Continuous complex-valued functions are integrable over the time fundamental rectangle. -/
theorem integrableOn_Q_of_continuous {d q : ℕ} (hq : 0 < q)
    {f : RealCoord d → ℂ} (hf : Continuous f) :
    IntegrableOn f (Q (d := d) hq) volume := by
  have hbox : IntegrableOn f (qClosedBox (d := d) hq) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_qClosedBox hq)
  exact hbox.mono_set (Q_subset_qClosedBox hq)

/-- Continuous complex-valued functions are integrable over `Q × Qdual`. -/
theorem integrableOn_Q_prod_Qdual_of_continuous {d q : ℕ} (hq : 0 < q)
    {f : PhaseSpace d → ℂ} (hf : Continuous f) :
    IntegrableOn f (Q (d := d) hq ×ˢ Qdual (d := d) hq) volume := by
  have hbox : IntegrableOn f
      (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) volume :=
    hf.continuousOn.integrableOn_compact
      ((isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq))
  refine hbox.mono_set ?_
  intro p hp
  exact ⟨Q_subset_qClosedBox hq hp.1, Qdual_subset_qDualClosedBox hq hp.2⟩

/-- The dual fundamental rectangle has finite Lebesgue measure. -/
theorem measure_Qdual_lt_top {d q : ℕ} (hq : 0 < q) :
    volume (Qdual (d := d) hq) < ⊤ :=
  measure_lt_top_of_subset (Qdual_subset_qDualClosedBox hq)
    (isCompact_qDualClosedBox hq).measure_lt_top.ne

/-- A continuous complex-valued function on phase space is bounded on `s × Qdual` when `s` is
compact. -/
theorem exists_bound_on_compact_prod_Qdual_of_continuous {d q : ℕ} (hq : 0 < q)
    {s : Set (RealCoord d)} (hs : IsCompact s)
    {f : PhaseSpace d → ℂ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ s, ∀ ω ∈ Qdual (d := d) hq, ‖f (x, ω)‖ ≤ C := by
  have hcompact : IsCompact (s ×ˢ qDualClosedBox (d := d) hq) :=
    hs.prod (isCompact_qDualClosedBox hq)
  rcases hcompact.exists_bound_of_continuousOn hf.continuousOn with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx ω hω
  exact hC (x, ω) ⟨hx, Qdual_subset_qDualClosedBox hq hω⟩

/-- A continuous function into any normed group is bounded on `s × Qdual` when `s` is compact. -/
theorem exists_bound_on_compact_prod_Qdual_of_continuous_normed {d q : ℕ} (hq : 0 < q)
    {E : Type*} [NormedAddCommGroup E]
    {s : Set (RealCoord d)} (hs : IsCompact s)
    {f : PhaseSpace d → E} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ s, ∀ ω ∈ Qdual (d := d) hq, ‖f (x, ω)‖ ≤ C := by
  have hcompact : IsCompact (s ×ˢ qDualClosedBox (d := d) hq) :=
    hs.prod (isCompact_qDualClosedBox hq)
  rcases hcompact.exists_bound_of_continuousOn hf.continuousOn with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro x hx ω hω
  exact hC (x, ω) ⟨hx, Qdual_subset_qDualClosedBox hq hω⟩

private noncomputable def qIndicator {d q : ℕ} (hq : 0 < q) (hd : 0 < d) : SignalSpace d :=
  indicatorConstLp 2 (measurableSet_Q hq)
    (by
      have hvolQ : volume (Q (d := d) hq) = q := volume_Q_eq_of_pos hq hd
      rw [hvolQ]
      simp)
    ((Real.sqrt q : ℂ)⁻¹)

private theorem rectCharacterLp_zero_ae_eq_one {d : ℕ} :
    ((rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) : ZakCodomain d) :
      PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] fun _ => (1 : ℂ) := by
  exact (rectCharacterLp_ae_eq ((0 : Fin d → ℤ), (0 : Fin d → ℤ))).trans
    (Filter.EventuallyEq.of_eq rectCharacter_zero_eq_one)

private theorem norm_rectCharacterLp_zero {d : ℕ} :
    ‖rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))‖ = 1 := by
  rw [rectCharacterLp_eq_mFourierLp]
  let i : PhaseTorusIndex d → ℤ := phaseIntIndexEquiv (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))
  have hinner :
      @inner ℂ _ _
          (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 i)
          (UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 i) = 1 := by
    have hor := orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier i i
    simpa using hor
  have hsq : (((‖UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 i‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    simpa [inner_self_eq_norm_sq_to_K] using hinner
  have hnormsq : ‖UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 i‖ ^ 2 = 1 := by
    exact_mod_cast hsq
  have hnonneg : 0 ≤ ‖UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 i‖ := norm_nonneg _
  have hnormsq' : ‖UnitAddTorus.mFourierLp (d := PhaseTorusIndex d) 2 i‖ ^ 2 = 1 ^ 2 := by
    simpa using hnormsq
  rwa [sq_eq_sq₀ hnonneg zero_le_one] at hnormsq'

private theorem norm_qIndicator {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    ‖qIndicator hq hd‖ = 1 := by
  have hvolQ : volume (Q (d := d) hq) = q := volume_Q_eq_of_pos hq hd
  have hvolQ_real : volume.real (Q (d := d) hq) = q := by
    simpa [MeasureTheory.Measure.real_def] using congrArg ENNReal.toReal hvolQ
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [qIndicator,
    MeasureTheory.norm_indicatorConstLp (hp_ne_zero := by norm_num) (hp_ne_top := by simp)]
  have hsqrt :
      (volume.real (Q (d := d) hq)) ^ (1 / ENNReal.toReal (2 : ENNReal)) = Real.sqrt q := by
    rw [hvolQ_real]
    simp [Real.sqrt_eq_rpow]
  rw [hsqrt, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
  · field_simp [Real.sqrt_ne_zero'.2 hq_pos]
  · exact Real.sqrt_pos.2 hq_pos

private theorem integrableOn_zakRaw_rectangle {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    IntegrableOn (zakRaw hq f) (Q hq ×ˢ Qdual hq) volume := by
  have hcont : Continuous (zakRaw hq f) := (zakRaw_contDiff hq f).continuous
  have hbox :
      IntegrableOn (zakRaw hq f) (qClosedBox (d := d) hq ×ˢ qDualClosedBox (d := d) hq) volume := by
    exact hcont.continuousOn.integrableOn_compact
      ((isCompact_qClosedBox hq).prod (isCompact_qDualClosedBox hq))
  refine hbox.mono_set ?_
  intro p hp
  exact ⟨Q_subset_qClosedBox hq hp.1, Qdual_subset_qDualClosedBox hq hp.2⟩

private theorem integral_zakTorus_eq_integral_zakRaw_rectangle {d q : ℕ} (hq : 0 < q)
    (f : SchwartzMap (RealCoord d) ℂ) :
    ∫ z : PhaseTorus d, zakTorus hq f z ∂ phaseTorusMeasure d =
      ∫ p in (Q hq ×ˢ Qdual hq), zakRaw hq f p := by
  have htorus_int : Integrable (zakTorus hq f) (phaseTorusMeasure d) := by
    have hmem : MeasureTheory.MemLp (zakTorus hq f) 1 (phaseTorusMeasure d) :=
      (zakTorus_memLp hq f).mono_exponent (μ := phaseTorusMeasure d) (p := (1 : ENNReal))
        (q := (2 : ENNReal)) (by norm_num)
    simpa [MeasureTheory.memLp_one_iff_integrable] using hmem
  have hrect_int := integrableOn_zakRaw_rectangle hq f
  have hsrect : MeasurableSet ((Q (d := d) hq) ×ˢ Qdual (d := d) hq) :=
    (measurableSet_Q hq).prod (measurableSet_Qdual hq)
  apply Complex.ext
  · calc
      Complex.re (∫ z : PhaseTorus d, zakTorus hq f z ∂ phaseTorusMeasure d) =
          ∫ z : PhaseTorus d, Complex.re (zakTorus hq f z) ∂ phaseTorusMeasure d := by
            simpa using (integral_re htorus_int).symm
      _ = ∫ p in (Q hq ×ˢ Qdual hq), Complex.re (zakTorus hq f (phaseToTorus hq p)) := by
            simpa using
              phaseToTorus_measurePreserving hq
                (fun z : PhaseTorus d => Complex.re (zakTorus hq f z)) htorus_int.re
      _ = ∫ p in (Q hq ×ˢ Qdual hq), Complex.re (zakRaw hq f p) := by
            refine MeasureTheory.setIntegral_congr_ae hsrect ?_
            refine Filter.Eventually.of_forall ?_
            intro p hp
            simpa using congrArg Complex.re
              (zakTorus_comp_phaseToTorus_of_mem_fundamental hq f hp)
      _ = Complex.re (∫ p in (Q hq ×ˢ Qdual hq), zakRaw hq f p) := by
            simpa using (integral_re hrect_int)
  · calc
      Complex.im (∫ z : PhaseTorus d, zakTorus hq f z ∂ phaseTorusMeasure d) =
          ∫ z : PhaseTorus d, Complex.im (zakTorus hq f z) ∂ phaseTorusMeasure d := by
            simpa using (integral_im htorus_int).symm
      _ = ∫ p in (Q hq ×ˢ Qdual hq), Complex.im (zakTorus hq f (phaseToTorus hq p)) := by
            simpa using
              phaseToTorus_measurePreserving hq
                (fun z : PhaseTorus d => Complex.im (zakTorus hq f z)) htorus_int.im
      _ = ∫ p in (Q hq ×ˢ Qdual hq), Complex.im (zakRaw hq f p) := by
            refine MeasureTheory.setIntegral_congr_ae hsrect ?_
            refine Filter.Eventually.of_forall ?_
            intro p hp
            simpa using congrArg Complex.im
              (zakTorus_comp_phaseToTorus_of_mem_fundamental hq f hp)
      _ = Complex.im (∫ p in (Q hq ×ˢ Qdual hq), zakRaw hq f p) := by
            simpa using (integral_im hrect_int)

private theorem inner_qIndicator_eq_integral {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    @inner ℂ _ _ (qIndicator hq hd) (f.toLp 2 MeasureTheory.volume) =
      ∫ x in Q hq, (Real.sqrt q : ℂ)⁻¹ * f x := by
  unfold qIndicator
  rw [MeasureTheory.L2.inner_indicatorConstLp_eq_setIntegral_inner (𝕜 := ℂ)
    (f := f.toLp 2 MeasureTheory.volume) (hs := measurableSet_Q hq)
    (c := (Real.sqrt q : ℂ)⁻¹)]
  refine MeasureTheory.setIntegral_congr_ae (measurableSet_Q hq) ?_
  filter_upwards [f.coeFn_toLp (p := (2 : ENNReal)) (μ := MeasureTheory.volume)] with x hx hxs
  simp [RCLike.inner_apply, hx, mul_comm]

private noncomputable def rectCharacterMulZakL2Aux {d q : ℕ} (_hq : 0 < q)
    (nm : PhaseIntIndex d) (F : ZakCodomain d) : ZakCodomain d :=
  let χ : MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
    ContinuousMap.toLp (E := ℂ) (p := ⊤)
      (μ := phaseTorusMeasure d) ℂ
      (UnitAddTorus.mFourier (phaseIntIndexEquiv nm))
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
    (2 : ENNReal) (2 : ENNReal) χ) F

private theorem rectCharacterMulZakL2Aux_ae_eq {d q : ℕ} (hq : 0 < q)
    (nm : PhaseIntIndex d) (F : ZakCodomain d) :
    (rectCharacterMulZakL2Aux hq nm F : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z => rectCharacter nm z * (F : PhaseTorus d → ℂ) z := by
  let χ : MeasureTheory.Lp ℂ ⊤
      (phaseTorusMeasure d) :=
    ContinuousMap.toLp (E := ℂ) (p := ⊤)
      (μ := phaseTorusMeasure d) ℂ
      (UnitAddTorus.mFourier (phaseIntIndexEquiv nm))
  have hmul :
      rectCharacterMulZakL2Aux hq nm F = χ • F := by
    rfl
  rw [hmul]
  have hχ : (χ : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] rectCharacter nm := by
    simpa [χ, rectCharacter] using
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := ⊤)
        (μ := phaseTorusMeasure d) (𝕜 := ℂ)
        (UnitAddTorus.mFourier (phaseIntIndexEquiv nm)))
  have hsmul :
      ((χ • F : ZakCodomain d) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
        fun z => χ z * (F : PhaseTorus d → ℂ) z := by
    simpa using MeasureTheory.Lp.coeFn_lpSMul χ F
  refine hsmul.trans ?_
  filter_upwards [hχ] with z hzχ
  simp [hzχ]

private theorem zakL2ForwardLI_timeFreqShiftAux {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (n m : Fin d → ℤ) (f : SignalSpace d) :
    zakL2ForwardLI hq hd
        (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) f) =
      rectCharacterMulZakL2Aux hq (n, m) (zakL2ForwardLI hq hd f) := by
  let p : SignalSpace d → Prop := fun f =>
    zakL2ForwardLI hq hd
        (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) f) =
      rectCharacterMulZakL2Aux hq (n, m) (zakL2ForwardLI hq hd f)
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · change Continuous
        (fun y =>
          zakL2ForwardLI hq hd
            (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) y))
      exact (zakL2ForwardLI hq hd).continuous.comp
        (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m)).continuous
    · change Continuous
        (fun y => rectCharacterMulZakL2Aux hq (n, m) (zakL2ForwardLI hq hd y))
      let χ : MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
        ContinuousMap.toLp (E := ℂ) (p := ⊤)
          (μ := phaseTorusMeasure d) ℂ
          (UnitAddTorus.mFourier (phaseIntIndexEquiv (n, m)))
      have hcont : Continuous
          (fun y =>
            ((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
              (2 : ENNReal) (2 : ENNReal) χ) (zakL2ForwardLI hq hd y)) :=
        (((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
          (2 : ENNReal) (2 : ENNReal) χ).continuous.comp
          (zakL2ForwardLI hq hd).continuous)
      simpa [rectCharacterMulZakL2Aux, χ] using hcont
  · intro g
    dsimp [p]
    rw [← timeFreqShiftSchwartz_toLp (lambdaOfInt hq n) (muOfInt hq m) g]
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    refine (zakL2ForwardLI_ae_eq_zakTorus hq hd
      (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) g)).trans ?_
    have hz :
        zakTorus hq (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) g) =
          fun z => rectCharacter (n, m) z * zakTorus hq g z :=
      zakTorus_timeFreqShift_eq_rectCharacter_mul hq g n m
    have hbase :
        (fun z => rectCharacter (n, m) z * zakTorus hq g z) =ᵐ[phaseTorusMeasure d]
          fun z => rectCharacter (n, m) z *
            ((zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
              PhaseTorus d → ℂ) z := by
      filter_upwards [zakL2ForwardLI_ae_eq_zakTorus hq hd g] with z hz'
      simp [hz']
    exact (Filter.EventuallyEq.of_eq hz).trans
      (hbase.trans
        (rectCharacterMulZakL2Aux_ae_eq hq (n, m)
          (zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume))).symm)

private theorem inner_rectCharacterLp_zero_eq_inner_qIndicator {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    @inner ℂ _ _
        (rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)))
        (zakL2ForwardLI hq hd (f.toLp 2 MeasureTheory.volume)) =
      @inner ℂ _ _ (qIndicator hq hd) (f.toLp 2 MeasureTheory.volume) := by
  calc
    @inner ℂ _ _
        (rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)))
        (zakL2ForwardLI hq hd (f.toLp 2 MeasureTheory.volume)) =
      ∫ z : PhaseTorus d,
        ((zakL2ForwardLI hq hd (f.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
          PhaseTorus d → ℂ) z ∂ phaseTorusMeasure d := by
        rw [rectCharacterLp_zero_eq_indicatorConstLp_univ, ← MeasureTheory.setIntegral_univ]
        exact MeasureTheory.L2.inner_indicatorConstLp_one (𝕜 := ℂ)
          MeasurableSet.univ (measure_ne_top (phaseTorusMeasure d) Set.univ)
          (zakL2ForwardLI hq hd (f.toLp 2 MeasureTheory.volume))
    _ = ∫ z : PhaseTorus d, zakTorus hq f z ∂ phaseTorusMeasure d := by
          refine integral_congr_ae ?_
          exact zakL2ForwardLI_ae_eq_zakTorus hq hd f
    _ = ∫ p in (Q hq ×ˢ Qdual hq), zakRaw hq f p := by
          exact integral_zakTorus_eq_integral_zakRaw_rectangle hq f
    _ = ∫ x in Q hq, ∫ ω in Qdual hq, zakRaw hq f (x, ω) := by
          exact setIntegral_prod (zakRaw hq f) (integrableOn_zakRaw_rectangle hq f)
    _ = ∫ x in Q hq, (Real.sqrt q : ℂ)⁻¹ * f x := by
          refine MeasureTheory.setIntegral_congr_fun (measurableSet_Q hq) ?_
          intro x hx
          exact integral_zakRaw_section_eq_inv_sqrt_mul hq hd f x
    _ = @inner ℂ _ _ (qIndicator hq hd) (f.toLp 2 MeasureTheory.volume) := by
          symm
          exact inner_qIndicator_eq_integral hq hd f

set_option maxHeartbeats 590000 in
-- The orthogonal-projection argument expands several `Lp`/range coercions and needs extra heartbeats.
private theorem zakL2ForwardLI_qIndicator_eq_rectCharacterLp_zero {d q : ℕ} (hq : 0 < q)
    (hd : 0 < d) :
    zakL2ForwardLI hq hd (qIndicator hq hd) =
      rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)) := by
  let χ0 : ZakCodomain d := rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))
  let y : ZakCodomain d := zakL2ForwardLI hq hd (qIndicator hq hd)
  let diff : ZakCodomain d := χ0 - y
  have horth : ∀ g : SignalSpace d, @inner ℂ _ _ diff (zakL2ForwardLI hq hd g) = 0 := by
    intro g
    let p : SignalSpace d → Prop := fun u =>
      @inner ℂ _ _ diff (zakL2ForwardLI hq hd u) = 0
    apply DenseRange.induction_on (p := p)
      (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
        (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top) g
    · apply isClosed_eq
      · change Continuous fun u => @inner ℂ _ _ diff (zakL2ForwardLI hq hd u)
        exact ((innerSL ℂ diff).continuous.comp (zakL2ForwardLI hq hd).continuous)
      · exact continuous_const
    · intro s
      dsimp [p, diff, χ0, y]
      have hχ := inner_rectCharacterLp_zero_eq_inner_qIndicator hq hd s
      have hy :
          @inner ℂ _ _
              (zakL2ForwardLI hq hd (qIndicator hq hd))
              (zakL2ForwardLI hq hd (s.toLp 2 MeasureTheory.volume)) =
            @inner ℂ _ _ (qIndicator hq hd) (s.toLp 2 MeasureTheory.volume) := by
          exact
            (zakL2ForwardLI hq hd).inner_map_map (qIndicator hq hd)
              (s.toLp 2 MeasureTheory.volume)
      rw [inner_sub_left, hχ, hy, sub_self]
  have hy_diff : @inner ℂ _ _ y diff = 0 := by
    have hdiff_y : @inner ℂ _ _ diff y = 0 := by
      simpa [y] using horth (qIndicator hq hd)
    exact (inner_eq_zero_symm.mp hdiff_y)
  have hpyth :
      ‖χ0‖ ^ 2 = ‖y‖ ^ 2 + ‖diff‖ ^ 2 := by
    simpa [pow_two, χ0, y, diff, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y diff hy_diff)
  have hχnorm : ‖χ0‖ = 1 := by simpa [χ0] using norm_rectCharacterLp_zero (d := d)
  have hynorm : ‖y‖ = 1 := by
    calc
      ‖y‖ = ‖qIndicator hq hd‖ := by
        change ‖(zakL2ForwardLI hq hd) (qIndicator hq hd)‖ = ‖qIndicator hq hd‖
        exact (zakL2ForwardLI hq hd).norm_map (qIndicator hq hd)
      _ = 1 := norm_qIndicator hq hd
  have hdiff_sq : ‖diff‖ ^ 2 = 0 := by
    nlinarith [hpyth, hχnorm, hynorm]
  have hdiff_norm : ‖diff‖ = 0 := by
    nlinarith [hdiff_sq, norm_nonneg diff]
  have hdiff_zero : diff = 0 := norm_eq_zero.mp hdiff_norm
  have hyχ : y = χ0 := by
    exact (sub_eq_zero.mp (by simpa [diff] using hdiff_zero)).symm
  simpa [χ0, y] using hyχ

private theorem rectCharacterMulZakL2Aux_zero {d q : ℕ} (hq : 0 < q) (nm : PhaseIntIndex d) :
    rectCharacterMulZakL2Aux hq nm
        (rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))) =
      rectCharacterLp (d := d) nm := by
  apply Subtype.ext
  apply MeasureTheory.AEEqFun.ext
  refine ((rectCharacterMulZakL2Aux_ae_eq hq nm
      (rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ)))).trans ?_).trans
    (rectCharacterLp_ae_eq nm).symm
  filter_upwards [rectCharacterLp_zero_ae_eq_one (d := d)] with z hz
  simp [hz]

private theorem rectCharacterLp_mem_range {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (nm : PhaseIntIndex d) :
    rectCharacterLp (d := d) nm ∈ (zakL2ForwardLI hq hd).toContinuousLinearMap.range := by
  rcases nm with ⟨n, m⟩
  refine ⟨timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) (qIndicator hq hd), ?_⟩
  calc
    zakL2ForwardLI hq hd (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) (qIndicator hq hd)) =
        rectCharacterMulZakL2Aux hq (n, m) (zakL2ForwardLI hq hd (qIndicator hq hd)) :=
      zakL2ForwardLI_timeFreqShiftAux hq hd n m (qIndicator hq hd)
    _ = rectCharacterMulZakL2Aux hq (n, m)
        (rectCharacterLp (d := d) ((0 : Fin d → ℤ), (0 : Fin d → ℤ))) := by
          rw [zakL2ForwardLI_qIndicator_eq_rectCharacterLp_zero hq hd]
    _ = rectCharacterLp (d := d) (n, m) := rectCharacterMulZakL2Aux_zero hq (n, m)

private theorem zakL2Forward_surjective {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    Function.Surjective (zakL2ForwardLI hq hd) := by
  let U : SignalSpace d →L[ℂ] ZakCodomain d := (zakL2ForwardLI hq hd).toContinuousLinearMap
  have hchars :
      Set.range (rectCharacterLp (d := d)) ⊆ U.range := by
    rintro _ ⟨nm, rfl⟩
    exact rectCharacterLp_mem_range hq hd nm
  have hspan :
      Submodule.span ℂ (Set.range (rectCharacterLp (d := d))) ≤ U.range :=
    Submodule.span_le.mpr hchars
  have hdense : U.range.topologicalClosure = ⊤ := by
    refine top_unique ?_
    have hmono := Submodule.topologicalClosure_mono hspan
    simpa [rectCharacter_span_dense] using hmono
  have hanti : ∃ c, AntilipschitzWith c U := by
    exact ⟨1, (zakL2ForwardLI hq hd).isometry.antilipschitz⟩
  have hbij :=
    (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz U).2
      ⟨hdense, hanti⟩
  exact hbij.surjective

/-- Unitary `L²` extension of the Schwartz-level Zak transform.

The construction has three layers:

1. Define a `ℂ`-linear map `zakSchwartz : SchwartzMap (RealCoord d) ℂ →ₗ[ℂ]
   ZakCodomain d` sending `f ↦ (zakTorus hq f).toLp 2 volume` (requires
   `zakTorus hq f` to be `L²`; follows from the rectangular-fundamental-
   domain integrability of `zakRaw hq f` over `Q × Qdual`).
2. Show `zakSchwartz` is `‖·‖`-preserving on the Schwartz → `L²` coercion
   (Parseval-on-the-rectangle; equivalently, orthonormality of
   `{rectCharacter (n, m)}` times unitarity of the lattice Fourier sum).
3. Extend the forward map from the dense Schwartz image in `SignalSpace d`
   to all of `SignalSpace d` using the dense-extension API for continuous
   linear maps (`LinearMap.extendOfNorm` / `ContinuousLinearMap.extend`),
   not `LinearIsometry.extend`. Once the extended map is shown surjective
   (via density of the image, obtained from `rectCharacter_span_dense`
   transported through step (2)), upgrade it to a
   `LinearIsometryEquiv`.

Implemented route:

1. `zakL2ForwardCLM` extends the Schwartz-side forward Zak map along the
   dense Schwartz-to-`L²` coercion using `extendOfNorm`.
2. `zakL2ForwardLI` packages the resulting norm-preserving extension as a
   `LinearIsometry`.
3. `zakL2Forward_surjective` proves surjectivity by showing the image
   contains the rectangle-character ONB and hence has dense, closed range.
4. `zakL2` is then obtained from `LinearIsometryEquiv.ofSurjective`. -/
noncomputable def zakL2 {d q : ℕ} (hq : 0 < q) (hd : 0 < d) :
    SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d :=
  LinearIsometryEquiv.ofSurjective (zakL2ForwardLI hq hd) (zakL2Forward_surjective hq hd)

/-! ### Public theorem block B: agreement with Schwartz-level transform -/

theorem zakL2_eq_zakTorus_ae {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SchwartzMap (RealCoord d) ℂ) :
    (zakL2 (d := d) (q := q) hq hd (f.toLp 2 MeasureTheory.volume) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d] zakTorus hq f := by
  simpa [zakL2, LinearIsometryEquiv.coe_ofSurjective] using
    zakL2ForwardLI_ae_eq_zakTorus hq hd f

/-! ### Public theorem block C: intertwining on `L²` -/

/-- Pointwise multiplication of the rectangular torus character `rectCharacter (n, m)`
against an `L²(PhaseTorus d)` function.

This is **not** a new operator: it is multiplication by a bounded torus
character. We realize the character as an `L∞` element via
`ContinuousMap.toLp (p := ∞)` and then use Mathlib's heterogeneous
`Lp∞ * L² → L²` scalar multiplication. -/
noncomputable def rectCharacterMulZakL2 {d q : ℕ} (_hq : 0 < q)
    (nm : PhaseIntIndex d) (F : ZakCodomain d) : ZakCodomain d :=
  let χ : MeasureTheory.Lp ℂ ⊤
      (phaseTorusMeasure d) :=
    ContinuousMap.toLp (E := ℂ) (p := ⊤)
      (μ := phaseTorusMeasure d) ℂ
      (UnitAddTorus.mFourier (phaseIntIndexEquiv nm))
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
    (2 : ENNReal) (2 : ENNReal) χ) F

theorem rectCharacterMulZakL2_ae_eq {d q : ℕ} (hq : 0 < q)
    (nm : PhaseIntIndex d) (F : ZakCodomain d) :
    (rectCharacterMulZakL2 hq nm F : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z => rectCharacter nm z * (F : PhaseTorus d → ℂ) z := by
  let χ : MeasureTheory.Lp ℂ ⊤
      (phaseTorusMeasure d) :=
    ContinuousMap.toLp (E := ℂ) (p := ⊤)
      (μ := phaseTorusMeasure d) ℂ
      (UnitAddTorus.mFourier (phaseIntIndexEquiv nm))
  have hmul :
      rectCharacterMulZakL2 hq nm F =
        χ • F := by
    rfl
  rw [hmul]
  have hχ : (χ : PhaseTorus d → ℂ) =ᵐ[phaseTorusMeasure d] rectCharacter nm := by
    simpa [χ, rectCharacter] using
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := ⊤)
        (μ := phaseTorusMeasure d) (𝕜 := ℂ)
        (UnitAddTorus.mFourier (phaseIntIndexEquiv nm)))
  have hsmul :
      ((χ • F : ZakCodomain d) : PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
        fun z => χ z * (F : PhaseTorus d → ℂ) z := by
    simpa using MeasureTheory.Lp.coeFn_lpSMul χ F
  refine hsmul.trans ?_
  filter_upwards [hχ] with z hzχ
  simp [hzχ]

private theorem zakL2ForwardLI_timeFreqShift {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (n m : Fin d → ℤ) (f : SignalSpace d) :
    zakL2ForwardLI hq hd
        (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) f) =
      rectCharacterMulZakL2 hq (n, m) (zakL2ForwardLI hq hd f) := by
  let p : SignalSpace d → Prop := fun f =>
    zakL2ForwardLI hq hd
        (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) f) =
      rectCharacterMulZakL2 hq (n, m) (zakL2ForwardLI hq hd f)
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · change Continuous
        (fun y =>
          zakL2ForwardLI hq hd
            (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) y))
      exact (zakL2ForwardLI hq hd).continuous.comp
        (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m)).continuous
    · change Continuous
        (fun y => rectCharacterMulZakL2 hq (n, m) (zakL2ForwardLI hq hd y))
      let χ : MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) :=
        ContinuousMap.toLp (E := ℂ) (p := ⊤)
          (μ := phaseTorusMeasure d) ℂ
          (UnitAddTorus.mFourier (phaseIntIndexEquiv (n, m)))
      have hcont : Continuous
          (fun y =>
            ((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
              (2 : ENNReal) (2 : ENNReal) χ) (zakL2ForwardLI hq hd y)) :=
        (((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
          (2 : ENNReal) (2 : ENNReal) χ).continuous.comp
          (zakL2ForwardLI hq hd).continuous)
      simpa [rectCharacterMulZakL2, χ] using hcont
  · intro g
    dsimp [p]
    rw [← timeFreqShiftSchwartz_toLp (lambdaOfInt hq n) (muOfInt hq m) g]
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    refine (zakL2ForwardLI_ae_eq_zakTorus hq hd
      (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) g)).trans ?_
    have hz :
        zakTorus hq (timeFreqShiftSchwartz (lambdaOfInt hq n) (muOfInt hq m) g) =
          fun z => rectCharacter (n, m) z * zakTorus hq g z :=
      zakTorus_timeFreqShift_eq_rectCharacter_mul hq g n m
    have hbase :
        (fun z => rectCharacter (n, m) z * zakTorus hq g z) =ᵐ[phaseTorusMeasure d]
          fun z => rectCharacter (n, m) z *
            ((zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
              PhaseTorus d → ℂ) z := by
      filter_upwards [zakL2ForwardLI_ae_eq_zakTorus hq hd g] with z hz'
      simp [hz']
    exact (Filter.EventuallyEq.of_eq hz).trans
      (hbase.trans
        (rectCharacterMulZakL2_ae_eq hq (n, m)
          (zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume))).symm)

theorem zakL2_timeFreqShift {d q : ℕ} (hq : 0 < q) (hd : 0 < d) (n m : Fin d → ℤ)
    (f : SignalSpace d) :
    zakL2 hq hd (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) f)
      = rectCharacterMulZakL2 hq (n, m) (zakL2 hq hd f) := by
  simpa [zakL2, LinearIsometryEquiv.coe_ofSurjective] using
    zakL2ForwardLI_timeFreqShift hq hd n m f

private theorem zakL2ForwardLI_timeFreqShift_real {d : ℕ} (hd : 0 < d)
    (x ω : RealCoord d) (f : SignalSpace d) :
    zakL2ForwardLI (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (timeFreqShiftL2 x ω f) =
      realShiftZakL2 x ω
        (zakL2ForwardLI (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let p : SignalSpace d → Prop := fun f =>
    zakL2ForwardLI hq hd (timeFreqShiftL2 x ω f) =
      realShiftZakL2 x ω (zakL2ForwardLI hq hd f)
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := RealCoord d) (F := ℂ)
      (p := 2) (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · change Continuous fun y : SignalSpace d =>
        zakL2ForwardLI hq hd (timeFreqShiftL2 x ω y)
      exact (zakL2ForwardLI hq hd).continuous.comp (timeFreqShiftL2 x ω).continuous
    · change Continuous fun y : SignalSpace d =>
        realShiftZakL2 x ω (zakL2ForwardLI hq hd y)
      let c : PhaseTorus d := phaseToTorus hq (x, ω)
      let χ : MeasureTheory.Lp ℂ ⊤ (phaseTorusMeasure d) := zakRealShiftMultiplierLp x ω
      have hcont : Continuous fun y : SignalSpace d =>
          ((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
            (2 : ENNReal) (2 : ENNReal) χ)
            (phaseTorusSubLI c (zakL2ForwardLI hq hd y)) :=
        (((ContinuousLinearMap.mul ℂ ℂ).holderL (phaseTorusMeasure d) (⊤ : ENNReal)
          (2 : ENNReal) (2 : ENNReal) χ).continuous.comp
          ((phaseTorusSubLI c).continuous.comp (zakL2ForwardLI hq hd).continuous))
      simpa [realShiftZakL2, χ, c, hq] using hcont
  · intro g
    dsimp [p]
    rw [← timeFreqShiftSchwartz_toLp x ω g]
    apply Subtype.ext
    apply MeasureTheory.AEEqFun.ext
    refine (zakL2ForwardLI_ae_eq_zakTorus hq hd (timeFreqShiftSchwartz x ω g)).trans ?_
    have hz :
        zakTorus hq (timeFreqShiftSchwartz x ω g) =
          fun z : PhaseTorus d =>
            zakRealShiftMultiplier x ω z *
              zakTorus hq g (z - phaseToTorus hq (x, ω)) :=
      zakTorus_timeFreqShift_real_eq_realShiftMultiplier g x ω
    let c : PhaseTorus d := phaseToTorus hq (x, ω)
    have hsub :
        (fun z : PhaseTorus d =>
            ((zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
              PhaseTorus d → ℂ) (z - c))
          =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d => zakTorus hq g (z - c) :=
      (phaseTorus_sub_measurePreserving c).quasiMeasurePreserving.ae_eq
        (zakL2ForwardLI_ae_eq_zakTorus hq hd g)
    have hbase :
        (fun z : PhaseTorus d =>
            zakRealShiftMultiplier x ω z * zakTorus hq g (z - c))
          =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d =>
          zakRealShiftMultiplier x ω z *
            ((zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume) : ZakCodomain d) :
              PhaseTorus d → ℂ) (z - c) := by
      filter_upwards [hsub] with z hz'
      simp [hz']
    exact (Filter.EventuallyEq.of_eq hz).trans
      (hbase.trans
        (realShiftZakL2_ae_eq x ω
          (zakL2ForwardLI hq hd (g.toLp 2 MeasureTheory.volume))).symm)

theorem zakL2_timeFreqShift_real {d : ℕ} (hd : 0 < d) (x ω : RealCoord d)
    (f : SignalSpace d) :
    zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd (timeFreqShiftL2 x ω f) =
      realShiftZakL2 x ω
        (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f) := by
  simpa [zakL2, LinearIsometryEquiv.coe_ofSurjective] using
    zakL2ForwardLI_timeFreqShift_real hd x ω f

theorem zakL2_timeFreqShift_real_ae_eq {d : ℕ} (hd : 0 < d) (x ω : RealCoord d)
    (f : SignalSpace d) :
    ((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd
        (timeFreqShiftL2 x ω f) : ZakCodomain d) : PhaseTorus d → ℂ)
      =ᵐ[phaseTorusMeasure d]
        fun z =>
          zakRealShiftMultiplier x ω z *
            ((zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f :
                ZakCodomain d) : PhaseTorus d → ℂ)
              (z - phaseToTorus (d := d) (q := 1)
                (show 0 < (1 : ℕ) by norm_num) (x, ω)) := by
  rw [zakL2_timeFreqShift_real hd x ω f]
  exact realShiftZakL2_ae_eq x ω
    (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd f)

/-! ### Public theorem block D: transport of frame coefficients -/

theorem inner_zakL2_eq_frame_coefficient {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f : SignalSpace d) (h : SchwartzMap (RealCoord d) ℂ)
    (n m : Fin d → ℤ) :
    @inner ℂ _ _ (zakL2 hq hd f)
        (rectCharacterMulZakL2 hq (n, m) (zakL2 hq hd (h.toLp 2 MeasureTheory.volume)))
      = @inner ℂ _ _ f
          (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m)
            (h.toLp 2 MeasureTheory.volume)) := by
  rw [← zakL2_timeFreqShift hq hd n m (h.toLp 2 MeasureTheory.volume)]
  rw [← LinearIsometryEquiv.inner_map_map (zakL2 hq hd) f
    (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) (h.toLp 2 MeasureTheory.volume))]

theorem inner_zakL2_eq_l2_frame_coefficient {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (f g : SignalSpace d) (n m : Fin d → ℤ) :
    @inner ℂ _ _ (zakL2 hq hd f)
        (rectCharacterMulZakL2 hq (n, m) (zakL2 hq hd g)) =
      @inner ℂ _ _ f (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) g) := by
  rw [← zakL2_timeFreqShift hq hd n m g]
  rw [← LinearIsometryEquiv.inner_map_map (zakL2 hq hd) f
    (timeFreqShiftL2 (lambdaOfInt hq n) (muOfInt hq m) g)]

end Common
end SchwartzGaborFrames
