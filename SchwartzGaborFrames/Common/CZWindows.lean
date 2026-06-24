/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.ZakTransformL2
import SchwartzGaborFrames.Common.TwistedPeriodicity

/-!
# Common/CZWindows

Local bundled version of the manuscript's class `C_Z(ℝ^d)`.

Mathlib does not define `C_Z` or the Zak transform.  The project therefore uses this structure:
an `L²` signal together with a continuous scalar Zak-quasiperiodic representative which agrees
a.e. with the local `zakL2` representative on the standard (`q = 1`) phase torus.

Preservation under time-frequency shifts is proved from the standard `q = 1` Zak transform
intertwining law and the representative-level quasiperiodicity.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex MeasureTheory ENNReal

/-- The local project representation of a window with continuous Zak transform. -/
structure CZWindow (d : ℕ) where
  toSignal : SignalSpace d
  Z : PhaseSpace d → ℂ
  continuous_Z : Continuous Z
  quasiperiodic_Z : IsZakQuasiperiodic Z
  zak_ae_eq :
    ∀ hd : 0 < d,
      (zakL2 (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) hd toSignal :
          PhaseTorus d → ℂ)
        =ᵐ[phaseTorusMeasure d]
          fun z => Z (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z)

namespace CZWindow

instance {d : ℕ} : Coe (CZWindow d) (SignalSpace d) where
  coe g := g.toSignal

@[ext]
theorem ext {d : ℕ} {g h : CZWindow d}
    (htoSignal : g.toSignal = h.toSignal) (hZ : g.Z = h.Z) : g = h := by
  cases g
  cases h
  simp only at htoSignal hZ
  subst htoSignal
  subst hZ
  rfl

noncomputable instance {d : ℕ} : Zero (CZWindow d) where
  zero :=
    { toSignal := 0
      Z := 0
      continuous_Z := continuous_const
      quasiperiodic_Z := by
        intro n m p
        simp
      zak_ae_eq := by
        intro hd
        let hq : 0 < (1 : ℕ) := by norm_num
        have hmap :
            zakL2 (d := d) (q := 1) hq hd (0 : SignalSpace d) = 0 := by
          exact map_zero (zakL2 (d := d) (q := 1) hq hd)
        rw [hmap]
        simpa using
          (MeasureTheory.Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
            (μ := phaseTorusMeasure d)) }

noncomputable instance {d : ℕ} : Add (CZWindow d) where
  add g h :=
    { toSignal := g.toSignal + h.toSignal
      Z := fun p => g.Z p + h.Z p
      continuous_Z := g.continuous_Z.add h.continuous_Z
      quasiperiodic_Z := by
        intro n m p
        change g.Z (phaseShift n m p) + h.Z (phaseShift n m p) =
          twistPhase n p.2 * (g.Z p + h.Z p)
        rw [g.quasiperiodic_Z n m p, h.quasiperiodic_Z n m p]
        ring
      zak_ae_eq := by
        intro hd
        let hq : 0 < (1 : ℕ) := by norm_num
        have hmap :
            zakL2 (d := d) (q := 1) hq hd (g.toSignal + h.toSignal) =
              zakL2 (d := d) (q := 1) hq hd g.toSignal +
                zakL2 (d := d) (q := 1) hq hd h.toSignal := by
          exact map_add (zakL2 (d := d) (q := 1) hq hd) g.toSignal h.toSignal
        rw [hmap]
        refine (MeasureTheory.Lp.coeFn_add
          (zakL2 (d := d) (q := 1) hq hd g.toSignal)
          (zakL2 (d := d) (q := 1) hq hd h.toSignal)).trans ?_
        filter_upwards [g.zak_ae_eq hd, h.zak_ae_eq hd] with z hgz hhz
        simp [hgz, hhz] }

noncomputable instance {d : ℕ} : SMul ℂ (CZWindow d) where
  smul c g :=
    { toSignal := c • g.toSignal
      Z := fun p => c * g.Z p
      continuous_Z := continuous_const.mul g.continuous_Z
      quasiperiodic_Z := by
        intro n m p
        change c * g.Z (phaseShift n m p) = twistPhase n p.2 * (c * g.Z p)
        rw [g.quasiperiodic_Z n m p]
        ring
      zak_ae_eq := by
        intro hd
        let hq : 0 < (1 : ℕ) := by norm_num
        have hmap :
            zakL2 (d := d) (q := 1) hq hd (c • g.toSignal) =
              c • zakL2 (d := d) (q := 1) hq hd g.toSignal := by
          exact map_smul (zakL2 (d := d) (q := 1) hq hd) c g.toSignal
        rw [hmap]
        refine (MeasureTheory.Lp.coeFn_smul c
          (zakL2 (d := d) (q := 1) hq hd g.toSignal)).trans ?_
        filter_upwards [g.zak_ae_eq hd] with z hgz
        simp [hgz, smul_eq_mul] }

@[simp]
theorem zero_toSignal {d : ℕ} : (0 : CZWindow d).toSignal = 0 :=
  rfl

@[simp]
theorem zero_Z {d : ℕ} : (0 : CZWindow d).Z = 0 :=
  rfl

@[simp]
theorem add_toSignal {d : ℕ} (g h : CZWindow d) :
    (g + h).toSignal = g.toSignal + h.toSignal :=
  rfl

@[simp]
theorem add_Z {d : ℕ} (g h : CZWindow d) :
    (g + h).Z = fun p => g.Z p + h.Z p :=
  rfl

@[simp]
theorem smul_toSignal {d : ℕ} (c : ℂ) (g : CZWindow d) :
    (c • g).toSignal = c • g.toSignal :=
  rfl

@[simp]
theorem smul_Z {d : ℕ} (c : ℂ) (g : CZWindow d) :
    (c • g).Z = fun p => c * g.Z p :=
  rfl

noncomputable instance {d : ℕ} : AddSemigroup (CZWindow d) where
  add_assoc := by
    intro f g h
    apply ext
    · simp [add_assoc]
    · funext p
      simp [add_assoc]

noncomputable instance {d : ℕ} : AddMonoid (CZWindow d) where
  zero_add := by
    intro g
    apply ext
    · simp
    · funext p
      simp
  add_zero := by
    intro g
    apply ext
    · simp
    · funext p
      simp
  nsmul := nsmulRec

noncomputable instance {d : ℕ} : AddCommMonoid (CZWindow d) where
  add_comm := by
    intro g h
    apply ext
    · simp [add_comm]
    · funext p
      simp [add_comm]

noncomputable instance {d : ℕ} : MulAction ℂ (CZWindow d) where
  one_smul := by
    intro g
    apply ext
    · simp
    · funext p
      simp
  mul_smul := by
    intro a b g
    apply ext
    · simp [mul_smul]
    · funext p
      simp [mul_assoc]

noncomputable instance {d : ℕ} : DistribMulAction ℂ (CZWindow d) where
  smul_zero := by
    intro a
    apply ext
    · simp
    · funext p
      simp
  smul_add := by
    intro a g h
    apply ext
    · simp [smul_add]
    · funext p
      simp [mul_add]

noncomputable instance {d : ℕ} : Module ℂ (CZWindow d) where
  add_smul := by
    intro a b g
    apply ext
    · simp [add_smul]
    · funext p
      simp [add_mul]
  zero_smul := by
    intro g
    apply ext
    · simp
    · funext p
      simp

/-- The expected continuous Zak representative of a shifted `C_Z` window. -/
noncomputable def shiftedZ {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) :
    PhaseSpace d → ℂ :=
  fun p => modulationPhase ω p.1 * g.Z (p.1 - x, p.2 - ω)

theorem shiftedZ_continuous {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) :
    Continuous (shiftedZ x ω g) := by
  unfold shiftedZ
  exact ((modulationPhase_contDiff ω).continuous.comp continuous_fst).mul
    (g.continuous_Z.comp (Continuous.prodMk (continuous_fst.sub continuous_const)
      (continuous_snd.sub continuous_const)))

theorem shiftedZ_quasiperiodic {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) :
    IsZakQuasiperiodic (shiftedZ x ω g) := by
  intro n m p
  unfold shiftedZ
  have hg := g.quasiperiodic_Z n m (p.1 - x, p.2 - ω)
  change modulationPhase ω (p.1 + intVec n) *
      g.Z (p.1 + intVec n - x, p.2 + intVec m - ω) =
    twistPhase n p.2 * (modulationPhase ω p.1 * g.Z (p.1 - x, p.2 - ω))
  have harg : (p.1 + intVec n - x, p.2 + intVec m - ω) =
      phaseShift n m (p.1 - x, p.2 - ω) := by
    ext i <;> simp [phaseShift, Pi.add_apply, Pi.sub_apply] <;> abel_nf
  rw [harg, hg]
  have hphase : modulationPhase ω (p.1 + intVec n) * twistPhase n (p.2 - ω) =
      twistPhase n p.2 * modulationPhase ω p.1 := by
    unfold twistPhase modulationPhase
    have hdot_mod : dotProduct ω (p.1 + intVec n) =
        dotProduct ω p.1 + dotProduct ω (intVec n) := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [Pi.add_apply]
      ring
    have hdot_twist : dotProduct (intVec n) (p.2 - ω) =
        dotProduct (intVec n) p.2 - dotProduct (intVec n) ω := by
      unfold dotProduct
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [Pi.sub_apply]
      ring
    have hcomm : dotProduct ω (intVec n) = dotProduct (intVec n) ω := by
      unfold dotProduct
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hdot_mod, hdot_twist, hcomm]
    repeat rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hphase]
  ring

theorem zakRealShiftMultiplier_mul_quasiperiodic {d : ℕ}
    (x ω : RealCoord d) (g : CZWindow d) (z : PhaseTorus d) :
    zakRealShiftMultiplier x ω z *
        g.Z (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num)
          (z - phaseToTorus (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) (x, ω))) =
      shiftedZ x ω g
        (phaseRep (d := d) (q := 1) (show 0 < (1 : ℕ) by norm_num) z) := by
  let hq : 0 < (1 : ℕ) := by norm_num
  let pz : PhaseSpace d := phaseRep hq z
  let p : PhaseSpace d := (pz.1 - x, pz.2 - ω)
  let rep : PhaseSpace d := phaseRep hq (phaseToTorus hq p)
  let n : Fin d → ℤ := phaseRepTimeShift hq p
  let m : Fin d → ℤ := phaseRepFreqShift hq p
  have htorus : phaseToTorus hq p = z - phaseToTorus hq (x, ω) := by
    simpa [p, pz, hq] using phaseToTorus_one_sub_phaseRep x ω z
  have hpShift : p = phaseShift n m rep := by
    have hp := phaseRep_phaseToTorus_eq_add hq p
    simpa [n, m, rep, phaseShift] using hp
  have hquasi : g.Z p = twistPhase n rep.2 * g.Z rep := by
    calc
      g.Z p = g.Z (phaseShift n m rep) := by rw [hpShift]
      _ = twistPhase n rep.2 * g.Z rep := g.quasiperiodic_Z n m rep
  have hrewrap : zakRealShiftRewrapPhase x ω z = twistPhase n rep.2 := by
    unfold zakRealShiftRewrapPhase
    simp [p, pz, n, rep, twistPhase]
  calc
    zakRealShiftMultiplier x ω z *
        g.Z (phaseRep hq (z - phaseToTorus hq (x, ω))) =
        (modulationPhase ω pz.1 * zakRealShiftRewrapPhase x ω z) * g.Z rep := by
          rw [← htorus]
          simp [zakRealShiftMultiplier, pz, rep]
    _ = modulationPhase ω pz.1 * (twistPhase n rep.2 * g.Z rep) := by
          rw [hrewrap]
          ring
    _ = modulationPhase ω pz.1 * g.Z p := by
          rw [← hquasi]
    _ = shiftedZ x ω g pz := by
          simp [shiftedZ, p, pz]

/-- The time-frequency shift of a `C_Z` window, with the expected continuous Zak representative. -/
noncomputable def shift {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) : CZWindow d where
  toSignal := timeFreqShiftL2 x ω g.toSignal
  Z := shiftedZ x ω g
  continuous_Z := shiftedZ_continuous x ω g
  quasiperiodic_Z := shiftedZ_quasiperiodic x ω g
  zak_ae_eq := by
    intro hd
    let hq : 0 < (1 : ℕ) := by norm_num
    let c : PhaseTorus d := phaseToTorus hq (x, ω)
    have hshift := zakL2_timeFreqShift_real_ae_eq hd x ω g.toSignal
    have hgsub :
        (fun z : PhaseTorus d =>
            ((zakL2 (d := d) (q := 1) hq hd g.toSignal : ZakCodomain d) :
              PhaseTorus d → ℂ) (z - c))
          =ᵐ[phaseTorusMeasure d]
        fun z : PhaseTorus d => g.Z (phaseRep hq (z - c)) :=
      (phaseTorus_sub_measurePreserving c).quasiMeasurePreserving.ae_eq (g.zak_ae_eq hd)
    refine hshift.trans ?_
    filter_upwards [hgsub] with z hz
    rw [hz]
    exact zakRealShiftMultiplier_mul_quasiperiodic x ω g z

theorem shift_toSignal {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) :
    (shift x ω g).toSignal = timeFreqShiftL2 x ω g.toSignal := rfl

theorem shift_Z {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) :
    (shift x ω g).Z = shiftedZ x ω g := rfl

/-- Explicit data witnessing that a time-frequency shift of a `C_Z` window is again a `C_Z`
window with the expected signal and Zak representatives. -/
structure ShiftData {d : ℕ} (x ω : RealCoord d) (g : CZWindow d) where
  shifted : CZWindow d
  toSignal_eq : shifted.toSignal = timeFreqShiftL2 x ω g.toSignal
  Z_eq :
    shifted.Z = shiftedZ x ω g

theorem ShiftData.continuous_Z {d : ℕ} {x ω : RealCoord d} {g : CZWindow d}
    (h : ShiftData x ω g) : Continuous h.shifted.Z :=
  h.shifted.continuous_Z

theorem ShiftData.quasiperiodic_Z {d : ℕ} {x ω : RealCoord d} {g : CZWindow d}
    (h : ShiftData x ω g) : IsZakQuasiperiodic h.shifted.Z :=
  h.shifted.quasiperiodic_Z

end CZWindow

end Common
end SchwartzGaborFrames
