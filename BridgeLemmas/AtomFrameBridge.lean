/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.CZBridge
import SchwartzGaborFrames.Common.Frames

/-!
# Bridges for public frame and atom predicates

This file connects the reader-facing frame and time-frequency-shift predicates to the internal
Hilbert-frame and `timeFreqShiftL2` API.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

open SchwartzGaborFrames.Comparator

private theorem common_modulationPhase_eq_modulationPhase {d : ℕ}
  (ω t : RealCoord d) :
    SchwartzGaborFrames.Common.modulationPhase ω t = modulationPhase ω t := by
  unfold SchwartzGaborFrames.Common.modulationPhase modulationPhase phase
  simp [SchwartzGaborFrames.Common.dotProduct, _root_.dotProduct]
  ring_nf

/-- The public frame predicate is the internal generic Hilbert-frame predicate specialized to
`SignalSpace d`. -/
theorem isFrame_iff_common {ι : Type*} [Countable ι] {d : ℕ}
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

/--
The public representative-level statement that `h = π(x,ω)f` is equal to the internal `L²`
time-frequency-shift operator.
-/
theorem eq_timeFreqShiftL2_of_isTimeFrequencyShiftOf {d : ℕ}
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
      common_modulationPhase_eq_modulationPhase, modulationPhase, ht]
  have hcanon :=
    SchwartzGaborFrames.Common.timeFreqShiftL2_eq_fun x ω
      (by simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using f)
  exact hh.symm.trans (hfun.trans (by
    simpa [SignalSpace, SchwartzGaborFrames.Common.SignalSpace] using hcanon.symm))

/-- The internal canonical `L²` time-frequency-shift atom satisfies the public representative
predicate. -/
theorem isTimeFrequencyShiftOf_timeFreqShiftL2 {d : ℕ}
    (x ω : RealCoord d) (f : SignalSpace d) :
    IsTimeFrequencyShiftOf x ω f
      (SchwartzGaborFrames.Common.timeFreqShiftL2 x ω f) := by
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
      common_modulationPhase_eq_modulationPhase, modulationPhase]
  rw [hfun]
  exact hcanon.symm

/-- Any public Gabor atom family is equal to the canonical internal `timeFreqShiftL2` family. -/
theorem atoms_eq_timeFreqShiftL2_of_mem_gaborSystem {d r : ℕ}
    {Λ : PhaseSubgroup d} {g : Fin r → SignalSpace d}
    {atoms : GaborIndex r Λ → SignalSpace d}
    (hatoms : atoms ∈ GaborSystem Λ g) :
    atoms =
      fun i : GaborIndex r Λ =>
        SchwartzGaborFrames.Common.timeFreqShiftL2 (phasePointOfIndex i).1
          (phasePointOfIndex i).2 (g i.1) := by
  funext i
  exact eq_timeFreqShiftL2_of_isTimeFrequencyShiftOf (hatoms i)

end SchwartzGaborFrames.BridgeLemmas

end
