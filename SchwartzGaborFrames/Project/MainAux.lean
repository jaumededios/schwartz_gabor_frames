/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.MainDefinitions
import SchwartzGaborFrames.Project.LambdaQ
import SchwartzGaborFrames.Project.TwistedMap
import SchwartzGaborFrames.Project.TopologicalObstruction

/-!
# Project/MainAux

Proof implementation for the final counterexample theorems.

This file is intentionally not theorem-facing. It bridges the lightweight statement surface from
`MainDefinitions` to the full project infrastructure.
-/

namespace SchwartzGaborFrames
namespace Project
namespace MainAux

open scoped Real Complex MeasureTheory ENNReal

@[simp] private theorem isRationalPhaseLattice_iff_common {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) :
    IsRationalPhaseLattice Λ ↔ Common.IsRationalPhaseLattice Λ := by
  unfold IsRationalPhaseLattice Common.IsRationalPhaseLattice
  constructor
  · intro h u v
    rcases h u v with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    simpa [SchwartzGaborFrames.Project.symplecticForm,
      SchwartzGaborFrames.Project.dotProduct, Common.symplecticForm, Common.dotProduct]
      using hr
  · intro h u v
    rcases h u v with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    simpa [SchwartzGaborFrames.Project.symplecticForm,
      SchwartzGaborFrames.Project.dotProduct, Common.symplecticForm, Common.dotProduct]
      using hr

@[simp] private theorem phaseDensity_eq_common {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d)) :
    phaseDensity Λ = Common.phaseDensity Λ := by
  rfl

@[simp] private theorem isFrame_iff_common
    {ι : Type*} [Countable ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : ι → H) :
    IsFrame v ↔ Common.IsFrame v := by
  unfold IsFrame Common.IsFrame Common.HasFrameBounds
  rfl

private theorem counterexampleLattice_eq_LambdaQ {d q : ℕ} (hq : 0 < q) :
    counterexampleLattice (d := d) (q := q) hq = Project.LambdaQ (d := d) hq := by
  unfold counterexampleLattice Project.LambdaQ Project.lambdaQPoint
  congr

private theorem counterexampleFamily_eq_lambdaQFamilySchwartz {d q : ℕ} (hq : 0 < q)
    (g : SchwartzWindow d) :
    counterexampleFamily (d := d) (q := q) hq g =
      Project.lambdaQFamilySchwartz (d := d) (q := q) hq g := by
  funext a
  have hleft :
      counterexampleFamily (d := d) (q := q) hq g a =
        (Common.timeFreqShiftSchwartz (Common.intVec a.1) (Common.muOfInt hq a.2) g).toLp
          2 MeasureTheory.volume := by
    unfold counterexampleFamily
    dsimp
    refine congrArg (fun F : SchwartzWindow d => F.toLp 2 MeasureTheory.volume) ?_
    ext t
    have hx : (fun i => (a.1 i : ℝ)) = Common.intVec a.1 := by
      funext i
      simp [Common.intVec]
    simp [SchwartzGaborFrames.Project.timeFreqShiftSchwartz,
      SchwartzGaborFrames.Project.modulationPhase,
      SchwartzGaborFrames.Project.dotProduct,
      SchwartzGaborFrames.Project.muOfInt,
      Common.timeFreqShiftSchwartz, Common.modulationPhase,
      Common.dotProduct, Common.muOfInt, hx]
  rw [hleft]
  simpa [Project.lambdaQFamilySchwartz, Project.lambdaQFamily,
      Common.gaborFamily, Project.lambdaQPoint, Common.timeFreqShiftSchwartz,
      Common.modulateSchwartz, Common.translateSchwartz, Common.intVec, Common.muOfInt] using
    (Common.timeFreqShiftSchwartz_toLp
      (x := Common.intVec a.1) (ω := Common.muOfInt hq a.2) g)

theorem no_schwartz_gabor_frame_lambdaQ {d q : ℕ} (hqd : q ≤ d) (hq2 : 2 ≤ q)
    (g : SchwartzWindow d) :
    let hq : 0 < q := by omega
    ¬ IsFrame (counterexampleFamily (d := d) (q := q) hq g) := by
  dsimp
  intro hFrame
  have hq : 0 < q := by omega
  have hFrameLocal :
      IsFrame (Project.lambdaQFamilySchwartz (d := d) (q := q) hq g) := by
    simpa [counterexampleFamily_eq_lambdaQFamilySchwartz hq g] using hFrame
  have hFrameCommon :
      Common.IsFrame (Project.lambdaQFamilySchwartz (d := d) (q := q) hq g) := by
    exact (isFrame_iff_common _).mp hFrameLocal
  obtain ⟨F, hF_smooth, hF_period, hF_nonzero⟩ :=
    exists_smooth_twistedPeriodic_nonvanishing_of_frame hq hqd hFrameCommon
  exact no_smooth_nonvanishing_twistedPeriodic hq F hF_smooth hF_period hF_nonzero

theorem main_counterexample {d q : ℕ} (hqd : q ≤ d) (hq2 : 2 ≤ q) :
    let hq : 0 < q := by omega
    IsRationalPhaseLattice (counterexampleLattice (d := d) (q := q) hq)
      ∧ phaseDensity (counterexampleLattice (d := d) (q := q) hq) = (q : ℝ)
      ∧ 1 < phaseDensity (counterexampleLattice (d := d) (q := q) hq)
      ∧ ∀ g : SchwartzWindow d, ¬ IsFrame (counterexampleFamily (d := d) (q := q) hq g) := by
  dsimp
  have hq : 0 < q := by omega
  have hq1 : 1 < q := by omega
  have hd : 0 < d := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hratCommon : Common.IsRationalPhaseLattice (Project.LambdaQ (d := d) hq) :=
      Project.lambdaQ_isRational (d := d) (q := q) hq
    have hratLocal : IsRationalPhaseLattice (Project.LambdaQ (d := d) hq) := by
      exact (isRationalPhaseLattice_iff_common _).2 hratCommon
    simpa [counterexampleLattice_eq_LambdaQ hq] using hratLocal
  · simpa [counterexampleLattice_eq_LambdaQ hq] using
      (Project.lambdaQ_density (d := d) (q := q) hq hd)
  · simpa [counterexampleLattice_eq_LambdaQ hq] using
      (Project.lambdaQ_density_gt_one (d := d) (q := q) hq hq1 hd)
  · intro g
    exact no_schwartz_gabor_frame_lambdaQ (d := d) (q := q) hqd hq2 g

theorem first_concrete_example :
    let hq : 0 < (2 : ℕ) := by omega
    IsRationalPhaseLattice (counterexampleLattice (d := 2) (q := 2) hq)
      ∧ phaseDensity (counterexampleLattice (d := 2) (q := 2) hq) = (2 : ℝ)
      ∧ 1 < phaseDensity (counterexampleLattice (d := 2) (q := 2) hq)
      ∧ ∀ g : SchwartzWindow 2, ¬ IsFrame (counterexampleFamily (d := 2) (q := 2) hq g) := by
  simpa using
    (main_counterexample (d := 2) (q := 2) (show 2 ≤ 2 by simp) (show 2 ≤ 2 by simp))

theorem exists_counterexample :
    ∃ d q : ℕ, ∃ hq : 0 < q,
      IsRationalPhaseLattice (counterexampleLattice (d := d) (q := q) hq)
        ∧ 1 < phaseDensity (counterexampleLattice (d := d) (q := q) hq)
        ∧ ∀ g : SchwartzWindow d, ¬ IsFrame (counterexampleFamily (d := d) (q := q) hq g) := by
  refine ⟨2, 2, show 0 < 2 by omega, ?_⟩
  rcases first_concrete_example with ⟨hrat, _, hgt, hframe⟩
  exact ⟨hrat, hgt, hframe⟩

end MainAux
end Project
end SchwartzGaborFrames
