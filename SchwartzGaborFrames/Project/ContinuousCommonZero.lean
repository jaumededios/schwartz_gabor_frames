/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Project.TopologicalObstruction
import SchwartzGaborFrames.Project.TwistedSmoothing
import SchwartzGaborFrames.Project.FiniteIndexCriterion.Targets

/-!
# Project/ContinuousCommonZero

The continuous common-zero theorem obtained from the proved smooth topological obstruction.

Magnetic smoothing turns a continuous nonvanishing twisted-periodic map into a smooth
nonvanishing twisted-periodic map.  The existing smooth obstruction then rules this out, and the
padding reductions in `QuasiperiodicCommonZero` convert the vector obstruction into the scalar
common-zero target.
-/

namespace SchwartzGaborFrames
namespace Project

open Common
open scoped Real Complex

/-- Continuous twisted-periodic vector maps cannot be everywhere nonzero in positive dimension. -/
theorem continuousTwistedNonvanishingObstruction_of_smooth {d : ℕ} (hd : 0 < d) :
    ContinuousTwistedNonvanishingObstruction d := by
  intro F hcont hperiod hnonzero
  obtain ⟨G, hGsmooth, hGperiod, hGnonzero⟩ :=
    exists_contDiff_nonzero_twisted_of_continuous_twisted_nonzero hcont hperiod hnonzero
  exact no_smooth_nonvanishing_twistedPeriodic hd G hGsmooth hGperiod hGnonzero

/-- Continuous scalar Zak-quasiperiodic common-zero theorem in positive dimension. -/
theorem commonZeroTheorem_of_positive_dim {d : ℕ} (hd : 0 < d) : CommonZeroTheorem d :=
  commonZeroTheorem_of_continuousTwistedNonvanishing
    (continuousTwistedNonvanishingObstruction_of_smooth hd)

namespace FiniteIndexCriterion

/-- Finite-index common-zero target, discharged from the continuous common-zero theorem. -/
theorem commonZeroTarget_of_positive_dim {d : ℕ} (hd : 0 < d) : CommonZeroTarget d :=
  commonZeroTarget_of_commonZeroTheorem (commonZeroTheorem_of_positive_dim hd)

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
