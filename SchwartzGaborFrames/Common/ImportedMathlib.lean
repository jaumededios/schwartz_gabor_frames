/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import Mathlib

/-!
# Common/ImportedMathlib

Frozen Mathlib import surface for the project. Every downstream module
should import Mathlib only through this file.
-/

namespace SchwartzGaborFrames
namespace Common

/-! ### Block A: torus Fourier analysis (re-export) -/

export UnitAddTorus
  (mFourier mFourierLp mFourierCoeff mFourierBasis mFourierBasis_repr
   hasSum_mFourier_series_L2 hasSum_sq_mFourierCoeff orthonormal_mFourier
   integral_preimage measurableEquivPiIoc)

/-! ### Block B: Schwartz space, L² Fourier, and density -/

export SchwartzMap
  (toLp coeFn_toLp denseRange_toLpCLM toLp_fourier_eq toLp_fourierInv_eq)

export MeasureTheory.Lp (fourierTransformₗᵢ)

/-! ### Block C: lattices, fundamental domains, covolume -/

-- `ZLattice` is a *namespace* in Mathlib (not a type); lemmas inside it
-- (`ZLattice.isAddFundamentalDomain`, `ZLattice.covolume`,
-- `ZLattice.covolume_eq_det`, `ZLattice.covolume_eq_measure_fundamentalDomain`)
-- together with `MeasureTheory.IsAddFundamentalDomain` are used under their
-- fully-qualified Mathlib names.

/-! ### Block D: differential forms on normed spaces -/

-- `extDeriv`, `extDeriv_pullback`, `extDeriv_extDeriv` are used under their
-- Mathlib names.

/-! ### Block E: measure-preserving composition and `Lp` bookkeeping -/

-- `MeasureTheory.MemLp.comp_measurePreserving`,
-- `MeasureTheory.Lp.compMeasurePreserving`,
-- `MeasureTheory.Lp.toLp_compMeasurePreserving`,
-- `MeasureTheory.Lp.norm_compMeasurePreserving` are used under their Mathlib names.

/-! ### Block F: differentiated series and isometry extension -/

-- `contDiff_tsum` and `LinearIsometry.extend` are used under their Mathlib
-- names.

/-! ### Block G: positive measures and Haar -/

-- `MeasureTheory.Measure.IsOpenPosMeasure` and
-- `MeasureTheory.Measure.IsAddHaarMeasure` are used under their Mathlib names.

end Common
end SchwartzGaborFrames
