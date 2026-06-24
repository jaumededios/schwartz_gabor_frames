# Mathlib Search Notes

This note records the first mathlib search pass for formalizing the sketch in Lean.
The goal is to separate:

- results that already exist in mathlib and should be reused directly;
- thin wrappers or coordinate changes we will likely need locally;
- genuinely missing prerequisites that we should plan to formalize ourselves.

The searches were run against the current project setup with Lean `v4.29.0` and mathlib
`v4.29.0`.

## Main Conclusion

The Fourier/torus side of the proof is much better supported than the first sketch suggested.
In particular, mathlib already has:

- Schwartz-space infrastructure;
- Fourier transform on Schwartz functions and on `L²`;
- additive circles and multidimensional unit tori;
- a multidimensional Fourier basis on the torus, with Parseval;
- measurable equivalences between the torus and half-open cubes.

The main missing theory is not "basic analysis on tori". The main missing theory is:

- frames in complex Hilbert spaces;
- Gabor systems and the Zak transform;
- the specific harmonic-analysis lattice notions around annihilator lattices;
- the final topological obstruction in a form adapted to exact periodic forms on a cube.

So the formalization should not start by rebuilding Fourier analysis from scratch. It should start
by building a thin Gabor/Zak layer on top of the existing torus Fourier API.

## Strong Existing Infrastructure

### Schwartz functions and Fourier transform

Useful files and declarations:

- `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean`
  - `SchwartzMap`
- `Mathlib/Analysis/Distribution/SchwartzSpace/Deriv.lean`
  - derivative infrastructure for Schwartz functions
- `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean`
  - Fourier transform on Schwartz space
- `Mathlib/Analysis/Fourier/LpSpace.lean`
  - `MeasureTheory.Lp.fourierTransformₗᵢ`
  - `SchwartzMap.toLp_fourier_eq`
  - `SchwartzMap.toLp_fourierInv_eq`

This should cover the basic ambient setting for Schwartz windows and `L²` Fourier theory.

### Additive circles and interval representatives

Useful files and declarations:

- `Mathlib/Topology/Instances/AddCircle/Defs.lean`
  - `AddCircle.equivIco`
  - `AddCircle.equivIoc`
  - `AddCircle.liftIco`
  - `AddCircle.liftIoc`
  - `AddCircle.liftIco_continuous`
  - `AddCircle.liftIoc_continuous`
- `Mathlib/Analysis/Fourier/AddCircle.lean`
  - `AddCircle.haarAddCircle`
  - `fourierCoeffOn_eq_integral`
  - `orthonormal_fourier`
  - `fourierBasis`
  - `fourierBasis_repr`
  - `hasSum_sq_fourierCoeffOn`
  - `tsum_sq_fourierCoeffOn`

This is already enough for one-dimensional torus Fourier analysis on a half-open interval.

### Multidimensional torus Fourier analysis

This is the most useful discovery for the Zak section.

Useful file:

- `Mathlib/Analysis/Fourier/AddCircleMulti.lean`

Useful declarations:

- `UnitAddTorus`
- `UnitAddTorus.measurableEquivPiIoc`
- `UnitAddTorus.integral_preimage`
- `UnitAddTorus.mFourier`
- `UnitAddTorus.orthonormal_mFourier`
- `UnitAddTorus.mFourierBasis`
- `UnitAddTorus.mFourierBasis_repr`
- `UnitAddTorus.hasSum_sq_mFourierCoeff`

This means the lemma "the characters on `Q × Q*` form an orthonormal basis" should almost
certainly be reduced to a coordinate change into `UnitAddTorus`, rather than formalized directly
from scratch.

### General Hilbert-space infrastructure

Useful existing abstractions:

- `HilbertBasis`
- orthonormal families and Bessel inequality

Relevant existing file:

- `Mathlib/Analysis/InnerProductSpace/Orthonormal.lean`

This is useful for any argument that reduces to an orthonormal basis statement, but it does not
include frame theory in the Gabor sense.

### Lattices, fundamental domains, and covolume

Useful files and declarations:

- `Mathlib/MeasureTheory/Group/FundamentalDomain.lean`
  - `MeasureTheory.IsFundamentalDomain`
  - `MeasureTheory.IsAddFundamentalDomain`
- `Mathlib/Algebra/Module/ZLattice/Basic.lean`
  - `ZLattice`
  - `ZLattice.isAddFundamentalDomain`
  - `ZLattice.comap`
- `Mathlib/Algebra/Module/ZLattice/Covolume.lean`
  - `ZLattice.covolume`
  - `ZLattice.covolume_eq_det`
  - `ZLattice.covolume_eq_measure_fundamentalDomain`

So a lattice/covolume layer already exists. This suggests we should model `L` and `Λ_q` as
`ℤ`-submodules of finite-dimensional real spaces, preferably in coordinates like `Fin d → ℝ`
rather than as ad hoc subsets of `ℝ^d`.

### Differential forms on normed spaces

Useful file:

- `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean`

Useful declarations:

- `extDeriv`
- `extDeriv_pullback`
- `extDeriv_extDeriv`

This is enough to express the differential-form identities in the obstruction argument on Euclidean
space itself.

### Sphere manifold support

Useful file:

- `Mathlib/Geometry/Manifold/Instances/Sphere.lean`

Useful declarations:

- `contMDiff_coe_sphere`
- `ContMDiff.codRestrict_sphere`

So if we want to package the normalized map into an actual sphere-valued map, mathlib has the
manifold side needed for that.

### Measure-preserving composition on `Lp`

Useful declarations:

- `MeasureTheory.MemLp.comp_measurePreserving`
- `MeasureTheory.toLp_compMeasurePreserving`

This should make the translation part of the Gabor operators routine once we define the underlying
maps.

## Likely Thin Local Wrappers

These are not major missing theories, but we will almost certainly want local convenience APIs.

### Coordinate model

It will be much easier to formalize the proof in:

- `EuclideanSpace ℝ (Fin d)` or `Fin d → ℝ`,
- products of such spaces,
- `UnitAddTorus (Fin n)`.

The current TeX proof is written in raw `\R^d`, but mathlib is much happier with finite indexed
coordinate spaces.

### Rectangular torus versus unit torus

The proof uses:

- `Q = [0,1)^(d-1) × [0,q)`,
- `Q* = [0,1)^(d-1) × [0,1/q)`.

Mathlib's torus Fourier theory is normalized to period `1`. So we will need local wrappers for:

- the rescaling map from `Q × Q*` to a unit cube;
- the induced measurable equivalence with `UnitAddTorus (Fin (2 * d))`;
- the corresponding pullback/pushforward of functions.

This is a coordinate-engineering task, not a missing-analysis task.

### Explicit complex-valued differential forms

The obstruction uses the concrete form

`α₀ = (1 / (2π i)) * Σ conj z_r dz_r`.

Mathlib has the abstract differential-form API, but we will likely want a small local file that:

- defines these concrete forms cleanly on `ℂ^q` viewed as a real normed space;
- proves the specific pullback and periodicity identities we need;
- specializes general `extDeriv` lemmas to this concrete setup.

## Important Missing Prerequisites

These are the main pieces that do not appear to exist in reusable form.

### 1. Frame theory

I did not find an existing Hilbert-space frame API in the sense needed for Gabor analysis.
Searches for `Frame`, `Bessel`, `frame operator`, and related names only found:

- order-theoretic `Frame`;
- orthonormal/Bessel results unrelated to frames as indexed Hilbert families.

So we should expect to define locally:

- countable frames in a complex Hilbert space;
- the frame inequalities;
- possibly basic helper lemmas for transporting frame inequalities across unitary maps.

This is probably the first genuinely missing abstraction.

### 2. Gabor systems and time-frequency shifts

I found no existing Gabor API:

- no `Gabor` results;
- no time-frequency-shift API specialized to `L²(ℝ^d)`;
- no Zak transform.

We should expect to define locally:

- translation `T_x`;
- modulation `M_ω`;
- time-frequency shift `π(x, ω)`;
- the commutation identities we actually use;
- Gabor systems indexed by a lattice.

Translation itself should be easy using measure-preserving composition.
Modulation should also be straightforward because the phase factor has pointwise norm `1`.
But the full Gabor layer is missing.

### 3. Zak transform theory

There is no `Zak` API in mathlib.

So we should expect to formalize:

- the Zak transform on Schwartz functions;
- smoothness of the lattice sum;
- quasi-periodicity;
- intertwining with time-frequency shifts;
- the unitary extension to `L²`.

Some of this can be reduced to the existing torus Fourier basis, but the transform itself is still
new code.

### 4. Harmonic-analysis dual lattice / annihilator lattice

Mathlib has lattice and covolume infrastructure, but I did not find the specific Euclidean
harmonic-analysis notion of the annihilator lattice for the character pairing
`(λ, ω) ↦ exp(2π i λ · ω)`.

So we should expect to define and prove locally:

- the annihilator lattice `L⊥`;
- its concrete description for the specific lattice `L = ℤ^(d-1) × qℤ`;
- the elementary pairing lemmas used in quasi-periodicity.

This is not a huge project, but it is missing.

### 5. The torus obstruction as a packaged theorem

Mathlib has differential forms on normed spaces, but I did not find a ready-made theorem matching:

- exact top-degree form integrates to zero on a torus;
- or a direct Stokes theorem on quotient tori in the form the sketch uses.

I also did not find a packaged manifold differential-form integration theory that would make the
torus argument turnkey.

So the likely local prerequisite is:

- a cube-based replacement for Stokes on the torus, proving that the integral of the exterior
  derivative of a periodic form over `[0,1]^(2q)` is zero by boundary cancellation.

This looks much more realistic than building a quotient-manifold integration theory.

## Likely Formalization Strategy

### Recommended point of view

Formalize in coordinates from the start:

- `Fin d → ℝ` for `ℝ^d`;
- `Fin d → ℂ` for `ℂ^d`;
- `UnitAddTorus (Fin n)` for the torus.

This matches the strongest existing mathlib APIs.

### Recommended proof decomposition

1. Define the coordinate spaces, lattice `L`, dual data, and the specific lattice `Λ_q`.
2. Define translation, modulation, and time-frequency shifts on `L²`.
3. Define frames for countable families and basic transport lemmas under unitary maps.
4. Define the Zak transform and prove its basic identities on Schwartz functions.
5. Reduce the orthonormal-basis step to `UnitAddTorus.mFourierBasis`.
6. Prove the frame criterion using the existing torus Fourier basis and Parseval.
7. Extract the twisted nonvanishing map.
8. Formalize the obstruction on Euclidean space using `extDeriv`, periodicity, and cube integrals.

### Strategic simplification

The last step should probably avoid quotient manifolds entirely.

A better Lean target is:

- define the relevant forms on `Fin (2 * q) → ℝ`,
- prove they are periodic,
- integrate over the unit cube,
- use repeated one-variable FTC or boundary cancellation.

That keeps the obstruction in the part of mathlib that already exists.

## Highest-Risk Parts

The most likely bottlenecks are:

- the `L²`-level unitarity proof for the Zak transform;
- the frame criterion, because frame theory itself is missing;
- the final exact-form integral identity on the torus/cube.

By contrast, the following now look comparatively low risk:

- the character-basis lemma;
- the torus Fourier Parseval step;
- the lattice density computation;
- the sphere-valued normalization step.

## Practical Next Step

The next implementation step should not be a proof. It should be a file skeleton that sets up the
ambient spaces and imports the strongest existing APIs:

- `Analysis.Distribution.SchwartzSpace.Basic`
- `Analysis.Distribution.SchwartzSpace.Fourier`
- `Analysis.Fourier.LpSpace`
- `Analysis.Fourier.AddCircle`
- `Analysis.Fourier.AddCircleMulti`
- `Algebra.Module.ZLattice.Basic`
- `Algebra.Module.ZLattice.Covolume`
- `Analysis.Calculus.DifferentialForm.Basic`

Then we can start by formalizing the easiest reusable layer:

- coordinate spaces;
- the specific lattice `L`;
- the concrete density/covolume computations;
- and the torus Fourier character lemma via `UnitAddTorus`.
