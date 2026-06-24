import Mathlib

/-!
# Proof-side `C_Z` comparator surface

This file mirrors the standalone Mathlib-only `Comparator/CZChallenge.lean` definitions used in
the theorem statement, and keeps a few proof-only compatibility definitions for the existing bridge
lemmas.
-/

noncomputable section

namespace SchwartzGaborFrames.Comparator

open scoped Real Complex InnerProductSpace Matrix
open MeasureTheory List

local instance instCZSurfaceMeasureSpaceUnitAddCircle :
    MeasureTheory.MeasureSpace UnitAddCircle :=
  instMeasureSpaceUnitAddCircle

local instance instCZSurfaceIsProbabilityMeasureUnitAddCircleVolume :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  instIsProbabilityMeasureUnitAddCircleVolume

local instance instCZSurfaceIsAddHaarMeasureUnitAddCircleVolume :
    MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  instIsAddHaarMeasureUnitAddCircleVolume

/-! ## Convenience notation -/

/-- Coordinate functions, so `ℝ^[d]` means `Fin d → ℝ`. -/
notation α "^[" n "]" => Fin n → α

/-- The Hilbert space `L²(α)`. -/
abbrev L2 (α : Type) [MeasureSpace α] : Type :=
  MeasureTheory.Lp ℂ 2 (volume : Measure α)

notation "L²(" α ")" => L2 α

/-- Elements of `ℚ^d` can be read as elements of `ℝ^d` coordinatewise. -/
local instance instCZSurfaceRatVecCoeRealVec {d : ℕ} : Coe (ℚ^[d]) (ℝ^[d]) where
  coe q := fun i => (q i : ℝ)

/-- Elements of `ℤ^d` can be read as elements of `ℝ^d` coordinatewise. -/
local instance instCZSurfaceIntVecCoeRealVec {d : ℕ} : Coe (ℤ^[d]) (ℝ^[d]) where
  coe n := fun i => (n i : ℝ)

/-- Pairs of integer coordinate vectors can be read in `ℝ^d × ℝ^d` coordinatewise. -/
local instance instCZSurfaceIntPhaseCoeRealPhase {d : ℕ} :
    Coe (ℤ^[d] × ℤ^[d]) (ℝ^[d] × ℝ^[d]) where
  coe n := ((n.1 : ℝ^[d]), (n.2 : ℝ^[d]))

/-! ## Basic definitions -/

/-- The dual lattice `Λᵛ = {y | x · y ∈ ℤ for every x ∈ Λ}`. -/
def DualLattice {d : ℕ} (Λ : Submodule ℤ (ℝ^[d])) : Submodule ℤ (ℝ^[d]) :=
  (Matrix.toBilin' (1 : Matrix (Fin d) (Fin d) ℝ)).dualSubmodule Λ

/-- Shorthand notation for the Euclidean dual lattice. -/
notation Λ "ᵛ" => DualLattice Λ

/-- A lattice is rational if all of its points have rational coordinates. -/
def isRational {d : ℕ} (Λ : Submodule ℤ (ℝ^[d])) : Prop :=
  ∀ x : Λ, ∃ q : ℚ^[d], (x : ℝ^[d]) = q

/-- The index `[Λ : Λ₀]` for phase lattices `Λ₀ ≤ Λ`. -/
def LatticeIndex {d : ℕ}
    {Λ₀ Λ : Submodule ℤ (ℝ^[d] × ℝ^[d])} (_hBase : Λ₀ ≤ Λ) : ℕ :=
  AddSubgroup.relIndex Λ₀.toAddSubgroup Λ.toAddSubgroup

/-! ## Hilbert frame conditions -/

/-- A family in a complex Hilbert space is a frame if it satisfies two-sided frame bounds. -/
def IsFrame {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (atoms : ι → H) : Prop :=
  ∃ A > 0, ∃ B > 0,
    ∀ f : H,
      A * ‖f‖ ^ 2 ≤ ∑' i, ‖⟪f, atoms i⟫_ℂ‖ ^ 2 ∧
      ∑' i, ‖⟪f, atoms i⟫_ℂ‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- A family in a complex Hilbert space is Parseval when it has exact frame bound `1`. -/
def IsParsevalFrame {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (atoms : ι → H) : Prop :=
  ∀ f : H, (∑' i, ‖⟪f, atoms i⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2

/-! ## Gabor phase -/

/-- The phase function `t ↦ exp(2π i ω · t)`. -/
def phase {d : ℕ} (ω : ℝ^[d]) : ℝ^[d] → ℂ :=
  fun t => Complex.exp (2 * Real.pi * Complex.I * ((ω ⬝ᵥ t : ℝ) : ℂ))

/-! ## The continuous-Zak class -/

/-- Scalar Zak quasiperiodicity on `ℝ^d × ℝ^d`. -/
def IsZakQuasiperiodic {d : ℕ} (F : ℝ^[d] × ℝ^[d] → ℂ) : Prop :=
  ∀ (n : ℤ^[d] × ℤ^[d]) (p : ℝ^[d] × ℝ^[d]),
    F (p + (n : ℝ^[d] × ℝ^[d])) = phase (n.1 : ℝ^[d]) p.2 * F p

/-- The standard phase torus used by the `L²` Zak transform. -/
abbrev ZakTorus (d : ℕ) : Type := UnitAddTorus (Fin (2 * d))

/-- The standard fundamental-domain representative of a torus point. -/
def fundamentalPhaseRep {d : ℕ} : ZakTorus d → ℝ^[d] × ℝ^[d] :=
  fun z =>
    let rep : Fin (2 * d) → ℝ := fun i => ((AddCircle.equivIco (1 : ℝ) 0 (z i)).1 : ℝ)
    (fun i => rep ⟨i, by omega⟩, fun i => rep ⟨i + d, by omega⟩)

/-- The standard Zak formula on Schwartz functions. -/
def schwartzZak {d : ℕ}
    (f : SchwartzMap (ℝ^[d]) ℂ) : ℝ^[d] × ℝ^[d] → ℂ :=
  fun p => ∑' n : ℤ^[d], f (p.1 - (n : ℝ^[d])) * phase (n : ℝ^[d]) p.2

/--
A continuous Zak representative of an `L²` signal.

The representative is a genuine continuous quasiperiodic function on `ℝ^d × ℝ^d`. It agrees
almost everywhere with the continuous extension of the Schwartz Zak formula after restricting to
standard representatives of the phase torus.
-/
def IsContinuousZakRepresentative {d : ℕ}
    (f : L²(ℝ^[d])) (Z : ℝ^[d] × ℝ^[d] → ℂ) : Prop :=
  Continuous Z ∧ IsZakQuasiperiodic Z ∧
    ∃ ZL2 : 0 < d → C(L²(ℝ^[d]), L²(ZakTorus d)),
      (∀ (hd : 0 < d) (φ : SchwartzMap (ℝ^[d]) ℂ),
        (ZL2 hd (φ.toLp 2 (volume : Measure (ℝ^[d]))) : ZakTorus d → ℂ)
          =ᵐ[(volume : Measure (ZakTorus d))]
            fun z => schwartzZak φ (fundamentalPhaseRep z)) ∧
        ∀ hd : 0 < d,
          (ZL2 hd f : ZakTorus d → ℂ)
            =ᵐ[(volume : Measure (ZakTorus d))] fun z => Z (fundamentalPhaseRep z)

/-- The class `C_Z(ℝ^d)` as a subtype of `L²(ℝ^d)`. -/
def CZ (d : ℕ) : Type :=
  {f : L²(ℝ^[d]) // ∃ Z : ℝ^[d] × ℝ^[d] → ℂ, IsContinuousZakRepresentative f Z}

instance {d : ℕ} : Coe (CZ d) L²(ℝ^[d]) where
  coe f := f.1

/-! ## Continuous-Zak Gabor frame conditions -/

/--
The type of `L²` Gabor atom families generated by `C_Z` windows over a lattice in `ℝ^d × ℝ^d`.

Because an `L²` function is an equivalence class of representatives, an atom family records that
each atom has a representative-level time-frequency shift of the corresponding window.
-/
def GaborAtoms {d r : ℕ}
    (windows : (CZ d)^[r])
    (Λ : Submodule ℤ (ℝ^[d] × ℝ^[d])) : Type :=
  {atoms : Fin r × Λ → L²(ℝ^[d]) //
    ∀ i : Fin r × Λ,
      let p : ℝ^[d] × ℝ^[d] := i.2
      ∃ f₀ : ℝ^[d] → ℂ,
        f₀ =ᵐ[(volume : Measure (ℝ^[d]))] ((windows i.1 : L²(ℝ^[d])) : ℝ^[d] → ℂ) ∧
          (fun t => phase p.2 t * f₀ (t - p.1))
            =ᵐ[(volume : Measure (ℝ^[d]))] (atoms i : ℝ^[d] → ℂ)}

instance {d r : ℕ} {windows : (CZ d)^[r]}
    {Λ : Submodule ℤ (ℝ^[d] × ℝ^[d])} :
    CoeFun (GaborAtoms windows Λ) (fun _ => Fin r × Λ → L²(ℝ^[d])) where
  coe atoms := atoms.1

/-! ## Proof-side compatibility definitions -/

abbrev RealCoord (d : ℕ) : Type := ℝ^[d]
abbrev PhaseSpace (d : ℕ) : Type := ℝ^[d] × ℝ^[d]
abbrev SignalSpace (d : ℕ) : Type := L²(ℝ^[d])
abbrev TimeLattice (d : ℕ) : Type := Submodule ℤ (ℝ^[d])
abbrev PhaseSubgroup (d : ℕ) : Type := Submodule ℤ (ℝ^[d] × ℝ^[d])
abbrev ZakCodomain (d : ℕ) : Type := L²(ZakTorus d)

def zakTorusMeasure (d : ℕ) : Measure (ZakTorus d) :=
  volume

def dotProduct {d : ℕ} (x y : RealCoord d) : ℝ :=
  x ⬝ᵥ y

def intVec {d : ℕ} (n : Fin d → ℤ) : RealCoord d :=
  fun i => (n i : ℝ)

def phaseShift {d : ℕ} (n m : Fin d → ℤ) (p : PhaseSpace d) : PhaseSpace d :=
  p + ((n, m) : ℤ^[d] × ℤ^[d])

def twistPhase {d : ℕ} (n : Fin d → ℤ) (v : RealCoord d) : ℂ :=
  phase (n : ℝ^[d]) v

def unitIntervalRep (z : UnitAddCircle) : ℝ :=
  ((AddCircle.equivIco (1 : ℝ) 0 z).1 : ℝ)

def schwartzZakTerm {d : ℕ}
    (f : SchwartzMap (RealCoord d) ℂ) (p : PhaseSpace d) (n : Fin d → ℤ) : ℂ :=
  f (p.1 - (n : ℝ^[d])) * phase (n : ℝ^[d]) p.2

def schwartzZakOnTorus {d : ℕ}
    (f : SchwartzMap (RealCoord d) ℂ) : ZakTorus d → ℂ :=
  fun z => schwartzZak f (fundamentalPhaseRep z)

abbrev euclideanBilinForm (d : ℕ) : LinearMap.BilinForm ℝ (RealCoord d) :=
  Matrix.toBilin' (1 : Matrix (Fin d) (Fin d) ℝ)

def IsRationalTimeLattice {d : ℕ} (L : TimeLattice d) : Prop :=
  isRational L

def modulationPhase {d : ℕ} (ω t : RealCoord d) : ℂ :=
  phase ω t

def timeFrequencyShiftFunction {d : ℕ}
    (x ω : RealCoord d) (f : RealCoord d → ℂ) : RealCoord d → ℂ :=
  fun t => phase ω t * f (t - x)

def IsTimeFrequencyShiftOf {d : ℕ}
    (x ω : RealCoord d) (f h : SignalSpace d) : Prop :=
  ∃ f₀ : RealCoord d → ℂ,
    f₀ =ᵐ[(volume : Measure (RealCoord d))] (f : RealCoord d → ℂ) ∧
      timeFrequencyShiftFunction x ω f₀
        =ᵐ[(volume : Measure (RealCoord d))] (h : RealCoord d → ℂ)

abbrev GaborIndex {d : ℕ} (r : ℕ) (Λ : PhaseSubgroup d) : Type := Fin r × Λ

def phasePointOfIndex {d r : ℕ} {Λ : PhaseSubgroup d} (i : GaborIndex r Λ) :
    PhaseSpace d :=
  i.2

def GaborSystem {d r : ℕ} (Λ : PhaseSubgroup d) (g : Fin r → SignalSpace d) :
    Set (GaborIndex r Λ → SignalSpace d) :=
  {atoms |
    ∀ i : GaborIndex r Λ,
      let p := phasePointOfIndex i
      IsTimeFrequencyShiftOf p.1 p.2 (g i.1) (atoms i)}

def IsUnitaryZakTransform {d : ℕ}
    (ZL2 : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d) : Prop :=
  ∀ (hd : 0 < d) (f : SchwartzMap (RealCoord d) ℂ),
    (ZL2 hd (f.toLp 2 (volume : Measure (RealCoord d))) : ZakTorus d → ℂ)
      =ᵐ[(volume : Measure (ZakTorus d))]
        fun z => schwartzZak f (fundamentalPhaseRep z)

def IsUnitaryContinuousZakRepresentative {d : ℕ}
    (f : SignalSpace d) (Z : PhaseSpace d → ℂ) : Prop :=
  Continuous Z ∧ IsZakQuasiperiodic Z ∧
    ∃ ZL2 : 0 < d → SignalSpace d ≃ₗᵢ[ℂ] ZakCodomain d,
      IsUnitaryZakTransform ZL2 ∧
        ∀ hd : 0 < d,
          (ZL2 hd f : ZakTorus d → ℂ)
            =ᵐ[(volume : Measure (ZakTorus d))] fun z => Z (fundamentalPhaseRep z)

def CZSet (d : ℕ) : Set (SignalSpace d) :=
  {f | ∃ Z, IsUnitaryContinuousZakRepresentative f Z}

end SchwartzGaborFrames.Comparator

end
