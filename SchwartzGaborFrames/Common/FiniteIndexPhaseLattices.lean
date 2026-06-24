/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.PhaseSpaceLattices

/-!
# Common/FiniteIndexPhaseLattices

Finite-index phase-lattice interfaces for the negative direction of
`SchwartzGaborFrames/ProofSketch/FiniteIndexCriterion.tex`.

The current proved counterexample uses the explicit lattice `Λ_q`.  The new negative direction
first reduces to the standard phase lattice
`H = ℤ^d × ℤ^d` and then chooses finitely many representatives for `Λ / H`.
This file provides the buildable data structure used by the generalized theorem layer.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex

/-! ### Standard phase lattice -/

/-- Integer index for the standard phase lattice `H = ℤ^d × ℤ^d`. -/
abbrev StandardPhaseIndex (d : ℕ) : Type := (Fin d → ℤ) × (Fin d → ℤ)

/-- The point of phase space represented by a standard integer phase index. -/
noncomputable def standardPhasePoint {d : ℕ} (a : StandardPhaseIndex d) : PhaseSpace d :=
  (intVec a.1, intVec a.2)

/-- The standard integer phase-point map as a `ℤ`-linear map. -/
noncomputable def standardPhasePointLinear {d : ℕ} :
    StandardPhaseIndex d →ₗ[ℤ] PhaseSpace d where
  toFun := standardPhasePoint (d := d)
  map_add' := by
    intro a b
    ext i <;> simp [standardPhasePoint, intVec]
  map_smul' := by
    intro n a
    ext i <;> simp [standardPhasePoint, intVec]

theorem standardPhasePointLinear_apply {d : ℕ} (a : StandardPhaseIndex d) :
    standardPhasePointLinear (d := d) a = standardPhasePoint a :=
  rfl

theorem standardPhasePoint_injective {d : ℕ} :
    Function.Injective (standardPhasePoint (d := d)) := by
  intro a b h
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  have h1 : intVec a1 = intVec b1 := congrArg Prod.fst h
  have h2 : intVec a2 = intVec b2 := congrArg Prod.snd h
  exact Prod.ext (intVec_injective h1) (intVec_injective h2)

/-- The standard phase lattice `H = ℤ^d × ℤ^d`. -/
noncomputable def standardPhaseLattice {d : ℕ} : Submodule ℤ (PhaseSpace d) :=
  Submodule.span ℤ (Set.range (standardPhasePoint (d := d)))

theorem standardPhaseLattice_eq_range {d : ℕ} :
    standardPhaseLattice (d := d) = LinearMap.range (standardPhasePointLinear (d := d)) := by
  unfold standardPhaseLattice
  apply le_antisymm
  · exact Submodule.span_le.mpr fun p hp => by
      rcases hp with ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  · intro p hp
    rcases hp with ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem standardPhasePoint_mem_span_prodBasis {d : ℕ}
    (a : StandardPhaseIndex d) :
    standardPhasePoint a ∈
      Submodule.span ℤ
        (Set.range ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))) := by
  let b := Pi.basisFun ℝ (Fin d)
  have htime : (∑ i : Fin d, a.1 i • b i) = intVec a.1 := by
    have h := b.sum_repr (intVec a.1)
    simpa [b, Pi.basisFun_repr, intVec] using h
  have hfreq : (∑ i : Fin d, a.2 i • b i) = intVec a.2 := by
    have h := b.sum_repr (intVec a.2)
    simpa [b, Pi.basisFun_repr, intVec] using h
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim a.1 a.2, ?_⟩
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · change (LinearMap.fst ℤ (RealCoord d) (RealCoord d))
        ((∑ i, a.1 i • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inl i)) +
          ∑ i, a.2 i • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inr i)) =
        (standardPhasePoint a).1
    simpa [map_add, map_sum, b, standardPhasePoint] using htime
  · change (LinearMap.snd ℤ (RealCoord d) (RealCoord d))
        ((∑ i, a.1 i • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inl i)) +
          ∑ i, a.2 i • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inr i)) =
        (standardPhasePoint a).2
    simpa [map_add, map_sum, b, standardPhasePoint] using hfreq

theorem prodBasis_mem_standardPhaseLattice {d : ℕ}
    (i : Fin d ⊕ Fin d) :
    ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)) i) ∈
      standardPhaseLattice (d := d) := by
  apply Submodule.subset_span
  cases i with
  | inl i =>
      refine ⟨(fun j : Fin d => if j = i then (1 : ℤ) else 0, 0), ?_⟩
      ext j
      · by_cases hji : j = i <;> simp [standardPhasePoint, intVec, Pi.basisFun_apply, hji]
      · simp [standardPhasePoint, intVec, Pi.basisFun_apply]
  | inr i =>
      refine ⟨(0, fun j : Fin d => if j = i then (1 : ℤ) else 0), ?_⟩
      ext j
      · simp [standardPhasePoint, intVec, Pi.basisFun_apply]
      · by_cases hji : j = i <;> simp [standardPhasePoint, intVec, Pi.basisFun_apply, hji]

theorem standardPhaseLattice_eq_span_prodBasis {d : ℕ} :
    standardPhaseLattice (d := d) =
      Submodule.span ℤ
        (Set.range ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))) := by
  apply le_antisymm
  · unfold standardPhaseLattice
    refine Submodule.span_le.mpr ?_
    rintro p ⟨a, rfl⟩
    exact standardPhasePoint_mem_span_prodBasis a
  · refine Submodule.span_le.mpr ?_
    rintro p ⟨i, rfl⟩
    exact prodBasis_mem_standardPhaseLattice i

/-- Membership in the standard coordinate integer lattice is the same as being an integer vector
cast into real coordinates. -/
theorem integerLattice_mem_iff_exists_intVec {d : ℕ} (x : RealCoord d) :
    x ∈ integerLattice (d := d) ↔ ∃ n : Fin d → ℤ, intVec n = x := by
  rw [integerLattice_eq_spanBasisFun]
  constructor
  · intro hx
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℤ)
      (v := Pi.basisFun ℝ (Fin d))).mp hx with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hrepr :
        (∑ i, n i • (Pi.basisFun ℝ (Fin d)) i : RealCoord d) = intVec n := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [intVec, Pi.basisFun_apply]
      · intro j _hj hij
        simp [Pi.basisFun_apply, hij]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    exact hrepr.symm.trans hn
  · rintro ⟨n, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨n, ?_⟩
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [intVec, Pi.basisFun_apply]
    · intro j _hj hij
      simp [Pi.basisFun_apply, hij]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

/-- The standard phase lattice is the product of the standard coordinate integer lattices. -/
theorem standardPhaseLattice_eq_integerLattice_prod {d : ℕ} :
    standardPhaseLattice (d := d) =
      (integerLattice (d := d)).prod (integerLattice (d := d)) := by
  ext p
  constructor
  · intro hp
    rw [standardPhaseLattice_eq_range] at hp
    rcases hp with ⟨a, rfl⟩
    constructor
    · exact (integerLattice_mem_iff_exists_intVec _).mpr ⟨a.1, rfl⟩
    · exact (integerLattice_mem_iff_exists_intVec _).mpr ⟨a.2, rfl⟩
  · intro hp
    rcases hp with ⟨h1, h2⟩
    rcases (integerLattice_mem_iff_exists_intVec p.1).mp h1 with ⟨n, hn⟩
    rcases (integerLattice_mem_iff_exists_intVec p.2).mp h2 with ⟨m, hm⟩
    rw [standardPhaseLattice_eq_range]
    refine ⟨(n, m), ?_⟩
    simpa [standardPhasePointLinear, standardPhasePoint] using Prod.ext hn hm

/-- The standard integer index type is exactly the standard phase lattice. -/
noncomputable def standardPhaseIndexEquivStandardLattice {d : ℕ} :
    StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ standardPhaseLattice (d := d)} := by
  refine Equiv.ofBijective
    (fun a : StandardPhaseIndex d =>
      ⟨standardPhasePoint a, Submodule.subset_span ⟨a, rfl⟩⟩) ?_
  constructor
  · intro a b h
    exact standardPhasePoint_injective (Subtype.ext_iff.mp h)
  · intro p
    have hp : p.1 ∈ LinearMap.range (standardPhasePointLinear (d := d)) := by
      simpa [standardPhaseLattice_eq_range] using p.2
    rcases hp with ⟨a, ha⟩
    change standardPhasePoint a = p.1 at ha
    exact ⟨a, Subtype.ext ha⟩

instance standardPhaseIndex_countable {d : ℕ} : Countable (StandardPhaseIndex d) := by
  infer_instance

/-! ### Finite-index representative data -/

/-- Data expressing that a phase-space lattice is a finite extension of the standard lattice.

The representatives are intentionally part of the data.  The generalized Gabor family is indexed by
`Fin N × StandardPhaseIndex d`, so an index equality alone is not enough for theorem assembly. -/
structure FiniteIndexOverStandard (d N : ℕ) where
  lattice : Submodule ℤ (PhaseSpace d)
  standard_le : standardPhaseLattice (d := d) ≤ lattice
  reps : Fin N → PhaseSpace d
  reps_mem : ∀ j, reps j ∈ lattice
  coset_complete :
    ∀ p : PhaseSpace d, p ∈ lattice →
      ∃ j : Fin N, ∃ h : PhaseSpace d,
        h ∈ standardPhaseLattice (d := d) ∧ p = reps j + h
  coset_unique :
    ∀ {i j : Fin N} {h h' : PhaseSpace d},
      h ∈ standardPhaseLattice (d := d) →
      h' ∈ standardPhaseLattice (d := d) →
      reps i + h = reps j + h' →
      i = j

/-- Image of a finite-index phase lattice in the quotient by the standard phase lattice. -/
abbrev StandardQuotientImage {d : ℕ} (Λ : Submodule ℤ (PhaseSpace d)) : Type :=
  Λ.map (standardPhaseLattice (d := d)).mkQ

private noncomputable def standardQuotientImageEquivFin {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) [Finite (StandardQuotientImage Λ)] :
    StandardQuotientImage Λ ≃ Fin (Nat.card (StandardQuotientImage Λ)) :=
  Finite.equivFin _

private theorem standardQuotientImage_mem_iff {d : ℕ}
    {Λ : Submodule ℤ (PhaseSpace d)}
    (q : PhaseSpace d ⧸ standardPhaseLattice (d := d)) :
    q ∈ Λ.map (standardPhaseLattice (d := d)).mkQ ↔
      ∃ p : PhaseSpace d, p ∈ Λ ∧ (standardPhaseLattice (d := d)).mkQ p = q := by
  constructor
  · intro hq
    simpa [Submodule.mem_map] using hq
  · rintro ⟨p, hp, hpq⟩
    exact ⟨p, hp, hpq⟩

private noncomputable def standardQuotientRep {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) (q : StandardQuotientImage Λ) :
    PhaseSpace d :=
  Classical.choose ((standardQuotientImage_mem_iff (Λ := Λ) q.1).mp q.2)

private theorem standardQuotientRep_mem {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) (q : StandardQuotientImage Λ) :
    standardQuotientRep Λ q ∈ Λ :=
  (Classical.choose_spec ((standardQuotientImage_mem_iff (Λ := Λ) q.1).mp q.2)).1

private theorem standardQuotientRep_mkQ {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) (q : StandardQuotientImage Λ) :
    (standardPhaseLattice (d := d)).mkQ (standardQuotientRep Λ q) = q.1 :=
  (Classical.choose_spec ((standardQuotientImage_mem_iff (Λ := Λ) q.1).mp q.2)).2

private noncomputable def standardQuotientRepFin {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) [Finite (StandardQuotientImage Λ)]
    (j : Fin (Nat.card (StandardQuotientImage Λ))) : PhaseSpace d :=
  standardQuotientRep Λ ((standardQuotientImageEquivFin Λ).symm j)

private theorem standardQuotientRepFin_mem {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) [Finite (StandardQuotientImage Λ)]
    (j : Fin (Nat.card (StandardQuotientImage Λ))) :
    standardQuotientRepFin Λ j ∈ Λ :=
  standardQuotientRep_mem Λ ((standardQuotientImageEquivFin Λ).symm j)

private theorem standardQuotientRepFin_mkQ {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) [Finite (StandardQuotientImage Λ)]
    (j : Fin (Nat.card (StandardQuotientImage Λ))) :
    (standardPhaseLattice (d := d)).mkQ (standardQuotientRepFin Λ j) =
      ((standardQuotientImageEquivFin Λ).symm j).1 :=
  standardQuotientRep_mkQ Λ ((standardQuotientImageEquivFin Λ).symm j)

private theorem standardQuotient_coset_complete {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) [Finite (StandardQuotientImage Λ)] :
    ∀ p : PhaseSpace d, p ∈ Λ →
      ∃ j : Fin (Nat.card (StandardQuotientImage Λ)), ∃ h : PhaseSpace d,
        h ∈ standardPhaseLattice (d := d) ∧ p = standardQuotientRepFin Λ j + h := by
  intro p hp
  let q : StandardQuotientImage Λ :=
    ⟨(standardPhaseLattice (d := d)).mkQ p, ⟨p, hp, rfl⟩⟩
  let j : Fin (Nat.card (StandardQuotientImage Λ)) := standardQuotientImageEquivFin Λ q
  refine ⟨j, p - standardQuotientRepFin Λ j, ?_, ?_⟩
  · apply (Submodule.Quotient.eq (standardPhaseLattice (d := d))).mp
    have hrep : (standardPhaseLattice (d := d)).mkQ (standardQuotientRepFin Λ j) =
        q.1 := by
      simpa [j] using standardQuotientRepFin_mkQ Λ j
    simpa [q] using hrep.symm
  · abel

private theorem standardQuotient_coset_unique {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d)) [Finite (StandardQuotientImage Λ)] :
    ∀ {i j : Fin (Nat.card (StandardQuotientImage Λ))} {h h' : PhaseSpace d},
      h ∈ standardPhaseLattice (d := d) →
      h' ∈ standardPhaseLattice (d := d) →
      standardQuotientRepFin Λ i + h = standardQuotientRepFin Λ j + h' →
      i = j := by
  intro i j h h' hh hh' heq
  have hq :
      (standardQuotientImageEquivFin Λ).symm i =
        (standardQuotientImageEquivFin Λ).symm j := by
    apply Subtype.ext
    have hmk :
        (standardPhaseLattice (d := d)).mkQ (standardQuotientRepFin Λ i + h) =
          (standardPhaseLattice (d := d)).mkQ (standardQuotientRepFin Λ j + h') := by
      rw [heq]
    have hh0 : (Submodule.Quotient.mk h : PhaseSpace d ⧸ standardPhaseLattice (d := d)) =
        0 :=
      (Submodule.Quotient.mk_eq_zero (standardPhaseLattice (d := d))).2 hh
    have hh0' : (Submodule.Quotient.mk h' : PhaseSpace d ⧸ standardPhaseLattice (d := d)) =
        0 :=
      (Submodule.Quotient.mk_eq_zero (standardPhaseLattice (d := d))).2 hh'
    simpa [LinearMap.map_add, hh0, hh0', standardQuotientRepFin_mkQ Λ i,
      standardQuotientRepFin_mkQ Λ j] using hmk
  exact (standardQuotientImageEquivFin Λ).symm.injective hq

theorem quotientImage_natCard_eq_relIndex {d : ℕ}
    {Λ₀ Λ : Submodule ℤ (PhaseSpace d)} (_h : Λ₀ ≤ Λ) :
    Nat.card (Λ.map Λ₀.mkQ) =
      Λ₀.toAddSubgroup.relIndex Λ.toAddSubgroup := by
  have hker :
      ((Λ₀.mkQ : PhaseSpace d →ₗ[ℤ] (PhaseSpace d ⧸ Λ₀)).toAddMonoidHom).ker =
        Λ₀.toAddSubgroup := by
    ext x
    simp
  rw [← hker]
  rw [AddSubgroup.relIndex_ker]
  rfl

theorem quotientImage_natCard_pos_of_isZLattice {d : ℕ}
    {Λ₀ Λ : Submodule ℤ (PhaseSpace d)}
    [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (h : Λ₀ ≤ Λ) :
    0 < Nat.card (Λ.map Λ₀.mkQ) := by
  rw [quotientImage_natCard_eq_relIndex h]
  let N : Submodule ℤ Λ := Λ₀.submoduleOf Λ
  have hNrank : Module.finrank ℤ N = Module.finrank ℤ Λ := by
    calc
      Module.finrank ℤ N = Module.finrank ℤ Λ₀ :=
        (Submodule.comapSubtypeEquivOfLe (p := Λ₀) (q := Λ) h).finrank_eq
      _ = Module.finrank ℝ (PhaseSpace d) := ZLattice.rank ℝ Λ₀
      _ = Module.finrank ℤ Λ := (ZLattice.rank ℝ Λ).symm
  have hNfinite : Finite (Λ ⧸ N) :=
    Submodule.finiteQuotientOfFreeOfRankEq N hNrank
  haveI : Λ₀.toAddSubgroup.IsFiniteRelIndex Λ.toAddSubgroup := by
    rw [AddSubgroup.isFiniteRelIndex_iff_finiteIndex]
    rw [AddSubgroup.finiteIndex_iff_finite_quotient]
    convert hNfinite
  exact Nat.pos_of_ne_zero AddSubgroup.relIndex_ne_zero

theorem finite_quotientImage_of_isZLattice {d : ℕ}
    {Λ₀ Λ : Submodule ℤ (PhaseSpace d)}
    [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (h : Λ₀ ≤ Λ) :
    Finite (Λ.map Λ₀.mkQ) :=
  Nat.finite_of_card_ne_zero
    (Nat.ne_of_gt (quotientImage_natCard_pos_of_isZLattice h))

theorem finite_standardQuotientImage_of_isZLattice {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hstandard : standardPhaseLattice (d := d) ≤ Λ) :
    Finite (StandardQuotientImage Λ) := by
  let Λspan : Submodule ℤ (PhaseSpace d) :=
    Submodule.span ℤ
      (Set.range ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d))))
  have hEq : standardPhaseLattice (d := d) = Λspan :=
    standardPhaseLattice_eq_span_prodBasis
  letI hdiscSpan : DiscreteTopology Λspan := inferInstance
  haveI hdiscBase : DiscreteTopology (standardPhaseLattice (d := d)) :=
    hEq.symm ▸ hdiscSpan
  letI hZSpan : IsZLattice ℝ Λspan := inferInstance
  haveI : IsZLattice ℝ (standardPhaseLattice (d := d)) :=
    ⟨by simpa [hEq] using (IsZLattice.span_top (K := ℝ) (L := Λspan))⟩
  exact finite_quotientImage_of_isZLattice hstandard

/-- Construct explicit finite-index data from a finite quotient by the standard phase lattice. -/
noncomputable def finiteIndexOverStandardOfFiniteQuotient {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d))
    (hstandard : standardPhaseLattice (d := d) ≤ Λ)
    [Finite (StandardQuotientImage Λ)] :
    FiniteIndexOverStandard d (Nat.card (StandardQuotientImage Λ)) where
  lattice := Λ
  standard_le := hstandard
  reps := standardQuotientRepFin Λ
  reps_mem := standardQuotientRepFin_mem Λ
  coset_complete := standardQuotient_coset_complete Λ
  coset_unique := standardQuotient_coset_unique Λ

/-- Construct explicit finite-index data from a full discrete lattice containing the standard
phase lattice. -/
noncomputable def finiteIndexOverStandardOfZLattice {d : ℕ}
    (Λ : Submodule ℤ (PhaseSpace d))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hstandard : standardPhaseLattice (d := d) ≤ Λ) :
    FiniteIndexOverStandard d (Nat.card (StandardQuotientImage Λ)) := by
  haveI : Finite (StandardQuotientImage Λ) :=
    finite_standardQuotientImage_of_isZLattice Λ hstandard
  exact finiteIndexOverStandardOfFiniteQuotient Λ hstandard

namespace FiniteIndexOverStandard

variable {d N : ℕ} (Λ : FiniteIndexOverStandard d N)

/-- A representative plus a standard-lattice point, used as the concrete phase index for a
finite-index lattice. -/
noncomputable def phasePoint (j : Fin N) (a : StandardPhaseIndex d) : PhaseSpace d :=
  Λ.reps j + standardPhasePoint a

theorem phasePoint_mem_lattice (j : Fin N) (a : StandardPhaseIndex d) :
    Λ.phasePoint j a ∈ Λ.lattice := by
  exact Λ.lattice.add_mem (Λ.reps_mem j)
    (Λ.standard_le (Submodule.subset_span ⟨a, rfl⟩))

/-- The represented finite-index phase points enumerate the finite-index lattice. -/
noncomputable def phasePointEquivLattice :
    Fin N × StandardPhaseIndex d ≃ {p : PhaseSpace d // p ∈ Λ.lattice} := by
  refine Equiv.ofBijective
    (fun i : Fin N × StandardPhaseIndex d =>
      ⟨Λ.phasePoint i.1 i.2, Λ.phasePoint_mem_lattice i.1 i.2⟩) ?_
  constructor
  · intro x y hxy
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    have hpoint : Λ.reps i + standardPhasePoint a = Λ.reps j + standardPhasePoint b :=
      Subtype.ext_iff.mp hxy
    have hij : i = j := Λ.coset_unique
      (Submodule.subset_span ⟨a, rfl⟩) (Submodule.subset_span ⟨b, rfl⟩) hpoint
    subst hij
    have hstd : standardPhasePoint a = standardPhasePoint b := add_left_cancel hpoint
    have hab : a = b := standardPhasePoint_injective hstd
    subst hab
    rfl
  · intro p
    rcases Λ.coset_complete p.1 p.2 with ⟨j, h, hhmem, hdecomp⟩
    have hhrange : h ∈ LinearMap.range (standardPhasePointLinear (d := d)) := by
      simpa [standardPhaseLattice_eq_range] using hhmem
    rcases hhrange with ⟨a, ha⟩
    change standardPhasePoint a = h at ha
    refine ⟨(j, a), ?_⟩
    apply Subtype.ext
    simp [phasePoint, hdecomp, ha]

theorem phasePointEquivLattice_apply (i : Fin N × StandardPhaseIndex d) :
    (Λ.phasePointEquivLattice i).1 = Λ.phasePoint i.1 i.2 :=
  rfl

end FiniteIndexOverStandard

end Common
end SchwartzGaborFrames
