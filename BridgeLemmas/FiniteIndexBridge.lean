/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import BridgeLemmas.PublicLatticeBridge
import SchwartzGaborFrames.Common.FiniteIndexPhaseLattices

/-!
# Finite-index representative bridge

This file turns the public quotient index into the explicit representative data used by the
internal finite-index theorem, in the standard phase-lattice case.
-/

open scoped BigOperators Real Complex MeasureTheory ENNReal Matrix

noncomputable section

namespace SchwartzGaborFrames.BridgeLemmas

namespace CommonImpl

open SchwartzGaborFrames.Common

private abbrev PublicRealCoord (d : ℕ) : Type :=
  SchwartzGaborFrames.Comparator.RealCoord d

private abbrev PublicPhaseSpace (d : ℕ) : Type :=
  SchwartzGaborFrames.Comparator.PhaseSpace d

private abbrev PublicPhaseSubgroup (d : ℕ) : Type :=
  SchwartzGaborFrames.Comparator.PhaseSubgroup d

private abbrev PublicLatticeIndex {d : ℕ} {Λ₀ Λ : PublicPhaseSubgroup d}
    (h : Λ₀ ≤ Λ) : ℕ :=
  SchwartzGaborFrames.Comparator.LatticeIndex h

variable {d : ℕ} {Λ : PublicPhaseSubgroup d}

private abbrev StandardBase (d : ℕ) : PublicPhaseSubgroup d :=
  standardPhaseLattice (d := d)

private abbrev QuotientImage (_h : StandardBase d ≤ Λ) : Type :=
  Λ.map (StandardBase d).mkQ

private def quotientImageEquivFin (h : StandardBase d ≤ Λ) [Finite (QuotientImage h)] :
    QuotientImage h ≃ Fin (PublicLatticeIndex h) := by
  have hcard : Nat.card (QuotientImage h) = PublicLatticeIndex h := by
    unfold QuotientImage PublicLatticeIndex
    exact SchwartzGaborFrames.Common.quotientImage_natCard_eq_relIndex h
  exact (Finite.equivFin (QuotientImage h)).trans (Fin.castOrderIso hcard).toEquiv

private theorem quotientImage_mem_iff {_h : StandardBase d ≤ Λ}
    (q : PublicPhaseSpace d ⧸ StandardBase d) :
    q ∈ Λ.map (StandardBase d).mkQ ↔
      ∃ p : PublicPhaseSpace d, p ∈ Λ ∧ (StandardBase d).mkQ p = q := by
  constructor
  · intro hq
    simpa [Submodule.mem_map] using hq
  · rintro ⟨p, hp, hpq⟩
    exact ⟨p, hp, hpq⟩

private def quotientRep (h : StandardBase d ≤ Λ) (q : QuotientImage h) : PublicPhaseSpace d :=
  Classical.choose ((quotientImage_mem_iff (_h := h) q.1).mp q.2)

private theorem quotientRep_mem (h : StandardBase d ≤ Λ) (q : QuotientImage h) :
    quotientRep h q ∈ Λ :=
  (Classical.choose_spec ((quotientImage_mem_iff (_h := h) q.1).mp q.2)).1

private theorem quotientRep_mkQ (h : StandardBase d ≤ Λ) (q : QuotientImage h) :
    (StandardBase d).mkQ (quotientRep h q) = q.1 :=
  (Classical.choose_spec ((quotientImage_mem_iff (_h := h) q.1).mp q.2)).2

private def quotientRepFin (h : StandardBase d ≤ Λ) [Finite (QuotientImage h)]
    (j : Fin (PublicLatticeIndex h)) : PublicPhaseSpace d :=
  quotientRep h ((quotientImageEquivFin h).symm j)

private theorem quotientRepFin_mem (h : StandardBase d ≤ Λ) [Finite (QuotientImage h)]
    (j : Fin (PublicLatticeIndex h)) :
    quotientRepFin h j ∈ Λ :=
  quotientRep_mem h ((quotientImageEquivFin h).symm j)

private theorem quotientRepFin_mkQ (h : StandardBase d ≤ Λ) [Finite (QuotientImage h)]
    (j : Fin (PublicLatticeIndex h)) :
    (StandardBase d).mkQ (quotientRepFin h j) =
      ((quotientImageEquivFin h).symm j).1 :=
  quotientRep_mkQ h ((quotientImageEquivFin h).symm j)

private theorem standard_coset_complete (h : StandardBase d ≤ Λ) [Finite (QuotientImage h)] :
    ∀ p : PublicPhaseSpace d, p ∈ Λ →
      ∃ j : Fin (PublicLatticeIndex h), ∃ b : PublicPhaseSpace d,
        b ∈ StandardBase d ∧ p = quotientRepFin h j + b := by
  intro p hp
  let q : QuotientImage h := ⟨(StandardBase d).mkQ p, ⟨p, hp, rfl⟩⟩
  let j : Fin (PublicLatticeIndex h) := quotientImageEquivFin h q
  refine ⟨j, p - quotientRepFin h j, ?_, ?_⟩
  · apply (Submodule.Quotient.eq (StandardBase d)).mp
    have hrep : (StandardBase d).mkQ (quotientRepFin h j) = q.1 := by
      simpa [j] using quotientRepFin_mkQ h j
    simpa [q] using hrep.symm
  · abel

private theorem standard_coset_unique (h : StandardBase d ≤ Λ) [Finite (QuotientImage h)] :
    ∀ {i j : Fin (PublicLatticeIndex h)} {b b' : PublicPhaseSpace d},
      b ∈ StandardBase d →
      b' ∈ StandardBase d →
      quotientRepFin h i + b = quotientRepFin h j + b' →
      i = j := by
  intro i j b b' hb hb' heq
  have hq :
      (quotientImageEquivFin h).symm i = (quotientImageEquivFin h).symm j := by
    apply Subtype.ext
    have hmk :
        (StandardBase d).mkQ (quotientRepFin h i + b) =
          (StandardBase d).mkQ (quotientRepFin h j + b') := by
      rw [heq]
    have hb0 : (Submodule.Quotient.mk b : PublicPhaseSpace d ⧸ StandardBase d) = 0 :=
      (Submodule.Quotient.mk_eq_zero (StandardBase d)).2 hb
    have hb0' : (Submodule.Quotient.mk b' : PublicPhaseSpace d ⧸ StandardBase d) = 0 :=
      (Submodule.Quotient.mk_eq_zero (StandardBase d)).2 hb'
    simpa [LinearMap.map_add, hb0, hb0', quotientRepFin_mkQ h i,
      quotientRepFin_mkQ h j] using hmk
  exact (quotientImageEquivFin h).symm.injective hq

private theorem standardPhasePoint_mem_span_prodBasis {d : ℕ}
    (a : StandardPhaseIndex d) :
    standardPhasePoint a ∈
      Submodule.span ℤ
        (Set.range ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))) := by
  let b := Pi.basisFun ℝ (Fin d)
  have htime : (∑ i : Fin d, a.1 i • b i) =
      SchwartzGaborFrames.Common.intVec a.1 := by
    have h := b.sum_repr (SchwartzGaborFrames.Common.intVec a.1)
    simpa [b, Pi.basisFun_repr, SchwartzGaborFrames.Common.intVec] using h
  have hfreq : (∑ i : Fin d, a.2 i • b i) =
      SchwartzGaborFrames.Common.intVec a.2 := by
    have h := b.sum_repr (SchwartzGaborFrames.Common.intVec a.2)
    simpa [b, Pi.basisFun_repr, SchwartzGaborFrames.Common.intVec] using h
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Sum.elim a.1 a.2, ?_⟩
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · change (LinearMap.fst ℤ (PublicRealCoord d) (PublicRealCoord d))
        ((∑ a₁, a.1 a₁ • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inl a₁)) +
          ∑ a₂, a.2 a₂ • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inr a₂)) =
        (standardPhasePoint a).1
    simpa [map_add, map_sum, b, standardPhasePoint] using htime
  · change (LinearMap.snd ℤ (PublicRealCoord d) (PublicRealCoord d))
        ((∑ a₁, a.1 a₁ • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inl a₁)) +
          ∑ a₂, a.2 a₂ • ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)))
            (Sum.inr a₂)) =
        (standardPhasePoint a).2
    simpa [map_add, map_sum, b, standardPhasePoint] using hfreq

private theorem prodBasis_mem_standardPhaseLattice {d : ℕ}
    (i : Fin d ⊕ Fin d) :
    ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d)) i) ∈
      standardPhaseLattice (d := d) := by
  apply Submodule.subset_span
  cases i with
  | inl i =>
      refine ⟨(fun j : Fin d => if j = i then (1 : ℤ) else 0, 0), ?_⟩
      ext j
      · by_cases hji : j = i <;>
          simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec, Pi.basisFun_apply,
            hji]
      · simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec, Pi.basisFun_apply]
  | inr i =>
      refine ⟨(0, fun j : Fin d => if j = i then (1 : ℤ) else 0), ?_⟩
      ext j
      · simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec, Pi.basisFun_apply]
      · by_cases hji : j = i <;>
          simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec, Pi.basisFun_apply,
            hji]

private theorem standardPhaseLattice_eq_span_prodBasis {d : ℕ} :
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

theorem standardPhasePoint_add {d : ℕ} (a b : StandardPhaseIndex d) :
    standardPhasePoint (a + b) = standardPhasePoint a + standardPhasePoint b := by
  ext i <;> simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec]

theorem standardPhasePoint_neg {d : ℕ} (a : StandardPhaseIndex d) :
    standardPhasePoint (-a) = -standardPhasePoint a := by
  ext i <;> simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec]

theorem standardPhasePoint_zsmul {d : ℕ} (n : ℤ) (a : StandardPhaseIndex d) :
    standardPhasePoint (n • a) = n • standardPhasePoint a := by
  ext i <;> simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec]

theorem standardPhasePoint_injective {d : ℕ} :
    Function.Injective (standardPhasePoint (d := d)) := by
  intro a b h
  apply Prod.ext
  · apply SchwartzGaborFrames.Common.intVec_injective
    exact congrArg Prod.fst h
  · apply SchwartzGaborFrames.Common.intVec_injective
    exact congrArg Prod.snd h

theorem exists_standardPhaseIndex_of_mem_standardPhaseLattice {d : ℕ}
    {p : PublicPhaseSpace d} (hp : p ∈ standardPhaseLattice (d := d)) :
    ∃ a : StandardPhaseIndex d, standardPhasePoint a = p := by
  unfold standardPhaseLattice at hp
  refine Submodule.span_induction
    (p := fun p : PublicPhaseSpace d =>
      fun _ => ∃ a : StandardPhaseIndex d, standardPhasePoint a = p)
    ?base ?zero ?add ?smul hp
  · rintro p ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · exact ⟨0, by ext i <;> simp [standardPhasePoint, SchwartzGaborFrames.Common.intVec]⟩
  · intro p q _hp _hq hp hq
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, standardPhasePoint_add a b⟩
  · intro n p _hp hp
    obtain ⟨a, rfl⟩ := hp
    exact ⟨n • a, standardPhasePoint_zsmul n a⟩

/--
Build the internal finite-index representative data from a standard phase lattice inclusion.

The target index is exactly the public `PublicLatticeIndex h`; the required finiteness follows
from the full-lattice hypotheses, so this construction never uses the `Nat.card = 0` infinite
fallback.
-/
def finiteIndexOverStandardOfLattice
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (h : standardPhaseLattice (d := d) ≤ Λ) :
    FiniteIndexOverStandard d (PublicLatticeIndex h) := by
  haveI : Finite (QuotientImage h) := by
    let Λspan : PublicPhaseSubgroup d :=
      Submodule.span ℤ
        (Set.range ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d))))
    have hEq : StandardBase d = Λspan := standardPhaseLattice_eq_span_prodBasis
    letI hdiscSpan : DiscreteTopology Λspan := inferInstance
    haveI hdiscBase : DiscreteTopology (StandardBase d) := hEq.symm ▸ hdiscSpan
    letI hZSpan : IsZLattice ℝ Λspan := inferInstance
    haveI : IsZLattice ℝ (StandardBase d) :=
      ⟨by simpa [hEq] using (IsZLattice.span_top (K := ℝ) (L := Λspan))⟩
    unfold QuotientImage StandardBase
    exact finite_latticeIndexQuotient_of_isZLattice h
  exact
    { lattice := Λ
      standard_le := h
      reps := quotientRepFin h
      reps_mem := quotientRepFin_mem h
      coset_complete := standard_coset_complete h
      coset_unique := standard_coset_unique h }

end CommonImpl

end SchwartzGaborFrames.BridgeLemmas

end
