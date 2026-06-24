/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Project/FiniteIndexCriterion/GenericCoefficients

Finite-dimensional genericity lemmas for the positive standard construction.

The coefficient-selection step in M1 excludes finitely many bad coefficient charts.  Each chart is
the range of a smooth map from a strictly lower-dimensional real coordinate space.  This file keeps
that geometric fact independent of the Gabor/Zak layer.
-/

namespace SchwartzGaborFrames
namespace Project
namespace FiniteIndexCriterion

open scoped Real ENNReal

/-- A `C¹` map from `ℝ^p` to `ℝ^q`, with `p < q`, has dense-complement range. -/
theorem c1_range_dense_compl_of_dim_lt {p q : ℕ} (hpq : p < q)
    (F : (Fin p → ℝ) → Fin q → ℝ) (hF : ContDiff ℝ 1 F) :
    Dense (Set.range F)ᶜ :=
  ContDiff.dense_compl_range_of_finrank_lt_finrank hF (by simpa using hpq)

/-- A smooth map from `ℝ^p` to `ℝ^q`, with `p < q`, has dense-complement range. -/
theorem smooth_range_dense_compl_of_dim_lt {p q : ℕ} (hpq : p < q)
    (F : (Fin p → ℝ) → Fin q → ℝ) (hF : ContDiff ℝ ((⊤ : ℕ∞)) F) :
    Dense (Set.range F)ᶜ :=
  c1_range_dense_compl_of_dim_lt hpq F (hF.of_le (by simp))

/-- A `C¹` map on an open subset of a finite-dimensional real normed space has image Hausdorff
dimension at most the dimension of the source. -/
theorem contDiffOn_open_image_dimH_le_finrank
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U) :
    dimH (G '' U) ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
  calc
    dimH (G '' U) ≤ dimH U := by
      refine dimH_image_le_of_locally_lipschitzOn fun x hx => ?_
      obtain ⟨C, t, ht, hGt⟩ := (hG.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hGt⟩
    _ ≤ dimH (Set.univ : Set E) := dimH_mono (Set.subset_univ U)
    _ = (Module.finrank ℝ E : ℝ≥0∞) := Real.dimH_univ_eq_finrank E

/-- A `C¹` image of an open subset of a strictly lower-dimensional finite-dimensional real normed
space has dense complement. -/
theorem contDiffOn_open_image_dense_compl_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hEF : Module.finrank ℝ E < Module.finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U) :
    Dense (G '' U)ᶜ :=
  dense_compl_of_dimH_lt_finrank <|
    (contDiffOn_open_image_dimH_le_finrank hU hG).trans_lt (Nat.cast_lt.2 hEF)

/-- A finite union of `C¹` images of open subsets of a strictly lower-dimensional source has dense
complement. -/
theorem finite_contDiffOn_open_images_dense_compl_of_finrank_lt
    {ι E F : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : Module.finrank ℝ E < Module.finrank ℝ F)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (G : ι → E → F) (hG : ∀ i, ContDiffOn ℝ 1 (G i) (U i)) :
    Dense (⋃ i : ι, G i '' U i)ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  have hle : (⨆ i : ι, dimH (G i '' U i)) ≤
      (Module.finrank ℝ E : ℝ≥0∞) := by
    refine iSup_le ?_
    intro i
    exact contDiffOn_open_image_dimH_le_finrank (hU i) (hG i)
  exact lt_of_le_of_lt hle (Nat.cast_lt.2 hEF)

/-- A finite union of `C¹` lower-dimensional ranges still has dense complement. -/
theorem finite_c1_ranges_dense_compl_of_dim_lt {ι : Type*} [Finite ι]
    {p q : ℕ} (hpq : p < q)
    (F : ι → (Fin p → ℝ) → Fin q → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) :
    Dense (⋃ i : ι, Set.range (F i))ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  have hle : (⨆ i : ι, dimH (Set.range (F i))) ≤
      (Module.finrank ℝ (Fin p → ℝ) : ℝ≥0∞) := by
    refine iSup_le ?_
    intro i
    exact (hF i).dimH_range_le
  have hfin : Module.finrank ℝ (Fin p → ℝ) < Module.finrank ℝ (Fin q → ℝ) := by
    simpa using hpq
  exact lt_of_le_of_lt hle (ENNReal.coe_lt_coe.2 (Nat.cast_lt.2 hfin))

/-- A finite union of smooth lower-dimensional ranges still has dense complement. -/
theorem finite_smooth_ranges_dense_compl_of_dim_lt {ι : Type*} [Finite ι]
    {p q : ℕ} (hpq : p < q)
    (F : ι → (Fin p → ℝ) → Fin q → ℝ)
    (hF : ∀ i, ContDiff ℝ ((⊤ : ℕ∞)) (F i)) :
    Dense (⋃ i : ι, Set.range (F i))ᶜ :=
  finite_c1_ranges_dense_compl_of_dim_lt hpq F fun i => (hF i).of_le (by simp)

/-- Dimension inequality for the bad coefficient charts in M1.

The bad chart parameters have real dimension `2*d + 2*r*(K-N)`, while all coefficients have real
dimension `2*r*K`. The strict inequality is exactly `d < r*N`, after using `N ≤ K`. -/
theorem coefficient_bad_chart_dimension_lt {d r N K : ℕ}
    (hgt : d < r * N) (hNK : N ≤ K) :
    2 * d + 2 * r * (K - N) < 2 * r * K := by
  have hK : K = N + (K - N) := by omega
  rw [hK, Nat.add_sub_cancel_left]
  nlinarith

end FiniteIndexCriterion
end Project
end SchwartzGaborFrames
