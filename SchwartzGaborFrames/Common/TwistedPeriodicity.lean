/-
Copyright (c) 2026 Jaume de Dios. All rights reserved.
-/
import SchwartzGaborFrames.Common.CoordinateSpaces

/-!
# Common/TwistedPeriodicity

Euclidean-phase-space twisted periodicity law
`F(u + n, v + m) = exp(2π i ⟪n, v⟫) • F(u, v)`.

Uses the positive-sign Gabor/Zak convention.
-/

namespace SchwartzGaborFrames
namespace Common

open scoped Real Complex

/-! ### Definition block A: periodicity predicates -/

def IsZPhasePeriodic {q : ℕ} {E : Type*}
    (f : PhaseSlice q → E) : Prop :=
  ∀ (n m : Fin q → ℤ) (p : PhaseSlice q), f (phaseShift n m p) = f p

noncomputable def twistPhase {q : ℕ} (n : Fin q → ℤ) (v : RealCoord q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (dotProduct (intVec n) v : ℂ))

theorem twistPhase_continuous {q : ℕ} (n : Fin q → ℤ) :
    Continuous (twistPhase n) := by
  unfold twistPhase dotProduct
  continuity

def IsTwistedPeriodic {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : PhaseSlice q → E) : Prop :=
  ∀ (n m : Fin q → ℤ) (p : PhaseSlice q),
    F (phaseShift n m p) = twistPhase n p.2 • F p

/-- Scalar Zak-quasiperiodicity on standard phase space.

This is definitionally the same law as `IsTwistedPeriodic`, specialized to scalar-valued functions
on `PhaseSpace d`. It is named separately because the `C_Z` upgrade talks about scalar continuous
Zak representatives rather than vector-valued twisted maps. -/
def IsZakQuasiperiodic {d : ℕ} (F : PhaseSpace d → ℂ) : Prop :=
  ∀ (n m : Fin d → ℤ) (p : PhaseSpace d),
    F (phaseShift n m p) = twistPhase n p.2 * F p

theorem isZakQuasiperiodic_iff_isTwistedPeriodic {d : ℕ} (F : PhaseSpace d → ℂ) :
    IsZakQuasiperiodic F ↔ IsTwistedPeriodic F := by
  rfl

/-! ### Public theorem block B: algebra of the twist factor -/

theorem twistPhase_shift_freq {q : ℕ} (n m : Fin q → ℤ) (v : RealCoord q) :
    twistPhase n (v + intVec m) = twistPhase n v := by
  unfold twistPhase
  have hdotR :
      dotProduct (intVec n) (v + intVec m) =
        dotProduct (intVec n) v + dotProduct (intVec n) (intVec m) := by
    unfold dotProduct
    calc
      ∑ x, intVec n x * (v + intVec m) x
          = ∑ x, (intVec n x * v x + intVec n x * intVec m x) := by
              refine Finset.sum_congr rfl ?_
              intro x _
              simp [intVec, mul_add]
      _ = ∑ x, intVec n x * v x + ∑ x, intVec n x * intVec m x := by
            rw [Finset.sum_add_distrib]
  have hdot :
      (dotProduct (intVec n) (v + intVec m) : ℂ) =
        (dotProduct (intVec n) v : ℂ) + (dotProduct (intVec n) (intVec m) : ℂ) :=
    by
      simpa using congrArg (fun t : ℝ => (t : ℂ)) hdotR
  have hpair :
      Complex.exp (2 * Real.pi * Complex.I * (dotProduct (intVec n) (intVec m) : ℂ)) = 1 := by
    let k : ℤ := ∑ i, n i * m i
    have hpairing : (dotProduct (intVec n) (intVec m) : ℂ) = (k : ℂ) := by
      simp [k, dotProduct, intVec]
    rw [hpairing]
    have hexp : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hdot, mul_add, Complex.exp_add, hpair, mul_one]

theorem norm_twistPhase {q : ℕ} (n : Fin q → ℤ) (v : RealCoord q) :
    ‖twistPhase n v‖ = 1 := by
  simp [twistPhase, Complex.norm_exp]

theorem twistPhase_add_time {q : ℕ} (n n' : Fin q → ℤ) (v : RealCoord q) :
    twistPhase (n + n') v = twistPhase n v * twistPhase n' v := by
  unfold twistPhase
  have hdot :
      (dotProduct (intVec (n + n')) v : ℂ) =
        (dotProduct (intVec n) v : ℂ) + (dotProduct (intVec n') v : ℂ) := by
    simp [dotProduct, intVec, Finset.sum_add_distrib, add_mul]
  rw [hdot, mul_add, Complex.exp_add]

/-! ### Public theorem block C: derived periodicity facts -/

theorem IsTwistedPeriodic.norm {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSlice q → E} (_hF : IsTwistedPeriodic F) :
    IsZPhasePeriodic (fun p => ‖F p‖) := by
  intro n m p
  simp only
  rw [_hF n m p, norm_smul, norm_twistPhase, one_mul]

theorem IsTwistedPeriodic.normalize {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : PhaseSlice q → E}
    (_hF : IsTwistedPeriodic F) (_hF_nonzero : ∀ p, F p ≠ 0) :
    IsTwistedPeriodic (fun p => ‖F p‖⁻¹ • F p) := by
  intro n m p
  simp only
  rw [_hF n m p, norm_smul, norm_twistPhase, one_mul]
  simpa using smul_comm ‖F p‖⁻¹ (twistPhase n p.2) (F p)

/-! ### Private helper block A: exponential simplifications (agents: stubs for proof work) -/

private theorem twistPhase_intVec_integer_pairing {q : ℕ} (n m : Fin q → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (dotProduct (intVec n) (intVec m) : ℂ)) = 1 := by
  let k : ℤ := ∑ i, n i * m i
  have hdot : (dotProduct (intVec n) (intVec m) : ℂ) = (k : ℂ) := by
    simp [k, dotProduct, intVec]
  rw [hdot]
  have hexp : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem twistPhase_shift_time_eq {q : ℕ} (n m : Fin q → ℤ) (v : RealCoord q) :
    twistPhase n (v + intVec m) = twistPhase n v := by
  exact twistPhase_shift_freq n m v

end Common
end SchwartzGaborFrames
