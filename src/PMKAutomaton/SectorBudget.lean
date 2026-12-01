import PersistenceMechanics.OperationalClock
import PMAction.AlignedRestPhase
import PMAction.GeneratorSelection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Sector cKf: the conditional two-stream clock law and its budget boundary

The dispersion is that of the existing two-stream comparator, with centered
principal phase E = arccos(cos m*cos k), m=x/2. It is not a dispersion theorem
for every member of the aligned root-link family. The characteristic equation
is reused from `TwoStreamDispersion.M_eigenvalue_plus`.

Where sin E is nonzero, the group velocity is cos m*sin k/sin E and
1-v^2 = sin(m)^2/sin(E)^2. On 0<m<pi the internal rate sin m/sin E is
positive and equals sqrt(1-v^2). It equals one at zero momentum. This is a
lattice time-dilation identity for this branch and this rate definition,
not a derived maintenance frequency for a physical sector. For 0<m<=pi/2
it is nonincreasing with |k| up to pi/2. The entire principal momentum zone
is not monotone: at m=pi/6 the rate rises from 1/2 at k=pi/2 to one at k=pi.
Without a sign branch the square-root identity uses the absolute rate.

The principal one-line phase bound is pi per tick. A phase resource account
can use `OperationalClock.demand`; to identify its c*K*f with E one must
supply the billing equality explicitly. In particular K turns per refresh
and refresh frequency 1/43 give demand c*K/43, bounded by pi exactly when
c*K <= pi*43. No conversion from turns to phase is inserted. A massless
stream has zero turn phase but positive E at nonzero momentum: a turn-only
bill cannot be the whole phase bill. If every move or turn is billed, moves
must also occur in K; turn count alone does not count all those operations.

With no disturbances, the generic response model permits f=0 at every K.
It cannot by itself force m=0. In the existing classical turn account with
positive opportunity counts, `GeneratorSelection.most_persistent_iff_zero`
does select p=0, whose existing centered rest phase is zero. We prove that
restricted conclusion, not a new minimum for the full native generator
family. The disturbance a sector must answer, its primitive work, phase
billing and tick calibration remain named open inputs. No disturbance on
the aligned substrate is chosen here.
-/
noncomputable section
namespace PMKAutomaton.SectorBudget
open PMAction PersistenceMechanics

/-- Centered principal phase of the existing two-stream symbol. -/
def energy (m k : ℝ) : ℝ := Real.arccos (Real.cos m*Real.cos k)

def velocity (m k E : ℝ) : ℝ := Real.cos m*Real.sin k/Real.sin E

/-- The internal-rate ratio of this dispersion branch, not a selected tick flux. -/
def internalRate (m k : ℝ) : ℝ := Real.sin m/Real.sin (energy m k)

private theorem cos_product_bound (m k : ℝ) :
    -1 ≤ Real.cos m*Real.cos k ∧ Real.cos m*Real.cos k ≤ 1 := by
  apply abs_le.mp
  rw [abs_mul]
  calc
    |Real.cos m| * |Real.cos k| ≤ 1*1 :=
      mul_le_mul (Real.abs_cos_le_one m) (Real.abs_cos_le_one k) (abs_nonneg _) (by norm_num)
    _ = 1 := by ring

theorem cos_energy (m k : ℝ) : Real.cos (energy m k) = Real.cos m*Real.cos k :=
  Real.cos_arccos (cos_product_bound m k).1 (cos_product_bound m k).2

/-- Reuse the certified characteristic equation at x=2m. -/
theorem certified_dispersion (m k : ℝ) :
    (Complex.exp ((m : ℂ)*Complex.I)*Complex.exp ((energy m k : ℝ)*Complex.I))^2 -
      (TwoStreamDispersion.M (2*m) k).trace *
        (Complex.exp ((m : ℂ)*Complex.I)*Complex.exp ((energy m k : ℝ)*Complex.I)) +
      (TwoStreamDispersion.M (2*m) k).det = 0 := by
  simpa using TwoStreamDispersion.M_eigenvalue_plus (2*m) k (energy m k)
    (by simpa using cos_energy m k)

/-- Exact algebraic law on every nonsingular dispersion branch. -/
theorem velocity_identity (m k E : ℝ)
    (hcos : Real.cos E = Real.cos m*Real.cos k) (hE : Real.sin E ≠ 0) :
    1-velocity m k E ^ 2 = Real.sin m ^ 2 / Real.sin E ^ 2 := by
  have hs := congrArg (fun x : ℝ => x^2) hcos
  have hk := congrArg (fun x : ℝ => Real.cos m^2*x) (Real.sin_sq_add_cos_sq k)
  unfold velocity
  field_simp [hE]
  nlinarith [Real.sin_sq_add_cos_sq E, Real.sin_sq_add_cos_sq m]

/-- A sign-free version is required away from a positive rest-phase branch. -/
theorem dilation_absolute (m k E : ℝ)
    (hcos : Real.cos E = Real.cos m*Real.cos k) (hE : Real.sin E ≠ 0) :
    Real.sqrt (1-velocity m k E^2) = |Real.sin m/Real.sin E| := by
  rw [velocity_identity m k E hcos hE, ← div_pow, Real.sqrt_sq_eq_abs]

/-- Nonzero sin E alone does not fix the sign of the internal rate. -/
theorem signed_branch_counterexample :
    Real.sin (energy (-(Real.pi/2)) 0) = 1 ∧
    internalRate (-(Real.pi/2)) 0 = -1 ∧
    Real.sqrt (1-velocity (-(Real.pi/2)) 0 (energy (-(Real.pi/2)) 0)^2) = 1 := by
  norm_num [energy, internalRate, velocity]

private theorem sin_energy_pos (m k : ℝ) (hm : 0 < m) (hmpi : m < Real.pi) :
    0 < Real.sin (energy m k) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hm hmpi
  have hmk := Real.sin_sq_add_cos_sq m
  have hkk := Real.sin_sq_add_cos_sq k
  have hksq : Real.cos k ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin k)]
  have hp : (Real.cos m*Real.cos k)^2 < 1 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.cos m)) (sub_nonneg.mpr hksq)]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact Real.arccos_pos.mpr (by nlinarith)
  · exact Real.arccos_lt_pi.mpr (by nlinarith)

/-- Lattice time dilation on the positive principal rest branch. -/
theorem lattice_time_dilation (m k : ℝ) (hm : 0 < m) (hmpi : m < Real.pi) :
    internalRate m k = Real.sqrt (1-velocity m k (energy m k)^2) := by
  have hE := sin_energy_pos m k hm hmpi
  rw [dilation_absolute m k (energy m k) (cos_energy m k) hE.ne']
  exact (abs_of_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi hm hmpi) hE)).symm

/-- The stated velocity really is the derivative of the principal phase. -/
theorem energy_hasDerivAt (m k : ℝ) (hm : 0 < m) (hmpi : m < Real.pi) :
    HasDerivAt (energy m) (velocity m k (energy m k)) k := by
  have hE := sin_energy_pos m k hm hmpi
  have hp : Real.cos m*Real.cos k ≠ -1 := by
    intro h
    have hs : Real.sin (energy m k) = 0 := by simp [energy, h]
    exact hE.ne' hs
  have hq : Real.cos m*Real.cos k ≠ 1 := by
    intro h
    have hs : Real.sin (energy m k) = 0 := by simp [energy, h]
    exact hE.ne' hs
  have hd := (Real.hasDerivAt_arccos hp hq).comp k
    ((Real.hasDerivAt_cos k).const_mul (Real.cos m))
  have hcoef : velocity m k (energy m k) =
      -(1/Real.sqrt (1-(Real.cos m*Real.cos k)^2)) * (Real.cos m * -Real.sin k) := by
    unfold velocity energy
    rw [Real.sin_arccos]
    ring
  rw [hcoef]
  exact hd

theorem rate_at_rest (m : ℝ) (hm : 0 < m) (hmpi : m < Real.pi) :
    internalRate m 0 = 1 := by
  simp only [internalRate, energy, Real.cos_zero, mul_one,
    Real.arccos_cos hm.le hmpi.le]
  exact div_self (Real.sin_pos_of_pos_of_lt_pi hm hmpi).ne'

theorem rate_even (m k : ℝ) : internalRate m |k| = internalRate m k := by
  simp only [internalRate, energy, Real.cos_abs]

/-- The monotone portion is the central half-zone; it is not the whole zone. -/
theorem rate_antitone_central (m a b : ℝ) (hm : 0 < m) (hmpi : m ≤ Real.pi/2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi/2) : internalRate m b ≤ internalRate m a := by
  have hmp : m < Real.pi := by linarith [Real.pi_pos]
  have hcm : 0 ≤ Real.cos m := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hmpi⟩
  have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb⟩
  have hca : Real.cos b ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hab
  have he : energy m a ≤ energy m b :=
    Real.arccos_le_arccos (mul_le_mul_of_nonneg_left hca hcm)
  have heb : energy m b ≤ Real.pi/2 :=
    Real.arccos_le_pi_div_two.mpr (mul_nonneg hcm hcb)
  have hnonneg : 0 ≤ energy m a := Real.arccos_nonneg _
  have hea : -(Real.pi/2) ≤ energy m a := by linarith [Real.pi_pos]
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two hea heb he
  exact div_le_div_of_nonneg_left (Real.sin_pos_of_pos_of_lt_pi hm hmp).le
    (sin_energy_pos m a hm hmp) hs

theorem rate_antitone_abs (m a b : ℝ) (hm : 0 < m) (hmpi : m ≤ Real.pi/2)
    (hab : |a| ≤ |b|) (hb : |b| ≤ Real.pi/2) : internalRate m b ≤ internalRate m a := by
  rw [← rate_even m b, ← rate_even m a]
  exact rate_antitone_central m |a| |b| hm hmpi (abs_nonneg a) hab hb

/-- Strict decrease holds inside the nondegenerate central branch. -/
theorem rate_strict_central (m a b : ℝ) (hm : 0 < m) (hmpi : m < Real.pi/2)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi/2) : internalRate m b < internalRate m a := by
  have hmp : m < Real.pi := by linarith [Real.pi_pos]
  have hcm : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmpi⟩
  have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb⟩
  have hca : Real.cos b < Real.cos a :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two ha hb hab
  have he : energy m a < energy m b := Real.strictAntiOn_arccos
    (cos_product_bound m b) (cos_product_bound m a) (mul_lt_mul_of_pos_left hca hcm)
  have heb : energy m b ≤ Real.pi/2 :=
    Real.arccos_le_pi_div_two.mpr (mul_nonneg hcm.le hcb)
  have hea0 : 0 ≤ energy m a := Real.arccos_nonneg _
  have heb0 : 0 ≤ energy m b := Real.arccos_nonneg _
  have hs : Real.sin (energy m a) < Real.sin (energy m b) := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], he.le.trans heb⟩
    ⟨by linarith [Real.pi_pos], heb⟩ he
  exact div_lt_div_of_pos_left (Real.sin_pos_of_pos_of_lt_pi hm hmp)
    (sin_energy_pos m a hm hmp) hs

theorem rate_strict_abs (m a b : ℝ) (hm : 0 < m) (hmpi : m < Real.pi/2)
    (hab : |a| < |b|) (hb : |b| ≤ Real.pi/2) : internalRate m b < internalRate m a := by
  rw [← rate_even m b, ← rate_even m a]
  exact rate_strict_central m |a| |b| hm hmpi (abs_nonneg a) hab hb

/-- At the edge of the rest branch the rate is flat, not strictly decreasing. -/
theorem maximal_rest_flat (k : ℝ) : internalRate (Real.pi/2) k = 1 := by
  simp [internalRate, energy]

theorem rate_at_half_zone (m : ℝ) : internalRate m (Real.pi/2) = Real.sin m := by
  simp [internalRate, energy]

theorem rate_at_zone_edge (m : ℝ) (hm : 0 < m) (hmpi : m < Real.pi) :
    internalRate m Real.pi = 1 := by
  simp only [internalRate, energy, Real.cos_pi, mul_neg_one, Real.arccos_neg,
    Real.arccos_cos hm.le hmpi.le, Real.sin_pi_sub]
  exact div_self (Real.sin_pos_of_pos_of_lt_pi hm hmpi).ne'

/-- An explicit principal-zone increase refutes global decrease in |k|. -/
theorem principal_zone_counterexample :
    Real.pi/2 < Real.pi ∧
    internalRate (Real.pi/6) (Real.pi/2) = 1/2 ∧
    internalRate (Real.pi/6) Real.pi = 1 := by
  refine ⟨by linarith [Real.pi_pos], ?_, ?_⟩
  · rw [rate_at_half_zone, Real.sin_pi_div_six]
  · exact rate_at_zone_edge _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Recover the per-tick principal aliasing bound from the existing line bound. -/
theorem phase_budget (z : ℂ) : AlignedRestPhase.eigenphase z ≤ Real.pi := by
  have h := AlignedRestPhase.line_phase_bound z
  change 43*AlignedRestPhase.eigenphase z ≤ Real.pi*43 at h
  linarith

/-- Independent additive lines do not share one line's pi budget. -/
theorem two_lines_exceed_one_line :
    Real.pi < ∑ _ : Fin 2, AlignedRestPhase.eigenphase (-1 : ℂ) := by
  norm_num [AlignedRestPhase.eigenphase]
  linarith [Real.pi_pos]

theorem energy_budget (m k : ℝ) : energy m k ≤ Real.pi :=
  phase_budget ((Real.cos m*Real.cos k : ℝ) : ℂ)

/-- A phase-resource bill is a cKf bound only with its billing equality supplied. -/
theorem sector_cKf (m k c K f : ℝ)
    (hbill : OperationalClock.demand c K f = energy m k) :
    OperationalClock.demand c K f ≤ Real.pi := by
  rw [hbill]
  exact energy_budget m k

/-- The generic frequency/work trade-off, instantiated with a one-line phase bill. -/
theorem sector_tradeoff (m k c K f : ℝ) (hc : 0 < c) (hK : 0 < K)
    (hbill : OperationalClock.demand c K f = energy m k) :
    f ≤ Real.pi/(c*K) :=
  OperationalClock.budget_tradeoff c K f Real.pi hc hK (sector_cKf m k c K f hbill)

/-- A supplied threat in the stated response model must fit that same bill.
The threat, deadline, work and billing equality are explicit inputs. -/
theorem sector_response_budget (m k c K f lambda d : ℝ)
    (hresponse : OperationalClock.Response lambda f d) (hlambda : 0 < lambda)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hbill : OperationalClock.demand c K f = energy m k) :
    OperationalClock.demand c K (max lambda (1/d)) ≤ Real.pi :=
  OperationalClock.response_budget hresponse hlambda hc hK (sector_cKf m k c K f hbill)

/-- Turns per refresh times refreshes per tick. This is dimensional accounting,
not a derivation of the toll or of equality to the walk's principal phase. -/
theorem refresh_bill (c K : ℝ) :
    OperationalClock.demand c K (1/43) ≤ Real.pi ↔
      c*K ≤ PMSubstrate.capacityTerm PMSubstrate.baseline := by
  change c*K*(1/43) ≤ Real.pi ↔ c*K ≤ Real.pi*43
  constructor <;> intro h <;> linarith

/-- Free streaming has phase even with zero rest phase and no turn bill. -/
theorem streaming_not_turn_bill (c f : ℝ) :
    energy 0 0 = 0 ∧ energy 0 (Real.pi/2) = Real.pi/2 ∧
    OperationalClock.demand c 0 f = 0 ∧
    OperationalClock.demand c 0 f ≠ energy 0 (Real.pi/2) := by
  have he : energy 0 (Real.pi/2) = Real.pi/2 := by simp [energy]
  refine ⟨by simp [energy], he, by simp [OperationalClock.demand], ?_⟩
  rw [he]
  simp only [OperationalClock.demand, mul_zero, zero_mul]
  linarith [Real.pi_pos]

/-- In cKf alone the idle rate ties every workload, not just the zero one. -/
theorem idle_does_not_select_work :
    OperationalClock.demand 1 0 0 = OperationalClock.demand 1 1 0 ∧
    (0 : ℝ) ≠ 1 := by norm_num [OperationalClock.demand]

/-- An idle generic clock also admits a nonzero principal rest parameter.
Thus the generic budget alone does not select the massless branch. -/
theorem idle_nonzero_rest_parameter (d : ℝ) :
    ∃ m : ℝ, 0 < m ∧ m < Real.pi ∧ energy m 0 = m ∧
      OperationalClock.demand 1 1 0 = 0 ∧ Nonempty (OperationalClock.Response 0 0 d) := by
  refine ⟨Real.pi/2, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_,
    (OperationalClock.no_disturbance d).1⟩
  · simp [energy]
  · simp [OperationalClock.demand]

/-- No disturbance forces maintenance in the generic model. -/
theorem no_disturbance_idle (d : ℝ) : Nonempty (OperationalClock.Response 0 0 d) :=
  (OperationalClock.no_disturbance d).1

/-- With no extra response constraint, reuse the exact classical selection
criterion. This theorem is about its supplied positive opportunity account. -/
theorem no_disturbance_turn_minimum
    (N : PMAction.GeneratorConstraints.BreakerRelation → ℕ) (hN : ∀ i, 0 < N i)
    (p : PMAction.GeneratorConstraints.BreakerRelation → ℝ) (hp : GeneratorSelection.Feasible p)
    (beta : ℝ) (hbeta : 0 < beta) (lambda : ℝ) (_hlambda : lambda = 0)
    (hbest : ∀ q, GeneratorSelection.Feasible q →
      Real.exp (-beta*GeneratorSelection.turnCost N q) ≤
        Real.exp (-beta*GeneratorSelection.turnCost N p)) :
    p = 0 ∧ ∀ i, TwoStreamDispersion.restPhase (RestPhaseBridge.centeredRate (p i)) = 0 := by
  have hz := (GeneratorSelection.most_persistent_iff_zero N hN p hp beta hbeta).1 hbest
  refine ⟨hz, ?_⟩
  intro i
  rw [hz]
  simp [RestPhaseBridge.centered_rate_formula, TwoStreamDispersion.restPhase]

end PMKAutomaton.SectorBudget
