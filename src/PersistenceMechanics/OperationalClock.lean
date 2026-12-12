import PersistenceMechanics.WorkSelection
import PersistenceMechanics.EffectiveAction
import PersistenceMechanics.Accounting

/-!
# Operational budgets, relative clocks and necessary response

The toll c is cost per operation, K is operations per update, and f is
updates per unit time at a fixed unit of measure. Their product c*K*f is the
operational action (per tick when the time unit is a tick). `demand` is its generic Lean name. This is
accounting, not a selected workload or a requirement to keep updating.
`WorkSelection.capacity_bound` supplies the normalized service budget;
`Service.persistent_cycle_service` supplies the queue balance below.
`EffectiveAction.width` converts an already supplied cost to attenuation.
It does not identify coherent phase with resource expenditure.

The clock count f*T is the real, constant-flux count over time T. It is not
an integer count of periodic ticks on an arbitrary finite interval. Rates
compare over a common nonzero interval; the denominator rate must be nonzero.

For necessary response we state a particular model. One update can answer
at most one unit request. A conserved fluid queue has constant arrival rate
lambda, constant service s <= f and bounded backlog over repeating unit
intervals. Positive arrival rate also requires a periodic clock with gap g,
f*g=1. Requests may arrive at any phase. They are answered at the next tick,
so a universal deadline d requires g <= d. This worst-case deadline model
adds a latency condition to queue stability; mean arrival rate alone cannot
supply it. The exact feasible lower rate is max(lambda,1/d) when both lambda
and d are positive. With no arrivals the clock may stop and rate zero is
attained. An enabled idle clock or a separate maintenance requirement would
be additional data.

Parent costs sum supplied disjoint subsystem accounts. The statement assumes
that all parent work is assigned to those accounts, including any interface
work; it does not prove that interfaces are free or that a decomposition is
physically complete. `Accounting.aggregate_is_work_weighted` remains the
canonical ratio identity for such additive accounts. `OperationalBilling` gives the
owned-operation/common-clock bridge from a supplied local work-debt recurrence and bounded
backlog to the global phase equality. It does not derive that physical coupling or its price.
-/
noncomputable section
namespace PersistenceMechanics.OperationalClock
open Finset

/-- Operational action per chosen clock unit (per tick for a tick-normalized execution). -/
def demand (c K f : ℝ) : ℝ := c*K*f

/-- The finite budget bounds update frequency for positive toll and work. -/
theorem budget_tradeoff (c K f Dmax : ℝ) (hc : 0 < c) (hK : 0 < K)
    (hbudget : demand c K f ≤ Dmax) : f ≤ Dmax/(c*K) := by
  apply (le_div_iff₀ (mul_pos hc hK)).2
  simpa [demand, mul_comm] using hbudget

/-- Apply the existing unit-capacity queue theorem, with total work c*K.
Scaling to another budget requires an explicit choice of resource units. -/
theorem service_budget {I : Type*} [Fintype I] (work : I → ℝ)
    (c K f : ℝ) (hwork : ∑ i, work i = c*K)
    (h : WorkSelection.Feasible work f) : demand c K f ≤ 1 := by
  have hb := WorkSelection.capacity_bound h
  rw [hwork] at hb
  simpa [demand, mul_comm] using hb

/-- Real count for a constant update flux. -/
def tickCount (f T : ℝ) : ℝ := f*T

theorem relative_clocks (f1 f2 T : ℝ) (hf : f2 ≠ 0) (hT : T ≠ 0) :
    tickCount f1 T / tickCount f2 T = f1/f2 := by
  unfold tickCount
  field_simp

/-- Bounded conserved service and the next-tick worst-case deadline model. -/
structure Response (lambda f d : ℝ) where
  service : ℝ
  queue : ℕ → Fin 2 → ℝ
  bound : ℝ
  service_nonneg : 0 ≤ service
  capacity : service ≤ f
  step : ∀ n (t : Fin 1),
    queue n t.succ = queue n t.castSucc + lambda*1-service
  link : ∀ n, queue (n+1) 0 = queue n (Fin.last 1)
  bounded : ∀ n, 0 ≤ queue n 0 ∧ queue n 0 ≤ bound
  clock : lambda = 0 ∨ ∃ gap : ℝ, 0 < gap ∧ f*gap = 1 ∧ gap ≤ d

/-- Reuse cycle service balance; there is no new bounded-backlog proof. -/
theorem response_service {lambda f d : ℝ} (h : Response lambda f d) :
    h.service = lambda := by
  have hs := Service.persistent_cycle_service h.queue (fun _ : Fin 1 => (1 : ℝ))
    (fun _ => h.service) lambda h.bound h.step h.link h.bounded
  simpa using hs

theorem response_rate_nonneg {lambda f d : ℝ} (h : Response lambda f d) : 0 ≤ f :=
  h.service_nonneg.trans h.capacity

/-- Positive traffic forces both throughput and worst-phase latency bounds. -/
theorem necessary_response {lambda f d : ℝ} (h : Response lambda f d)
    (hlambda : 0 < lambda) (hd : 0 < d) : max lambda (1/d) ≤ f := by
  have ht : lambda ≤ f := by rw [← response_service h]; exact h.capacity
  have hf := response_rate_nonneg h
  rcases h.clock with hz | ⟨gap, hg, he, hgd⟩
  · linarith
  · apply max_le ht
    apply (div_le_iff₀ hd).2
    calc
      1 = f*gap := he.symm
      _ ≤ f*d := mul_le_mul_of_nonneg_left hgd hf

/-- Deadline positivity and the positive floor follow from the response
model itself when traffic is positive. -/
theorem necessary_response_positive {lambda f d : ℝ} (h : Response lambda f d)
    (hlambda : 0 < lambda) :
    0 < d ∧ 0 < max lambda (1/d) ∧ max lambda (1/d) ≤ f := by
  have hd : 0 < d := by
    rcases h.clock with hz | ⟨gap, hg, _, hgd⟩
    · linarith
    · exact hg.trans_le hgd
  exact ⟨hd, hlambda.trans_le (le_max_left _ _), necessary_response h hlambda hd⟩

/-- The necessary response reserves at least this much operational budget. -/
theorem response_budget {lambda f d c K Dmax : ℝ} (h : Response lambda f d)
    (hlambda : 0 < lambda) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hbudget : demand c K f ≤ Dmax) : demand c K (max lambda (1/d)) ≤ Dmax := by
  exact (mul_le_mul_of_nonneg_left (necessary_response_positive h hlambda).2.2
    (mul_nonneg hc hK)).trans hbudget

/-- Under constant fluid arrivals a next-tick batch fits one update.
This excludes an unstated arbitrary-burst guarantee. -/
theorem response_batch_fits {lambda f d gap : ℝ} (h : Response lambda f d)
    (hgap : 0 ≤ gap) (hperiod : f*gap = 1) : lambda*gap ≤ 1 := by
  have hc : lambda ≤ f := by rw [← response_service h]; exact h.capacity
  calc
    lambda*gap ≤ f*gap := mul_le_mul_of_nonneg_right hc hgap
    _ = 1 := hperiod

/-- A constant queue witnesses attainable service when the clock condition fits. -/
def constantResponse (lambda f d : ℝ) (hlambda : 0 ≤ lambda) (hcap : lambda ≤ f)
    (hclock : lambda = 0 ∨ ∃ gap : ℝ, 0 < gap ∧ f*gap = 1 ∧ gap ≤ d) :
    Response lambda f d where
  service := lambda
  queue := fun _ _ => 0
  bound := 0
  service_nonneg := hlambda
  capacity := hcap
  step := by intros; ring
  link := by intros; rfl
  bounded := by intros; exact ⟨le_rfl, le_rfl⟩
  clock := hclock

/-- The minimum rate is derived and attained in this explicit response model. -/
theorem minimum_response (lambda d : ℝ) (hlambda : 0 < lambda) (hd : 0 < d) :
    Nonempty (Response lambda (max lambda (1/d)) d) ∧
    ∀ f, Response lambda f d → max lambda (1/d) ≤ f := by
  have hf : 0 < max lambda (1/d) := hlambda.trans_le (le_max_left _ _)
  refine ⟨⟨constantResponse _ _ _ hlambda.le (le_max_left _ _) (Or.inr ?_)⟩,
    fun f h => necessary_response h hlambda hd⟩
  refine ⟨1/(max lambda (1/d)), by positivity, ?_, ?_⟩
  · exact mul_one_div_cancel hf.ne'
  · apply (div_le_iff₀ hf).2
    have h := (div_le_iff₀ hd).1 (le_max_right lambda (1/d))
    nlinarith

/-- No arrivals impose no maintenance or tick-rate floor in this model. -/
theorem no_disturbance (d : ℝ) : Nonempty (Response 0 0 d) ∧
    ∀ f, Response 0 f d → 0 ≤ f := by
  exact ⟨⟨constantResponse 0 0 d le_rfl le_rfl (Or.inl rfl)⟩,
    fun _ h => response_rate_nonneg h⟩

/-- Zero update frequency attains zero cost for every workload. -/
theorem idle_minimum (c K : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    demand c K 0 = 0 ∧ ∀ f, 0 ≤ f → demand c K 0 ≤ demand c K f := by
  constructor
  · simp [demand]
  · intro f hf
    simpa [demand] using mul_nonneg (mul_nonneg hc hK) hf

/-- Complete disjoint parent accounting is the sum, with no extra toll. -/
def parentDemand {I : Type*} [Fintype I] (c K f : I → ℝ) : ℝ :=
  ∑ i, demand (c i) (K i) (f i)

theorem parent_cost {I : Type*} [Fintype I] (c K f : I → ℝ) (T : ℝ) :
    parentDemand c K f * T = ∑ i, demand (c i) (K i) (f i)*T := by
  exact Finset.sum_mul _ _ _

theorem shared_parent {I : Type*} [Fintype I] (c f : ℝ) (K : I → ℝ) :
    parentDemand (fun _ => c) K (fun _ => f) = demand c (∑ i, K i) f := by
  simp only [parentDemand, demand, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Reuse the existing width definition on a nonzero observation interval. -/
theorem effective_width (beta c K f T : ℝ) (hT : T ≠ 0) :
    EffectiveAction.width beta (demand c K f * T) T = beta*demand c K f := by
  unfold EffectiveAction.width
  field_simp

end PersistenceMechanics.OperationalClock
