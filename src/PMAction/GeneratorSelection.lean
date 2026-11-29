import PMAction.GeneratorConstraints
import PMAction.RestPhaseBridge
import PMAction.PersistenceSelection
import PersistenceMechanics.EffectiveAction
import PersistenceMechanics.SelectionSymmetry

/-!
# What existing action selection can and cannot select

No operational-action rate on the full admitted root-generator family is
defined in the tree. CoherentAction and EffectiveAction take coherent phase
and attenuation cost as separate inputs. Selection takes the candidate
costs. LawSelection selects a label sampling law under its specified log
cost, not a real-time generator. CompletionSelection prices a supplied
invisible completion, not the visible Hamiltonian or its required workload.

The theorems below keep these scopes. At fixed supplied attenuation cost,
EffectiveAction is blind to phase. If a generator cost is scale invariant,
the existing unique-minimizer test excludes a nonzero unique minimum. Scale
invariance is a hypothesis, not a consequence of a continuous parameter.

The existing two-stream classical turn account has a different conclusion.
For supplied positive numbers of opportunities in each sector, expected
turn cost is sum N_k*p_k. On 0 <= p_k < 1/2 its unique cheapest profile is
zero. On the strictly positive domain there is no minimum: halving all p
lowers cost. These are results for that account, not a physical vacuum or
particle selection. No workload that forces nonzero turns is derived.

The original-tick lazy generator is r(p)*I-r(p)*P, r(p)=-log(1-2p)/2.
Its centered flip coupling is -r(p), with principal period phase
Delta*arccos(cos(r(p))). The two-tick NativeDetuning convention has twice
that coupling. No theorem identifies a native configuration's complete
action with this classical turn account, nor selects p_k for the clock,
reference or neither sector. No physical premise is inserted to do so.

Missing selection input: a derived operational-action rate for each admitted
native execution at fixed required workload and tick calibration. Constructing
those executions and counting their required primitive work would remove
this input. The input is not assumed by any theorem in this module.
-/
noncomputable section
namespace PMAction.GeneratorSelection
open Matrix GeneratorConstraints TwoStreamDispersion
open PersistenceMechanics

/-- The supplied attenuation projection cannot compare coherent phases. -/
theorem fixed_cost_phase_tie (a b beta cost : ℝ) :
    Complex.normSq (EffectiveAction.amplitude a beta cost) =
      Complex.normSq (EffectiveAction.amplitude b beta cost) := by
  rw [EffectiveAction.amplitude_normSq, EffectiveAction.amplitude_normSq]

/-- The two compared rotations can be genuinely different turn operators. -/
theorem distinct_turn_operators :
    LocalUnitary.rotation flip 0 ≠ LocalUnitary.rotation flip (Real.pi/2) := by
  intro h
  have he := congrArg (fun M : Matrix Directions Directions ℂ => M (.inl ()) (.inl ())) h
  norm_num [LocalUnitary.rotation, TwoStreamDispersion.flip] at he

variable {X I B G : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Monoid G]

/-- Conditional tie only: the physical cost's scale invariance is not supplied. -/
theorem scale_invariant_tie (D : Data X I B G)
    (cost : Matrix (Index X I) (Index X I) ℂ → ℝ)
    (hcost : ∀ H, Admissible D H → cost ((2 : ℂ) • H) = cost H)
    (H : Matrix (Index X I) (Index X I) ℂ) (h : Admissible D H) (hne : H ≠ 0) :
    ∃ J, Admissible D J ∧ J ≠ H ∧ cost J = cost H := by
  have hm : (2 : ℂ) • H ≠ H := by
    intro he
    apply hne
    ext i j
    have hij := congrArg (fun M : Matrix (Index X I) (Index X I) ℂ => M i j) he
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    change H i j = 0
    linear_combination hij
  let family := {K : Matrix (Index X I) (Index X I) ℂ // Admissible D K}
  let T : family → family := fun K => ⟨(2 : ℂ) • K.val, scale_admissible D K.property 2⟩
  have moved : T ⟨H,h⟩ ≠ ⟨H,h⟩ := fun he => hm (congrArg Subtype.val he)
  obtain ⟨J, hJ, hc⟩ := SelectionSymmetry.exists_tied_of_moved
    (fun K : family => cost K.val) T ⟨H,h⟩ (fun K => hcost K.val K.property) moved
  refine ⟨J.val, J.property, ?_, hc⟩
  intro he
  exact hJ (Subtype.ext he)

/-- The existing fixed-minimizer test, applied on the admitted subtype. -/
theorem scale_invariant_unique_zero (D : Data X I B G)
    (cost : Matrix (Index X I) (Index X I) ℂ → ℝ)
    (hcost : ∀ H, Admissible D H → cost ((2 : ℂ) • H) = cost H)
    (H : Matrix (Index X I) (Index X I) ℂ) (h : Admissible D H)
    (hmin : ∀ J, Admissible D J → cost H ≤ cost J)
    (huniq : ∀ J, Admissible D J → (∀ K, Admissible D K → cost J ≤ cost K) → J = H) :
    H = 0 := by
  let family := {K : Matrix (Index X I) (Index X I) ℂ // Admissible D K}
  let T : family → family := fun K => ⟨(2 : ℂ) • K.val, scale_admissible D K.property 2⟩
  have hf := SelectionSymmetry.unique_minimizer_fixed
    (fun K : family => cost K.val) T (fun K => hcost K.val K.property)
    (⟨H,h⟩ : family) (fun K => hmin K.val K.property)
    (fun K hk => Subtype.ext (huniq K.val K.property (fun J hJ => hk ⟨J,hJ⟩)))
  have he : (2 : ℂ) • H = H := congrArg Subtype.val hf
  ext i j
  have hij := congrArg (fun M : Matrix (Index X I) (Index X I) ℂ => M i j) he
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  change H i j = 0
  linear_combination hij

/-- Expected classical turns in the supplied opportunity counts. -/
def turnCost (N : BreakerRelation → ℕ) (p : BreakerRelation → ℝ) : ℝ :=
  ∑ k, RestPhaseBridge.classicalTurns (p k) (N k) (.inl ())

theorem turnCost_formula (N : BreakerRelation → ℕ) (p : BreakerRelation → ℝ) :
    turnCost N p = ∑ k, (N k : ℝ) * p k := by
  simp [turnCost, RestPhaseBridge.classical_turns, RestPhaseBridge.mean_event_cost]

def Feasible (p : BreakerRelation → ℝ) : Prop := ∀ k, 0 ≤ p k ∧ p k < 1/2

theorem feasible_zero : Feasible (fun _ => 0) := by intro k; norm_num

theorem turnCost_nonneg (N : BreakerRelation → ℕ) (p : BreakerRelation → ℝ)
    (hp : ∀ k, 0 ≤ p k) : 0 ≤ turnCost N p := by
  rw [turnCost_formula]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hp k)

/-- All minimum profiles for a supplied workload, including unpaid sectors. -/
theorem turnCost_zero_slots (N : BreakerRelation → ℕ) (p : BreakerRelation → ℝ)
    (hp : ∀ k, 0 ≤ p k) :
    turnCost N p = 0 ↔ ∀ k, N k = 0 ∨ p k = 0 := by
  rw [turnCost_formula]
  constructor
  · intro h k
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (Nat.cast_nonneg (N k)) (hp k))).mp h k (Finset.mem_univ k)
    simpa only [mul_eq_zero, Nat.cast_eq_zero] using he
  · intro h
    apply Finset.sum_eq_zero
    intro k _
    rcases h k with hk | hk <;> simp [hk]

theorem cheapest_profile (N : BreakerRelation → ℕ)
    (p : BreakerRelation → ℝ) (hp : Feasible p) :
    (∀ q, Feasible q → turnCost N p ≤ turnCost N q) ↔
      ∀ k, N k = 0 ∨ p k = 0 := by
  constructor
  · intro hm
    apply (turnCost_zero_slots N p (fun k => (hp k).1)).1
    exact le_antisymm
      (by simpa [turnCost_formula] using hm (fun _ => 0) feasible_zero)
      (turnCost_nonneg N p (fun k => (hp k).1))
  · intro hs q hq
    rw [(turnCost_zero_slots N p (fun k => (hp k).1)).2 hs]
    exact turnCost_nonneg N q (fun k => (hq k).1)

/-- A zero-workload coordinate is ignored by this account, not by physical law. -/
theorem unpriced_slot (N : BreakerRelation → ℕ) (p : BreakerRelation → ℝ)
    (k : BreakerRelation) (hk : N k = 0) (q : ℝ) :
    turnCost N (Function.update p k q) = turnCost N p := by
  rw [turnCost_formula, turnCost_formula]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = k
  · subst j
    simp [hk]
  · simp [Function.update_of_ne hj]

theorem turnCost_zero_iff (N : BreakerRelation → ℕ) (hN : ∀ k, 0 < N k)
    (p : BreakerRelation → ℝ) (hp : ∀ k, 0 ≤ p k) :
    turnCost N p = 0 ↔ p = 0 := by
  rw [turnCost_formula]
  constructor
  · intro h
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (Nat.cast_nonneg (N k)) (hp k))).mp h
    funext k
    have hn : (0 : ℝ) < N k := by exact_mod_cast hN k
    exact (mul_eq_zero.mp (he k (Finset.mem_univ k))).resolve_left hn.ne'
  · rintro rfl
    simp

theorem cheapest_iff_zero (N : BreakerRelation → ℕ) (hN : ∀ k, 0 < N k)
    (p : BreakerRelation → ℝ) (hp : Feasible p) :
    (∀ q, Feasible q → turnCost N p ≤ turnCost N q) ↔ p = 0 := by
  constructor
  · intro hm
    have hz : turnCost N p = 0 := le_antisymm
      (by simpa [turnCost_formula] using hm (fun _ => 0) feasible_zero)
      (turnCost_nonneg N p (fun k => (hp k).1))
    exact (turnCost_zero_iff N hN p (fun k => (hp k).1)).1 hz
  · rintro rfl q hq
    simpa [turnCost_formula] using turnCost_nonneg N q (fun k => (hq k).1)

/-- Economy applied to the existing supplied classical opportunity account. -/
theorem most_persistent_iff_zero (N : BreakerRelation → ℕ) (hN : ∀ k, 0 < N k)
    (p : BreakerRelation → ℝ) (hp : Feasible p) (beta : ℝ) (hbeta : 0 < beta) :
    (∀ q, Feasible q → Real.exp (-beta * turnCost N q) ≤
      Real.exp (-beta * turnCost N p)) ↔ p = 0 := by
  have he := PersistenceSelection.within_family_iff_cheapest beta hbeta
    (turnCost N) {q | Feasible q} 0 p
  simp only [Set.mem_ofPred_eq, zero_add] at he
  constructor
  · intro h
    exact (cheapest_iff_zero N hN p hp).1 (he.mp ⟨hp,h⟩).2
  · intro h
    exact (he.mpr ⟨hp,(cheapest_iff_zero N hN p hp).2 h⟩).2

theorem unique_classical_minimum (N : BreakerRelation → ℕ) (hN : ∀ k, 0 < N k) :
    ∃! p : BreakerRelation → ℝ,
      Feasible p ∧ ∀ q, Feasible q → turnCost N p ≤ turnCost N q := by
  refine ⟨0, ⟨feasible_zero, (cheapest_iff_zero N hN 0 feasible_zero).2 rfl⟩, ?_⟩
  intro p hp
  exact (cheapest_iff_zero N hN p hp.1).1 hp.2

theorem turnCost_half (N : BreakerRelation → ℕ) (p : BreakerRelation → ℝ) :
    turnCost N (fun k => p k / 2) = turnCost N p / 2 := by
  simp only [turnCost_formula]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem positive_no_minimum (N : BreakerRelation → ℕ) (hN : ∀ k, 0 < N k)
    (p : BreakerRelation → ℝ) (hp : ∀ k, 0 < p k ∧ p k < 1/2) :
    ∃ q : BreakerRelation → ℝ, (∀ k, 0 < q k ∧ q k < 1/2) ∧
      turnCost N q < turnCost N p := by
  refine ⟨fun k => p k / 2, fun k => ⟨by linarith [(hp k).1], by linarith [(hp k).1, (hp k).2]⟩, ?_⟩
  have hn : p ≠ 0 := by intro h; have he := hp BreakerRelation.clock; simp [h] at he
  have hpos : 0 < turnCost N p := lt_of_le_of_ne
    (turnCost_nonneg N p (fun k => (hp k).1.le))
    (Ne.symm (fun h => hn ((turnCost_zero_iff N hN p (fun k => (hp k).1.le)).1 h)))
  rw [turnCost_half]
  linarith

theorem zero_profile_angles : ∀ k : BreakerRelation,
    RestPhaseBridge.centeredRate ((0 : BreakerRelation → ℝ) k) = 0 := by
  intro k
  simp [RestPhaseBridge.centered_rate_formula]

end PMAction.GeneratorSelection
