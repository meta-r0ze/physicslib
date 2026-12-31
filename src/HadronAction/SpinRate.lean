import HadronAction.NucleonGross
import HadronAction.PairExchange
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The spin exchange of a nucleon is a rate, and no visit

The three quarks of a nucleon have `9/2` lines of spin exchange. Which operation of the nucleon is it?

**1. It is none of the visits that hold the nucleon.**
* `restores_nothing`: an exchange of any strength keeps the size of the part with spin `3/2` and the size of the rest. **So it repairs nothing. Take it away, and no part of the
  nucleon is missing.** `only_phase`: a nucleon gets one phase, the same for each of its entries.
* `no_whole_visits`: no set of whole visits of the interface costs `9/2 π` in a tick. Four cost `4π` or less, and five or more cost `43 − 9π` or more.
* `no_read`: the visits of the interface commute (`commute`), and the exchanges of the pairs 12 and 23 do not (`order`). So no reading of two such visits makes the two exchanges.

**2. It is a term of the total** (`rate_adds`). The step of a tick is the pulse of one total. The rate of a record is then its value of the total. **This is the sum of the means of the terms, for terms that
commute and for terms that do not.** So overlapping pairs add up, and no order of the pairs is asked for. The three quarks of a nucleon share their pairs, and so do the six of two nucleons at one place. There each of the sums over the 15 pairs has the state of the six for an own state
(`tools/six_quarks.py`), so the sum of the means is the rate itself.

**What follows for the row.** The total has no zero of its own (`HadronAction.CommonRate`), so it does not say if the row of the nucleon has the `9/2` lines in it. It says what the Δ costs more, and what six quarks at one place cost more than two times three.

**Premises.** The step is the pulse of one total. The exchange of a pair is a term of it, with the price of a flip (SCOPE, "Pair flip pricing").
-/

noncomputable section
namespace HadronAction.SpinRate
open HadronSubstrate NucleonInterface NucleonInventory BaryonTick PairExchange
open Finset

/-! ## No visit -/

section visits
variable {n : Nucleon} (g : Gross n)

private theorem parts :
    (∑ i, (slotParts n g.q (1/43) (by norm_num) i).model.demand) ≤ 3 * Real.pi := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => g.partBound i)

/-- Any set of intact interface visits at a tick either costs at
most four lines or leaves at most nine lines for everything else. -/
theorem gap (s : Finset (Fin 11)) :
    (∑ j ∈ s, g.f j) ≤ 4 * Real.pi ∨ 43 - 9 * Real.pi ≤ ∑ j ∈ s, g.f j := by
  have bound (u : Finset (Fin 11)) : ∑ j ∈ u, g.f j ≤ (u.card : ℝ) * Real.pi := by
    simpa using Finset.sum_le_sum (s := u) (fun j _ => (g.fit j).2)
  by_cases h : s.card ≤ 4
  · left
    exact (bound s).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) Real.pi_pos.le)
  right
  have k : sᶜ.card ≤ 6 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have b : ∑ j ∈ sᶜ, g.f j ≤ 6 * Real.pi :=
    (bound _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k) Real.pi_pos.le)
  linarith [g.partition, parts g, Finset.sum_add_sum_compl s g.f]

theorem no_whole_visits (s : Finset (Fin 11)) :
    ∑ j ∈ s, g.f j ≠ 9/2 * Real.pi := by
  rcases gap g s with h | h <;> linarith [Real.pi_pos, Real.pi_lt_d2]

/-- The eleven actual scalar updates commute on every interface payload. -/
theorem commute (t : Fin 43) (i j : Fin 11) (z : Fin 11 → Fin 1 → ℂ) :
    g.update (.inr (t,i)) (g.update (.inr (t,j)) z) =
    g.update (.inr (t,j)) (g.update (.inr (t,i)) z) := by
  by_cases e : i = j
  · subst i; rfl
  funext k
  simp only [Gross.update, Function.update_apply]
  split_ifs <;> first | rfl | grind

end visits

/-- The two signed exchanges disagree in order on the same spin input. -/
theorem order :
    let a := pulse (-1) (fun f x y z => f y x z)
    let b := pulse (-1) (fun f x y z => f x z y)
    a (b probe) true false false = 1 ∧ b (a probe) true false false = 0 := by
  norm_num [pulse,probe]

/-- No readout of two commuting visits implements both exchange
instructions on a domain containing the up-up-down input. -/
theorem no_read {X : Type} (u v : X → X) (r : X → Fibre)
    (comm : ∀ x, u (v x) = v (u x)) (start : X) (input : r start = probe)
    (a : ∀ x, r (u x) = pulse (-1) (fun f i j k => f j i k) (r x))
    (b : ∀ x, r (v x) = pulse (-1) (fun f i j k => f i k j) (r x)) : False := by
  have t := congrArg r (comm start)
  rw [a, b, b, a, input] at t
  have e := congrArg (fun f : Fibre => f true false false) t
  exact one_ne_zero (order.1.symm.trans (e.trans order.2))

/-- **An exchange repairs nothing.** `z` is its phase. The part with all spins alike and the rest keep their sizes, entry by entry. -/
theorem restores_nothing (z : ℂ) (hz : ‖z‖ = 1) (v : Fibre) (a b c : Bool) :
    ‖sym (step z v) a b c‖ = ‖sym v a b c‖ ∧ ‖(step z v - sym (step z v)) a b c‖ = ‖(v - sym v) a b c‖ := by
  have h : sym (step z v) = z ^ 2 • sym v := by
    have p := project v
    funext a b c
    have q := congrFun (congrFun (congrFun p a) b) c
    simp only [step, sym, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at q ⊢
    ring
  have k : step z v - sym (step z v) = z • (v - sym v) := by
    rw [h]
    funext a b c
    simp only [step, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [k, h]
  simp [hz]

/-- A nucleon gets one phase, at each strength of the exchange. -/
theorem only_phase (z : ℂ) (v : HadronSubstrate.AxialCount.Vec)
    (hv : v = HadronSubstrate.AxialCount.proton ∨ v = HadronSubstrate.AxialCount.neutron) (i j k : Bool) :
    let f : Fibre := fun a b c => component v i j k a b c
    step z f = z • f :=
  nucleon z v hv i j k

/-! ## A term of the total -/

/-- **The rate of a record is the sum of the means of the terms.** Nothing is asked of the order of the terms. -/
theorem rate_adds {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (s : Finset ι) (term : ι → V →ₗ[ℂ] V)
    (v : V) (unit : ‖v‖ = 1) (rate : ℂ) (held : (∑ i ∈ s, term i) v = rate • v) :
    rate = ∑ i ∈ s, inner ℂ v (term i v) := by
  have h := congrArg (inner ℂ v) held
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, unit, LinearMap.sum_apply, inner_sum] at h
  simpa using h.symm

end HadronAction.SpinRate
