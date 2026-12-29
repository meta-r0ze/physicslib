import E8Transitions.LoadedHop
import E8Transitions.Horizon
import E8Action.LinearGravity
import PersistenceMechanics.HazardForm

/-!
# The field law at a site, from its capacity

`LoadedHop` says what a free share does. This module asks how the shares of many loads go together, and which rule a site can have for them.

**Shares multiply, on a premise.** Let loads at far places not depend on each other at a site. Then it is free if it is free of each of them (`free_of_all`). That such loads have no common order does **not** give this: two loads that take from one capacity have no order that matters, and their shares do not multiply (`ClockAndLength.order_free`, `shared_defect`, Codex). What adds up is the **depth** `φ = −log f` (`depth_adds`). `only_power`: if the share falls with the load and the shares of two loads multiply, it is `e^{−β K}` (`PersistenceMechanics.HazardForm.continuous_form`, the same law as for survival).
* `ledger_overflows`: the simple ledger `ν − K` can not hold for loads that do not know of each other. Two loads of `2/3` would leave less than nothing. `never_full`: a product never does.

**The rule at a site.** The depths of two loads add up, so the rule is linear in the depth. All twelve silent hops are alike, and an even depth is no difference (`PersistenceMechanics`: only differences are states).
* `rule_forced`: **then one rule is left, up to its size: the sum of the differences to the neighbours.** This is the lattice Laplacian, of `φ` and not of `K`.

**It is the law of small ripples.** `ripple_iff`: slow the clocks by `a φ` and stretch space by `c φ`. Without a load there the law of `E8Action.LinearGravity` holds exactly if `a = c`. One end and two ends give just that. So two roads that do not use each other meet: costs that see no names, and sites that have to be free.

**A load at rest gives no push.** `depth_top`: a site with one service left has the depth `log 688` at most. `no_push`: so an even push of the depth is zero, as for `K` (`Horizon.no_even_push`). `still_pulls`: a thing that falls is pulled in at each depth, and by no more than the inverse square. This is for loads at rest. An even sky of loads that move is `EvenDepth`, and there the growth can speed up for a time.

**Where the two roads part.** `parts_at_second`: for the exact round solution of General Relativity, with space stretched alike in all directions, clock times length is `1 − φ²/4`, and two ends give `1`. So in a strong field the count of `E8Action.CountedEvents` and this rule are two laws. The bill of clock and length, each free, gives the first one (`ClockAndLength.product`, `round`). This rule is that bill with `N b = 1` put in by hand (`tied`). At the sun `φ²/4` is `10⁻¹²`. This law has no place where light stops.

**Premises.** Loads at far places do not depend on each other. Nothing in the machine gives this yet. The depth is passed on by the silent hops, with none lost. The load is at rest.
-/

noncomputable section
namespace E8Transitions.ShareLaw
open Finset Filter Topology

/-! ## Shares multiply -/

/-- **Free of all loads.** The index is the load, and `f i` is the share that load `i` leaves. -/
theorem free_of_all {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ) : ∑ s : I → Bool, LoadedHop.chance f s * (if ∀ i ∈ univ, s i then 1 else 0) = ∏ i, f i := LoadedHop.all_free f univ

/-- The depth of a share. -/
def depth (f : ℝ) : ℝ := -Real.log f

theorem depth_adds {I : Type*} (S : Finset I) {f : I → ℝ} (hf : ∀ i ∈ S, 0 < f i) : depth (∏ i ∈ S, f i) = ∑ i ∈ S, depth (f i) := by
  unfold depth; rw [Real.log_prod (fun i hi => (hf i hi).ne'), sum_neg_distrib]

theorem share_of (φ : ℝ) : depth (Real.exp (-φ)) = φ := by simp [depth]

/-- **The share as a function of the load**, for loads that do not depend on each other. -/
theorem only_power {F : ℝ → ℝ} (pos : ∀ K, 0 ≤ K → 0 < F K) (free : ∀ K K', 0 ≤ K → 0 ≤ K' → F (K + K') = F K * F K') (falls : ∀ K K', 0 ≤ K → K ≤ K' → F K' ≤ F K) :
    ∃ β, 0 ≤ β ∧ ∀ K, 0 ≤ K → F K = Real.exp (-β * K) := PersistenceMechanics.HazardForm.continuous_form F pos free falls

/-- **The ledger overflows**: two loads that each fit leave less than nothing. -/
theorem ledger_overflows {ν : ℝ} (hν : 0 < ν) : ∃ K, 0 < K ∧ K < ν ∧ ν - (K + K) < 0 := ⟨2 / 3 * ν, by positivity, by linarith, by linarith⟩

theorem never_full {I : Type*} (S : Finset I) {f : I → ℝ} (hf : ∀ i ∈ S, 0 < f i) : 0 < ∏ i ∈ S, f i := prod_pos hf

/-! ## The rule at a site -/

/-- **One rule is left.** `A` reads the site and `B r` the neighbour `r`. The neighbours are alike, and an even depth gives nothing. -/
theorem rule_forced {R : Type*} [Fintype R] [Nonempty R] (A : ℝ) (B : R → ℝ) (alike : ∀ r r', B r = B r') (even : A * 1 + ∑ r, B r * 1 = 0) : ∃ b, ∀ (here : ℝ) (there : R → ℝ), A * here + ∑ r, B r * there r = b * ∑ r, (there r - here) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  refine ⟨B r₀, fun here there => ?_⟩
  simp only [mul_one] at even
  have a : A = -∑ r, B r := by linarith
  rw [a, mul_sum, neg_mul, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by rw [alike r r₀]; ring

/-! ## The law of small ripples -/

open E8Action.LinearGravity in
/-- Clocks slowed by `a φ`, lengths stretched by `c φ`, for a depth with the second differences `D`. -/
def still (a c : ℝ) (D : Axis → Axis → ℝ) : Axis → Axis → Ripple := fun μ ν i j => if i = j then (if i = 0 then 2 * a else 2 * c) * D μ ν else 0

open E8Action.LinearGravity in
/-- **Without a load there, clocks and lengths change alike.** The depth does not change with time, its Laplacian is zero, and it is not flat. -/
theorem ripple_iff {a c : ℝ} {D : Axis → Axis → ℝ} (sym : ∀ i j, D i j = D j i) (rest : ∀ i, D 0 i = 0) (free : D 1 1 + D 2 2 + D 3 3 = 0) (bent : ∃ i j, D i j ≠ 0) :
    (∀ i j, ricci (signs (-1)) (still a c D) i j = 0) ↔ a = c := by
  have r (i : Axis) : D i 0 = 0 := by rw [sym, rest]
  have f3 : D 3 3 = -(D 1 1) - D 2 2 := by linarith
  have key : ∀ i j, ricci (signs (-1)) (still a c D) i j = (a - c) * D i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp (decide := true) [ricci, still, signs, Fin.sum_univ_four, r, rest, f3, sym 2 1, sym 3 1, sym 3 2] <;> ring
  simp_rw [key]
  constructor
  · intro h
    obtain ⟨i, j, hd⟩ := bent
    exact sub_eq_zero.1 ((mul_eq_zero.1 (h i j)).resolve_right hd)
  · rintro rfl i j; ring

/-! ## No push -/

/-- **The depth has a top**, if one service of a refresh is left. -/
theorem depth_top {f : ℝ} (one : 1 / 688 ≤ f) : depth f ≤ Real.log 688 := by
  have := Real.log_le_log (by norm_num) one
  rw [one_div, Real.log_inv] at this
  unfold depth; linarith

/-- **No even push of the depth.** -/
theorem no_push {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (e : Fin 3 → Equiv.Perm X) {f : X → ℝ} {c : ℝ} (pos : ∀ x, 0 < f x) (one : ∀ x, 1 / 688 ≤ f x) (full : ∀ x, f x ≤ 1)
    (h : ∀ x, Horizon.mean e (fun x => depth (f x)) x = depth (f x) + c) : c = 0 :=
  Horizon.no_even_push e (fun x => by have := Real.log_nonpos (pos x).le (full x); unfold depth; linarith) (fun x => depth_top (one x)) h

/-- **A load at rest pulls at each depth.** A thing that falls in the depth `μ/r` has `r'² + e^{−2μ/r}` kept, since clock times length is one. So `r''` is half the slope of `−e^{−2μ/r}`. -/
theorem still_pulls {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) : ∃ g, HasDerivAt (fun r => -Real.exp (-2 * μ / r) / 2) g r ∧ -(μ / r ^ 2) ≤ g ∧ g < 0 := by
  have d : HasDerivAt (fun r : ℝ => -2 * μ / r) (2 * μ / r ^ 2) r := by
    have := (hasDerivAt_inv hr.ne').const_mul (-2 * μ)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => by simp [div_eq_mul_inv])
    field_simp
  refine ⟨_, (d.exp.neg.div_const 2), ?_, ?_⟩
  · have a : Real.exp (-2 * μ / r) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
    have b : 0 < μ / r ^ 2 := by positivity
    have e : -(Real.exp (-2 * μ / r) * (2 * μ / r ^ 2)) / 2 = -(Real.exp (-2 * μ / r) * (μ / r ^ 2)) := by ring
    rw [e]; nlinarith
  · have : 0 < Real.exp (-2 * μ / r) * (2 * μ / r ^ 2) := by positivity
    linarith

/-! ## A strong field -/

/-- The round solution of General Relativity, stretched alike in all directions: clock and length at the depth `φ = μ/r`. -/
def clockGR (φ : ℝ) : ℝ := (1 - φ / 2) / (1 + φ / 2)
def lengthGR (φ : ℝ) : ℝ := (1 + φ / 2) ^ 2

/-- **The two laws part at the second order**, and not before. -/
theorem parts_at_second {φ : ℝ} (h : 0 ≤ φ) : clockGR φ * lengthGR φ = 1 - φ ^ 2 / 4 ∧ Real.exp (-φ) * Real.exp φ = 1 := by
  constructor
  · unfold clockGR lengthGR
    have : 1 + φ / 2 ≠ 0 := by positivity
    field_simp; ring
  · rw [← Real.exp_add]; simp

end E8Transitions.ShareLaw
