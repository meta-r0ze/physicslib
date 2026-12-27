import E8Transitions.PortWorld
import E8Transitions.MovingPull
import E8Transitions.Horizon
import E8Action.FluxParts
import PersistenceMechanics.PillarNecessity

/-!
# What the numbers on the links cost, and who pays

`PortWorld`: a charge that goes round a closed world makes the numbers on its links grow. Is this allowed, does the price stop it, and what of the growth of the whole is touched?

**1. One hop.** `hop_bill`: the price number (the sum of the squares) changes by one, less twice the number that points the way of the hop. `ahead_sum`: the six numbers around a place add up to its charge. So `equal_shares`: with equal shares a hop of a lone charge costs `2/3` in the mean, whatever the links hold. `coin_bill`: the mean for each coin. `root_grows`: the root of the price number grows by one in a hop at most.

**2. The straight coin.** `straight_price`: with the price of the numbers **and** of the squares, in each closed world, **each** history has a price number of at least `n²` over the number of places after `n` ticks. So its mean and each higher moment go past each bound, and no interference can stop it. `neutral_grows`: also for a charge with its opposite at rest and empty links. `pair_total`: if the opposite goes the same way, the totals stay.

**3. Each other coin** (`PortCoin.coin`).

| Coin | A finite set of states | The mean of the price |
| --- | --- | --- |
| Bounce, `u = e = o` | Yes, two states (`bounce_range`) | Bounded |
| Straight | No | Past each bound, proved |
| `grover` | No | By number: grows in proportion to time |
| `onward · grover` | No | By number: grows in proportion to time, faster |
| `grover` with the mass angle `μ` | No | By number: slower for larger `μ`. At `μ = 0.5` it still rises slowly after `6000` ticks. At `0.8` and `1.2` it stays near `6` and `4` for `20000` ticks |
| No mixing of the axes, and not straight | No | By number: comes to a level and stays there for `60000` ticks. The level is high near the straight coin |

* `no_finite_range`: **no finite set of states is closed**, for each coin but the bounce **that is the same whatever the links hold**. `far_history`: at each time there is a history that went straight on all the time. Its share is `|t|²ⁿ`, with `t` the entry for going on, and nothing cancels it. So the numbers have no top, and a mean can still have one, since the far shares fall faster than the price grows.
* **The price acts by interference** (`tools/flux_walk.py`). Without it `grover` grows as the square of the time. With it the growth is only in proportion to time, and with one axis it stops. The first difference is in the mean of tick four.
* `silent_price`: at the unit `q = 4π` the price is `1` for each number, and by number the growth is then again as the square of the time. So a bound needs the size of the unit and not only the form of the price.
* The numerical part is for one place, where there are no squares, and for a ring with one axis. It is no proof. A world with squares and a coin that mixes was not looked at.

**4. Who pays?** `nothing_pays`: for each coin but the bounce **no number that is read from the state and that holds finitely many states below each budget is kept.** So no budget that is read from the state is used up when the links fill. **This says nothing against a store of another kind:** `PersistenceMechanics.RecordBounds.mirror` is a rule with this lack in which each state comes back. What pays, if something does, is a finite room of amplitudes that the tick keeps (`CoherentRecord.held_iff_rooms`). The price is a phase in each tick, and a phase is counted only up to whole turns. For the straight coin the mean of the price has no top at all, so nothing kept could bound it, of any kind.
* The coin does not read the links. Its phases do act back on the charge: they turn its wave. The straight coin has no use for that, since each way goes on by itself.
* **Does PM force a coin that reads the links?** If each history has to stay in a finite range, yes: a coin of this family that keeps one does not move a charge at all (`no_finite_range`, `bounce_range`). If only a mean has to stay bounded, this is open. No such coin is put in here. `FiniteWorld` has them: a charge moves, hops in each tick, and stays in a finite range.

**5. What does PM ask?**
* The three requirements (`Requirements.PMRequirements`) ask that a budget holds finitely many states and that nothing merges. The straight coin obeys them (`PortWorld.straightWorld`), and PM then says that the cost grows (`Growth.repeat_or_grow`). **So this growth is allowed.**
* The six pillars (`PillarNecessity.Persists`) ask that a record stays within a bound. `record_fails`: with the price number as the record the straight coin fails for each bound. **So a world that has to persist as a record does not use it.**
* Which of a mean, a moment or each history is the record is not said in PM. `PersistenceMechanics.RecordBounds` has the list and how the entries hang together, and `PortRecord` applies it.

**6. Is it covered by what was proved on growth?** No, and it is no push either.
* `Horizon.no_even_push` and `MovingPull.load_now` are about a number at each place, the used capacity. An even flux is no slope of such a number (`E8Action.FluxParts.not_a_slope`), and its price is in no law of the pull in the repo.
* `even_wave_free`, `even_load_free`: at zero momentum these laws say nothing: an even size of the ripple or of the used capacity passes them. They forbid a push, which is a second difference, and a pattern.
* **It changes no free light, no address and no record without charge.** What a clock or a ruler made of charges does is open: a charge sees the flux (`PortRecord.charged_clock`). Light sees no even angle (`E8Action.FluxParts.light_blind`). The price is a phase that all states with the same totals share (`price_shift`). Addresses stay. What it does change is the motion of charges, along the flux.
* If its price were a part of the used capacity of a site, the capacity would bound it. Then the straight coin comes to a state where its rule fails. That a site pays for its links in this way is a premise of nobody yet.

**7. The list of the ways to grow, corrected.** `three_forms`: a history comes back, or it spreads past each bound for good, **or the cost at some address passes each bound.** `with_top`: with a top on the cost at each address the third form is out, and `WaysToGrow.back_or_spread` and all that follows holds as before.

**Premises.** Those of `E8Action.PortRegister` and `E8Action.WholeRate`. One charge moves.
-/

noncomputable section
open Finset Filter Topology Matrix
namespace E8Transitions.PortPrice
open E8Action E8Action.JointStep E8Action.PortCoin E8Action.PortRegister PortWorld PersistenceMechanics

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X)

/-! ## One hop -/

/-- The square of all numbers, as a whole number. -/
def bill (m : Fin 3 → X → ℤ) : ℤ := ∑ j, ∑ x, m j x ^ 2

omit [AddCommGroup X] [DecidableEq X] in
theorem load_bill (s : Charge X) : load s = bill s.1.2 := by simp [load, bill]

/-- The number on the link of a way, counted from the place outward. -/
def ahead (a : Way) (s : X × (Fin 3 → X → ℤ)) : ℤ := if a.2 then s.2 a.1 s.1 else -s.2 a.1 (s.1 - d a.1)

/-- **What a hop costs**: one, less twice the number that points the way of the hop. -/
theorem hop_bill (a : Way) (s : X × (Fin 3 → X → ℤ)) : bill (go d a s).2 = bill s.2 + 1 - 2 * ahead d a s := by
  obtain ⟨x, m⟩ := s
  obtain ⟨i, b⟩ := a
  have key (y : X) (e : ℤ) : ∑ j, ∑ z, (m j z + if j = i ∧ z = y then e else 0) ^ 2 = bill m + 2 * e * m i y + e ^ 2 := by
    have : ∀ j z, (m j z + if j = i ∧ z = y then e else 0) ^ 2 = m j z ^ 2 + if j = i ∧ z = y then 2 * e * m i y + e ^ 2 else 0 := fun j z => by
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; ring
      · ring
    have o : ∑ j, ∑ z, (if j = i ∧ z = y then 2 * e * m i y + e ^ 2 else 0) = 2 * e * m i y + e ^ 2 := by
      rw [sum_eq_single i (fun j _ h => sum_eq_zero fun z _ => by simp [h]) (by simp), sum_eq_single y (fun z _ h => by simp [h]) (by simp)]; simp
    simp only [this, sum_add_distrib, bill, o]
    ring
  cases b
  · change ∑ j, ∑ z, (m j z + if j = i ∧ z = x - d i then 1 else 0) ^ 2 = _
    rw [key]; simp [ahead]; ring
  · have e : ∀ j z, WholeRate.carry i x m j z = m j z + if j = i ∧ z = x then -1 else 0 := fun j z => by unfold WholeRate.carry; split_ifs <;> ring
    change ∑ j, ∑ z, WholeRate.carry i x m j z ^ 2 = _
    simp only [e]
    rw [key]; simp [ahead]; ring

/-- **The six numbers around a place add up to its charge.** -/
theorem ahead_sum (s : X × (Fin 3 → X → ℤ)) : ∑ a, ahead d a s = WholeRate.out d s.2 s.1 := by
  rw [Fintype.sum_prod_type, WholeRate.out]
  exact sum_congr rfl fun j _ => by simp [ahead]; ring

/-- **With equal shares a hop always costs.** For a charge alone at its place the mean is `2/3`, for each state of the links. -/
theorem equal_shares (s : X × (Fin 3 → X → ℤ)) : (∑ a, ((bill (go d a s).2 - bill s.2 : ℤ) : ℝ)) / 6 = 1 - (WholeRate.out d s.2 s.1 : ℝ) / 3 := by
  have : ∑ a, (bill (go d a s).2 - bill s.2) = 6 - 2 * WholeRate.out d s.2 s.1 := by
    simp only [hop_bill, ← ahead_sum]
    rw [sum_congr rfl fun a _ => show bill s.2 + 1 - 2 * ahead d a s - bill s.2 = 1 - 2 * ahead d a s by ring, sum_sub_distrib, ← mul_sum]
    simp
  rw [← Int.cast_sum, this]; push_cast; ring

/-- **The mean cost of one tick for a coin**, from one state: what is held is `c`, and the share of the way `a` is `‖G a c‖²`. -/
theorem coin_bill {G : Matrix Way Way ℂ} (hG : Gᴴ * G = 1) (s : Charge X) : ∑ a, ‖G a s.2‖ ^ 2 * (bill (go d a s.1).2 : ℝ) = bill s.1.2 + 1 - 2 * ∑ a, ‖G a s.2‖ ^ 2 * (ahead d a s.1 : ℝ) := by
  have one : ∑ a, ‖G a s.2‖ ^ 2 = 1 := by
    have := congrFun (congrFun hG s.2) s.2
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at this
    exact_mod_cast this
  simp only [hop_bill]; push_cast
  rw [sum_congr rfl fun a _ => show ‖G a s.2‖ ^ 2 * ((bill s.1.2 : ℝ) + 1 - 2 * (ahead d a s.1 : ℝ)) = ‖G a s.2‖ ^ 2 * (bill s.1.2 + 1) - 2 * (‖G a s.2‖ ^ 2 * ahead d a s.1) by ring, sum_sub_distrib, ← sum_mul, one, ← mul_sum]
  ring

/-- **No history is faster than this.** The root of the bill grows by one in a hop at most. -/
theorem root_grows (a : Way) (s : X × (Fin 3 → X → ℤ)) : √(bill (go d a s).2) ≤ √(bill s.2) + 1 := by
  have n0 : (0 : ℝ) ≤ bill s.2 := by exact_mod_cast sum_nonneg fun j _ => sum_nonneg fun x _ => sq_nonneg (s.2 j x)
  have b : (ahead d a s : ℝ) ^ 2 ≤ bill s.2 := by
    have (j : Fin 3) (x : X) : s.2 j x ^ 2 ≤ bill s.2 := (single_le_sum (f := fun x => s.2 j x ^ 2) (fun x _ => sq_nonneg _) (mem_univ x)).trans (single_le_sum (f := fun j => ∑ x, s.2 j x ^ 2) (fun j _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ j))
    unfold ahead; split_ifs
    · exact_mod_cast this _ _
    · push_cast; rw [neg_sq]; exact_mod_cast this _ _
  have c := Real.abs_le_sqrt b
  rw [Real.sqrt_le_left (by positivity), hop_bill]
  push_cast
  nlinarith [Real.sq_sqrt n0, neg_le_of_abs_le c]

/-! ## The total rules the bill -/

omit [AddCommGroup X] [DecidableEq X] in
theorem net_bill (s : Charge X) (j : Fin 3) : (net s j : ℝ) ^ 2 ≤ Fintype.card X * load s := by
  have := FluxParts.least_price fun x => (s.1.2 j x : ℝ)
  unfold net; push_cast
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact single_le_sum (f := fun j => ∑ x, (s.1.2 j x : ℝ) ^ 2) (fun j _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ j)

omit [AddCommGroup X] [DecidableEq X] in
theorem sum_bill (s : Charge X) : |((∑ j, net s j : ℤ) : ℝ)| ≤ load s := by
  rw [load_bill]
  have := FluxParts.whole_price fun p : Fin 3 × X => s.1.2 p.1 p.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  exact_mod_cast this

/-! ## The straight coin, with each price -/

/-- What a price does: it changes no place, no way and no total. -/
def Quiet (K : (Charge X → ℂ) → Charge X → ℂ) : Prop := ∀ ψ s, K ψ s ≠ 0 → ∃ t, ψ t ≠ 0 ∧ t.1.1 = s.1.1 ∧ t.2 = s.2 ∧ ∀ j, net t j = net s j

omit [AddCommGroup X] [DecidableEq X] in
/-- The price of the numbers is such a rule, and so is each phase of the state. -/
theorem price_quiet (θ : Charge X → ℂ) : Quiet fun ψ s => θ s * ψ s := fun _ s h => ⟨s, right_ne_zero_of_mul h, rfl, rfl, fun _ => rfl⟩

/-- The price of a square is such a rule: a sum of turns round it, with any weights. -/
theorem square_quiet (i j : Fin 3) (x : X) (S : Finset ℤ) (c : ℤ → ℂ) : Quiet fun ψ (s : Charge X) => ∑ m ∈ S, c m * ψ ((s.1.1, WholeRate.loop d i j x m s.1.2), s.2) := by
  intro ψ s h
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨_, right_ne_zero_of_mul hm, rfl, rfl, fun l => net_loop d i j l x m s.1.2⟩

omit [AddCommGroup X] [DecidableEq X] in
theorem Quiet.then {K L : (Charge X → ℂ) → Charge X → ℂ} (hK : Quiet K) (hL : Quiet L) : Quiet fun ψ => L (K ψ) := by
  intro ψ s h
  obtain ⟨t, ht, a, b, c⟩ := hL _ _ h
  obtain ⟨u, hu, a', b', c'⟩ := hK _ _ ht
  exact ⟨u, hu, a'.trans a, b'.trans b, fun j => (c' j).trans (c j)⟩

/-- `n` ticks: the hop with the straight coin, then the prices. -/
def ticks (K : ℕ → (Charge X → ℂ) → Charge X → ℂ) (ψ : Charge X → ℂ) : ℕ → Charge X → ℂ
  | 0 => ψ
  | n + 1 => K n fun s => ticks K ψ n (straight d s)

/-- **Each history of the straight coin gets one more unit in each tick**, with the price of the numbers and of the squares. -/
theorem straight_total (K : ℕ → (Charge X → ℂ) → Charge X → ℂ) (quiet : ∀ n, Quiet (K n)) (ψ : Charge X → ℂ) (a : Way) (N : ℤ) (start : ∀ s, ψ s ≠ 0 → s.2 = a ∧ net s a.1 = N) (n : ℕ) :
    ∀ s, ticks d K ψ n s ≠ 0 → s.2 = a ∧ net s a.1 = N + n * if a.2 then 1 else -1 := by
  induction n with
  | zero => intro s h; simpa using start s h
  | succ n ih =>
    intro s h
    obtain ⟨t, ht, -, w, tot⟩ := quiet n _ s h
    obtain ⟨u, v⟩ := ih _ ht
    have ta : t.2 = a := u
    refine ⟨w.symm.trans ta, ?_⟩
    rw [← tot]
    have g : net (straight d t) a.1 = net t a.1 - if a.2 then 1 else -1 := by
      change ∑ x, (go d t.2 t.1).2 a.1 x = _
      rw [net_go, ta, ite_eq_left rfl]; rfl
    rw [g] at v
    push_cast; linarith

/-- **So all of its price grows as the square of the time**, in each closed world. No interference can stop it: it holds in each history. -/
theorem straight_price (K : ℕ → (Charge X → ℂ) → Charge X → ℂ) (quiet : ∀ n, Quiet (K n)) (ψ : Charge X → ℂ) (a : Way) (start : ∀ s, ψ s ≠ 0 → s.2 = a ∧ net s a.1 = 0) (n : ℕ) (s : Charge X) (h : ticks d K ψ n s ≠ 0) :
    (n : ℝ) ^ 2 ≤ Fintype.card X * load s := by
  have k := (straight_total d K quiet ψ a 0 start n s h).2
  have b := net_bill s a.1
  rw [k] at b
  refine le_trans (le_of_eq ?_) b
  split_ifs <;> push_cast <;> ring

/-- **A charge and its opposite at rest, with empty links, does it too.** The world has no charge in all and obeys Gauss. -/
theorem neutral_grows (a : Way) : (∀ y, WholeRate.out d (0 : Fin 3 → X → ℤ) y = (if y = 0 then 1 else 0) - if y = (0 : X) then 1 else 0) ∧ Tendsto (fun n => load ((straight d)^[n] ((0, 0), a))) atTop atTop :=
  ⟨fun y => by simp [WholeRate.out], straight_grows d _⟩

/-- Two charges of opposite sign that go the same way. -/
def pairGo (a : Way) (s : (X × X) × (Fin 3 → X → ℤ)) : (X × X) × (Fin 3 → X → ℤ) := ((s.1.1 + hop d a, s.1.2 + hop d a), writes d (JointStep.flip a) (s.1.2 + hop d a) (writes d a s.1.1 s.2))

/-- **If the opposite charge goes the same way, no total changes.** -/
theorem pair_total (a : Way) (s : (X × X) × (Fin 3 → X → ℤ)) (j : Fin 3) : ∑ x, (pairGo d a s).2 j x = ∑ x, s.2 j x := by
  have h1 := net_go d a (s.1.1, s.2) j
  have h2 := net_go d (JointStep.flip a) (s.1.2 + hop d a, writes d a s.1.1 s.2) j
  simp only [go] at h1 h2
  rw [pairGo, h2, h1]
  obtain ⟨i, b⟩ := a
  cases b <;> by_cases h : j = i <;> simp [JointStep.flip, h]

/-! ## Each coin that is not the bounce -/

/-- `t` is a next state of `s` with the coin `G`. -/
def Next (G : Matrix Way Way ℂ) (s t : Charge X) : Prop := ∃ b, G b s.2 ≠ 0 ∧ t = (go d b s.1, JointStep.flip b)

theorem next_total {s : Charge X} {b : Way} : ∑ j, net ((go d b s.1, JointStep.flip b) : Charge X) j = ∑ j, net s j - if b.2 then 1 else -1 := by
  have : ∀ j, net ((go d b s.1, JointStep.flip b) : Charge X) j = net s j - if j = b.1 then (if b.2 then 1 else -1) else 0 := fun j => net_go d b s.1 j
  simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- **There is always a road on which the total grows for ever**, one unit in each tick, if the coin is not the bounce. -/
theorem road {u e o : ℂ} (moves : ¬(u = e ∧ e = o)) (s : Charge X) : ∃ r : ℕ → Charge X, r 0 = s ∧ (∀ n, Next d (PortCoin.coin u e o) (r n) (r (n + 1))) ∧ ((∀ n : ℕ, ∑ j, net (r n) j = ∑ j, net s j - n) ∨ ∀ n : ℕ, ∑ j, net (r n) j = ∑ j, net s j + n) := by
  by_cases h : u = e
  · have ne : e ≠ o := fun k => moves ⟨h, k⟩
    have g (c : Way) : PortCoin.coin u e o (JointStep.flip c) c ≠ 0 := by
      have : ∀ c : Way, JointStep.flip c ≠ c := by decide
      simp only [PortCoin.coin, h, this, ite_false, ite_true, sub_self, zero_div, zero_add]
      exact div_ne_zero (sub_ne_zero.2 ne) two_ne_zero
    let f : Charge X → Charge X := fun t => (go d (JointStep.flip t.2) t.1, t.2)
    have way (n : ℕ) : (f^[n] s).2 = s.2 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih
    have st (t : Charge X) : f t = (go d (JointStep.flip t.2) t.1, JointStep.flip (JointStep.flip t.2)) := by simp only [f, JointStep.flip_flip]
    have tot (n : ℕ) : ∑ j, net (f^[n] s) j = ∑ j, net s j - n * if (JointStep.flip s.2).2 then 1 else -1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', st, next_total, way, ih]; push_cast; ring
    refine ⟨fun n => f^[n] s, rfl, fun n => ⟨JointStep.flip (f^[n] s).2, g _, ?_⟩, ?_⟩
    · simp only [Function.iterate_succ_apply']; exact st _
    · by_cases k : (JointStep.flip s.2).2 = true
      · left; intro n; rw [tot, ite_eq_left k, mul_one]
      · right; intro n; rw [tot, ite_eq_right k]; ring
  · let w : Way → Way := fun c => (c.1 + 1, true)
    have g (c : Way) : PortCoin.coin u e o (w c) c ≠ 0 := by
      have h1 : ∀ c : Way, (c.1 + 1, true) ≠ c ∧ (c.1 + 1, true) ≠ JointStep.flip c := by decide
      simp only [PortCoin.coin, w, h1, ite_false, add_zero]
      exact div_ne_zero (sub_ne_zero.2 h) (by norm_num)
    let f : Charge X → Charge X := fun t => (go d (w t.2) t.1, JointStep.flip (w t.2))
    refine ⟨fun n => f^[n] s, rfl, fun n => ⟨w (f^[n] s).2, g _, by simp only [Function.iterate_succ_apply']; rfl⟩, .inl fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      change ∑ j, net (f^[n + 1] s) j = _
      change ∑ j, net (f^[n] s) j = _ at ih
      rw [Function.iterate_succ_apply']
      change ∑ j, net ((go d (w (f^[n] s).2) (f^[n] s).1, JointStep.flip (w (f^[n] s).2)) : Charge X) j = _
      rw [next_total, ih]; simp [w]; ring

theorem road_new {r : ℕ → Charge X} {T : ℤ} (h : (∀ n : ℕ, ∑ j, net (r n) j = T - n) ∨ ∀ n : ℕ, ∑ j, net (r n) j = T + n) : Function.Injective r := by
  intro a b e
  rcases h with h | h <;> · have := h a; rw [e, h b] at this; omega

/-- **No finite set of states is closed**, for each coin of the family but the bounce. The phases of the prices do not matter. -/
theorem no_finite_range {u e o : ℂ} (moves : ¬(u = e ∧ e = o)) (B : Set (Charge X)) (some : B.Nonempty) (closed : ∀ s ∈ B, ∀ t, Next d (PortCoin.coin u e o) s t → t ∈ B) : ¬B.Finite := by
  intro fin
  obtain ⟨s, hs⟩ := some
  obtain ⟨r, r0, step, tot⟩ := road d moves s
  have inB (n : ℕ) : r n ∈ B := by
    induction n with
    | zero => rw [r0]; exact hs
    | succ n ih => exact closed _ ih _ (step n)
  exact Set.infinite_range_of_injective (road_new tot) (fin.subset (Set.range_subset_iff.2 inB))

/-- **Nothing pays.** No number that is read from the state and holds finitely many states below each budget is kept by a coin that is not the bounce. So the rule keeps no cost of the links and the charge. -/
theorem nothing_pays {u e o : ℂ} (moves : ¬(u = e ∧ e = o)) (F : Charge X → ℝ) (kept : ∀ s t, Next d (PortCoin.coin u e o) s t → F t = F s) (few : ∀ c, {s | F s ≤ c}.Finite) : False := by
  obtain ⟨r, r0, step, tot⟩ := road d moves ((0, 0), (0, true))
  have eq (n : ℕ) : F (r n) = F (r 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [kept _ _ (step n), ih]
  exact Set.infinite_range_of_injective (road_new tot) ((few (F (r 0))).subset (Set.range_subset_iff.2 fun n => (eq n).le))

/-- **The bounce does it with two states.** -/
theorem bounce_range {z : ℂ} (s : Charge X) : let B : Set (Charge X) := {s, bounce d s}; B.Finite ∧ ∀ s ∈ B, ∀ t, Next d (PortCoin.coin z z z) s t → t ∈ B := by
  refine ⟨Set.toFinite _, fun t ht r hr => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hr
  have e : b = t.2 := by
    by_contra k; simp [PortCoin.coin, k] at hb
  subst e
  rcases ht with rfl | rfl
  · exact .inr rfl
  · left; exact bounce_returns d s

/-! ## The far history of one start -/

/-- One tick of the amplitude: coin, hop, and phases of the state. It is `JointStep.joint` with nothing else at the node (`tick_joint`). -/
def tick (G : Matrix Way Way ℂ) (θ : Charge X → ℂ) (ψ : Charge X → ℂ) : Charge X → ℂ := fun t => θ t * ∑ c, G (JointStep.flip t.2) c * ψ (go d t.2 t.1, c)

omit [Fintype X] in
theorem tick_joint (G : Matrix Way Way ℂ) (ψ : Charge X → ℂ) (t : Charge X) : tick d G (fun _ => 1) ψ t = joint d (kroneckerMap (· * ·) G (1 : Matrix Unit Unit ℂ)) (fun s : All X Unit => ψ (s.1, s.2.1)) (t.1, (t.2, ())) := by
  rw [tick, one_mul, joint]
  change _ = ∑ c : Way × Unit, kroneckerMap (· * ·) G (1 : Matrix Unit Unit ℂ) (JointStep.flip t.2, ()) c * ψ (go d t.2 t.1, c.1)
  refine (Fintype.sum_equiv (Equiv.prodPUnit Way) _ _ fun c => ?_).symm
  simp [Matrix.kroneckerMap_apply]

/-- **At each time there is a history that went straight on all the time**, and nothing cancels it. Its amplitude has the size `‖t‖ⁿ`, with `t` the entry of the coin for going on. So the numbers have no top, and the share of the far ones is small. -/
theorem far_history (G : Matrix Way Way ℂ) (θ : ℕ → Charge X → ℂ) (hθ : ∀ n s, ‖θ n s‖ = 1) (s : Charge X) :
    let ψ : ℕ → Charge X → ℂ := fun n => Nat.rec (fun r => if r = s then 1 else 0) (fun n φ => tick d G (θ n) φ) n
    ∀ n : ℕ, ∃ t : Charge X, net t s.2.1 = net s s.2.1 + n * (if s.2.2 then 1 else -1) ∧ ‖ψ n t‖ = ‖G (JointStep.flip s.2) s.2‖ ^ n := by
  intro ψ n
  set σ : ℤ := if s.2.2 then 1 else -1 with hσ
  have s1 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  -- `p n` goes `n` hops against the way that is held
  let p : ℕ → Charge X := fun n => ((fun u : X × (Fin 3 → X → ℤ) => go d (JointStep.flip s.2) u)^[n] s.1, s.2)
  have back (n : ℕ) : go d s.2 (p (n + 1)).1 = (p n).1 := by
    simp only [p, Function.iterate_succ_apply']; exact met d s.2 _
  have tot (n : ℕ) : net (p n) s.2.1 = net s s.2.1 + n * σ := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      have := net_go d s.2 (p (n + 1)).1 s.2.1
      rw [back, ite_eq_left rfl] at this
      change net (p n) s.2.1 = net (p (n + 1)) s.2.1 - σ at this
      push_cast; linarith
  -- no history has a larger total, and only one has this one
  have top (n : ℕ) : ∀ r : Charge X, ψ n r ≠ 0 → σ * (net r s.2.1 - net s s.2.1) ≤ n ∧ (σ * (net r s.2.1 - net s s.2.1) = n → r = p n) := by
    induction n with
    | zero =>
      intro r h
      have : r = s := by by_contra k; exact h (by simp [ψ, k])
      subst this; simp [p]
    | succ n ih =>
      intro r h
      obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (show θ n r * ∑ c, G (JointStep.flip r.2) c * ψ n (go d r.2 r.1, c) ≠ 0 from h))
      obtain ⟨a, b⟩ := ih _ (right_ne_zero_of_mul hc)
      have g : net ((go d r.2 r.1, c) : Charge X) s.2.1 = net r s.2.1 - if s.2.1 = r.2.1 then (if r.2.2 then 1 else -1) else 0 := net_go d r.2 r.1 s.2.1
      rw [g] at a b
      have same : s.2.1 = r.2.1 → s.2.2 = r.2.2 → r.2 = s.2 := fun h1 h2 => (Prod.ext h1 h2).symm
      by_cases h1 : s.2.1 = r.2.1
      · by_cases h2 : s.2.2 = r.2.2
        · have rw2 := same h1 h2
          rw [ite_eq_left h1, ← h2] at a b
          change σ * (net r s.2.1 - σ - net s s.2.1) ≤ n at a
          have ex : σ * (net r s.2.1 - σ - net s s.2.1) = σ * (net r s.2.1 - net s s.2.1) - 1 := by linear_combination -s1
          rw [ex] at a
          refine ⟨by push_cast; linarith, fun q => ?_⟩
          have e := congrArg Prod.fst (b (by change σ * (net r s.2.1 - σ - net s s.2.1) = n; rw [ex, q]; push_cast; ring))
          rw [rw2] at e
          refine Prod.ext ?_ rw2
          have := only_six d s.2 (p n).1 r.1 e
          rw [this]; simp only [p, Function.iterate_succ_apply']; rfl
        · have o : (if r.2.2 then (1 : ℤ) else -1) = -σ := by
            rw [hσ]; revert h2; cases s.2.2 <;> cases r.2.2 <;> simp
          rw [ite_eq_left h1, o] at a
          have ex : σ * (net r s.2.1 - -σ - net s s.2.1) = σ * (net r s.2.1 - net s s.2.1) + 1 := by linear_combination s1
          rw [ex] at a
          exact ⟨by push_cast; linarith, fun q => by rw [q] at a; push_cast at a; linarith⟩
      · rw [ite_eq_right h1, sub_zero] at a
        exact ⟨by push_cast; linarith, fun q => by rw [q] at a; push_cast at a; linarith⟩
  refine ⟨p n, tot n, ?_⟩
  induction n with
  | zero => simp [ψ, p]
  | succ n ih =>
    change ‖θ n (p (n + 1)) * ∑ c, G (JointStep.flip s.2) c * ψ n (go d s.2 (p (n + 1)).1, c)‖ = _
    rw [norm_mul, hθ, one_mul, back, sum_eq_single s.2]
    · rw [norm_mul]
      change _ * ‖ψ n (p n)‖ = _
      rw [ih, pow_succ, mul_comm]
    · intro c _ hc
      have : ψ n ((p n).1, c) = 0 := by
        by_contra k
        have q := (top n _ k).2 (by
          change σ * (net (p n) s.2.1 - net s s.2.1) = n
          rw [tot]; linear_combination (n : ℤ) * s1)
        exact hc (congrArg Prod.snd q)
      rw [this, mul_zero]
    · simp

/-! ## What PM asks -/

/-- **A record that is this price does not persist** under the straight coin, in the model of the six pillars, for each bound and each reference. -/
theorem record_fails {E P : Type*} [NormedAddCommGroup E] [PillarNecessity.ProtocolReading P] (M : PillarNecessity.Model E P) (s : Charge X) (reads : ∀ n, (M.trace n).record = load ((straight d)^[n] s)) : ¬PillarNecessity.Persists M := by
  intro h
  obtain ⟨n, hn⟩ := ((straight_grows d s).eventually_gt_atTop (M.reference + M.recordBound)).exists
  have := (PillarNecessity.viable_at M h n).2.2.1
  rw [reads] at this
  linarith [(abs_le.1 this).2]

/-- **At one price of a unit the price of the numbers is silent**: `q = 4π`. Then it stops nothing. So a bound can not follow from the form of the price alone. -/
theorem silent_price (n : ℤ) : WholeRate.price (4 * Real.pi) n = 1 := by
  rw [WholeRate.price, Complex.exp_eq_one_iff]
  exact ⟨-n ^ 2, by push_cast; ring⟩

/-! ## The wave with no pattern in space -/

/-- **The law that forbids a wave of the pull says nothing at zero momentum.** Any size of an even ripple passes it (`MovingPull.no_scalar_wave` asks for a pattern in space). -/
theorem even_wave_free {p : E8Action.LinearGravity.Vector} (h1 : p 1 = 0) (h2 : p 2 = 0) (h3 : p 3 = 0) (ψ : ℝ) : E8Action.LinearGravity.einstein (E8Action.LinearGravity.signs (-1)) (MovingPull.slow (fun μ ν => p μ * p ν * ψ) fun μ ν => p μ * p ν * ψ) 0 0 = 0 := by
  rw [(MovingPull.two_potentials _ _ (fun _ _ => by ring) (fun _ _ => by ring)).1, h1, h2, h3]; ring

/-- **An even used capacity passes `Horizon.no_even_push`**, with nothing left over, at each size. -/
theorem even_load_free (e : Fin 3 → Equiv.Perm X) (K : ℝ) (x : X) : Horizon.mean e (fun _ => K) x = K + 0 := by
  simp [Horizon.mean, Fin.sum_univ_three]; try ring

/-! ## The list of what can grow -/

/-- **Three forms, for each kind of content.** Let the contents of an address have a cost with finitely many below each budget. Then a history comes back, or it spreads past each bound for good, or the cost at some address passes each bound. -/
theorem three_forms {A : Type*} (o : A) (κ : A → ℝ) (few : ∀ c, {a | κ a ≤ c}.Finite) (s : ℕ → E8Action.ClockRing.V → A) :
    (∃ i j, i < j ∧ ∃ v, s j = WaysToGrow.moved v (s i)) ∨ (∀ R, ∃ N, ∀ n, N ≤ n → ¬WaysToGrow.Within o (s n) R) ∨ ∀ C, ∃ n x, C < κ (s n x) := by
  by_cases h : ∀ C, ∃ n x, C < κ (s n x)
  · exact .inr (.inr h)
  push Not at h
  obtain ⟨C, hC⟩ := h
  let A' := {a // κ a ≤ max C (κ o)}
  have : Finite A' := (few _).to_subtype
  let s' : ℕ → E8Action.ClockRing.V → A' := fun n x => ⟨s n x, (hC n x).trans (le_max_left _ _)⟩
  rcases WaysToGrow.back_or_spread (o := (⟨o, le_max_right _ _⟩ : A')) s' with ⟨i, j, ij, v, e⟩ | w
  · exact .inl ⟨i, j, ij, v, funext fun x => congrArg Subtype.val (congrFun e x)⟩
  · refine .inr (.inl fun R => ?_)
    obtain ⟨N, hN⟩ := w R
    refine ⟨N, fun n hn k => hN n hn ?_⟩
    obtain ⟨c, hc⟩ := k
    exact ⟨c, fun x hx => hc x fun q => hx (Subtype.ext q)⟩

/-- **With a top on the cost at each address the old list is whole again.** -/
theorem with_top {A : Type*} (o : A) (κ : A → ℝ) (few : ∀ c, {a | κ a ≤ c}.Finite) (s : ℕ → E8Action.ClockRing.V → A) {C : ℝ} (top : ∀ n x, κ (s n x) ≤ C) :
    (∃ i j, i < j ∧ ∃ v, s j = WaysToGrow.moved v (s i)) ∨ ∀ R, ∃ N, ∀ n, N ≤ n → ¬WaysToGrow.Within o (s n) R := by
  rcases three_forms o κ few s with h | h | h
  · exact .inl h
  · exact .inr h
  · obtain ⟨n, x, k⟩ := h C; exact absurd (top n x) (not_le.2 k)

end E8Transitions.PortPrice
