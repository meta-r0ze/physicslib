import E8Transitions.SlowRecord
import PersistenceMechanics.Capture

/-!
# Does a bound record make itself?

`SlowRecord` sets the ring at the start: who passes to whom. Here the rule sees only places and steps.

**The rule.** Each node moves by its step. Then two nodes trade their steps if each is the only one within one hop of the other, and the overlap of the steps is one.
* `trade_twice`, `rule_injective`: a trade done twice is no trade. So the rule loses nothing.
* `nameless`: it uses no names. If the nodes are numbered in another way, the history is the same.

**A ring from one place needs names.** `alike_stay`: under any nameless rule two nodes with one place and one step stay alike. `ring_named`: so no nameless rule runs a ring of `SlowRecord` in which a step comes twice
with different followers, if all start at one place. The slow rings of `slow_pair` are of this kind. **They are admitted, and they do not make themselves in this way.**

**Pairs run themselves.** `pair_holds`: two nodes at one place, with overlap one and steps within one hop, are together again after each two ticks, for ever.

**Strangers.** With a third node (`pair_and_third`: a pair goes on for ever if the third goes away):
* `broken`: a third node comes, and the three go apart for ever.
* `formed`: three loose nodes come from far, and two of them are a pair for ever. The third goes away.
* This is `PersistenceMechanics.Capture`: what can form can break, and what lasts needs something that goes away for ever.

**A pair is not slow.** `pair_grain`: two such pairs have the same mean step or part by at least `√2/2` of a hop for each tick (`8` in `far` of the double). So this rule gives bound records and no small shifts.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.Trade
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space Opening OwnRoute OwnTurn ClosedStart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Within one hop. -/
def Near (x : ι → V) (i j : ι) : Prop := i ≠ j ∧ far (x i - x j) ≤ 4

instance (x : ι → V) (i j : ι) : Decidable (Near x i j) := by unfold Near; infer_instance

omit [Fintype ι] [DecidableEq ι] in
theorem near_symm {x : ι → V} {i j : ι} (h : Near x i j) : Near x j i :=
  ⟨h.1.symm, by have := h.2; rw [← neg_sub, far, place_neg]; simpa [far] using this⟩

/-- Each is the only one near the other. -/
def Only (x : ι → V) (i j : ι) : Prop := Near x i j ∧ (∀ k, Near x i k → k = j) ∧ ∀ k, Near x j k → k = i

instance (x : ι → V) (i j : ι) : Decidable (Only x i j) := by unfold Only; infer_instance

omit [Fintype ι] [DecidableEq ι] in
theorem only_symm {x : ι → V} {i j : ι} (h : Only x i j) : Only x j i := ⟨near_symm h.1, h.2.2, h.2.1⟩

/-- **The trade.** -/
def trade (x c : ι → V) (i : ι) : V := c i + ∑ j, if Only x i j ∧ pairing (c i) (c j) = 1 then c j - c i else 0

/-- Move, then trade. -/
def rule (w : World ι) : World ι := (w.1 + w.2, trade (w.1 + w.2) w.2)

theorem trade_only {x c : ι → V} {i j : ι} (h : Only x i j) : trade x c i = if pairing (c i) (c j) = 1 then c j else c i := by
  rw [trade, sum_eq_single j (fun k _ ne => by simp [show ¬ Only x i k from fun o => ne (h.2.1 k o.1)]) (by simp)]
  by_cases o : pairing (c i) (c j) = 1 <;> simp [h, o]

theorem trade_none {x c : ι → V} {i : ι} (h : ∀ j, ¬ Only x i j) : trade x c i = c i := by simp [trade, h]

/-- **A trade done twice is no trade.** -/
theorem trade_twice (x c : ι → V) : trade x (trade x c) = c := by
  funext i
  by_cases h : ∃ j, Only x i j
  · obtain ⟨j, h⟩ := h
    rw [trade_only h, trade_only h, trade_only (only_symm h), Release.comm (c j)]
    by_cases o : pairing (c i) (c j) = 1
    · simp [o, Release.comm (c j) (c i)]
    · simp [o]
  · push Not at h
    rw [trade_none h, trade_none h]

theorem rule_injective : Function.Injective (rule (ι := ι)) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  have a : x + c = y + d := congrArg Prod.fst h
  have b : trade (x + c) c = trade (y + d) d := congrArg Prod.snd h
  rw [← a] at b
  have e : c = d := by rw [← trade_twice (x + c) c, b, trade_twice]
  subst e
  rw [add_right_cancel a]

/-- Number the nodes in another way. -/
def renumber (σ : Equiv.Perm ι) (w : World ι) : World ι := (w.1 ∘ σ, w.2 ∘ σ)

/-- **No names.** -/
theorem nameless (σ : Equiv.Perm ι) (w : World ι) : rule (renumber σ w) = renumber σ (rule w) := by
  have n (x : ι → V) (i j : ι) : Near (x ∘ σ) i j ↔ Near x (σ i) (σ j) := by simp [Near]
  have o (x : ι → V) (i j : ι) : Only (x ∘ σ) i j ↔ Only x (σ i) (σ j) := by
    simp only [Only, n]
    refine and_congr Iff.rfl (and_congr ⟨fun h k hk => ?_, fun h k hk => σ.injective (h _ hk)⟩ ⟨fun h k hk => ?_, fun h k hk => σ.injective (h _ hk)⟩) <;>
    · have := h (σ.symm k) (by simpa using hk)
      rw [← this, Equiv.apply_symm_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  change trade ((w.1 + w.2) ∘ σ) (w.2 ∘ σ) i = trade (w.1 + w.2) w.2 (σ i)
  simp only [trade, o, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun j => if Only (w.1 + w.2) (σ i) j ∧ pairing (w.2 (σ i)) (w.2 j) = 1 then w.2 j - w.2 (σ i) else 0

omit [Fintype ι] in
/-- **Alike stays alike**, for each nameless rule. -/
theorem alike_stay {F : World ι → World ι} (h : ∀ σ w, F (renumber σ w) = renumber σ (F w)) {w : World ι} {i j : ι} (p : w.1 i = w.1 j) (s : w.2 i = w.2 j) (n : ℕ) :
    (F^[n] w).1 i = (F^[n] w).1 j ∧ (F^[n] w).2 i = (F^[n] w).2 j := by
  have fix (g : ι → V) (e : g i = g j) : g ∘ Equiv.swap i j = g := by
    funext k
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with a b
    exacts [a ▸ e.symm, b ▸ e, rfl]
  have k : renumber (Equiv.swap i j) (F^[n] w) = F^[n] w := by
    induction n with
    | zero => exact Prod.ext (fix _ p) (fix _ s)
    | succ n ih => rw [Function.iterate_succ_apply', ← h, ih]
  exact ⟨by simpa [renumber] using (congrFun (congrArg Prod.fst k) j), by simpa [renumber] using (congrFun (congrArg Prod.snd k) j)⟩

/-- **A slow ring from one place needs names.** In a ring with two corner ticks or more, and an axis tick, two nodes are alike at the start and not later. -/
theorem ring_named {N k : ℕ} (hk : 2 ≤ k) (hN : k < N) {F : World (Fin N) → World (Fin N)} (h : ∀ σ w, F (renumber σ w) = renumber σ (F w)) :
    ¬ ∀ n, F^[n] (0, fun i => SlowRecord.two N k i) = (fun i : Fin N => SlowRecord.spot (SlowRecord.two N k) n i, fun i : Fin N => SlowRecord.two N k (i + n)) := by
  intro run
  have a := (alike_stay h (w := (0, fun i : Fin N => SlowRecord.two N k i)) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl
    (by simp [SlowRecord.two, Nat.mod_eq_of_lt (show 1 < N by omega), show 1 < k by omega, show 0 < k by omega]) (k - 1)).2
  rw [run] at a
  simp only [SlowRecord.two, zero_add, show 1 + (k - 1) = k by omega, Nat.mod_eq_of_lt (show k - 1 < N by omega), Nat.mod_eq_of_lt hN, lt_irrefl, show k - 1 < k by omega, ite_true, ite_false] at a
  exact absurd a (by decide +kernel)

/-! ### Going away -/

/-- What goes out stays out. -/
theorem far_out {z w : V} (h : 0 ≤ ∑ i, place z i * place w i) (n : ℕ) : far z ≤ far (z + n • w) := by
  have e : far (z + n • w) = far z + 2 * n * ∑ i, place z i * place w i + n ^ 2 * far w := by
    simp only [far, place_add, place_nsmul, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  have := far_nonneg w
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) n) h, mul_nonneg (sq_nonneg (n : ℤ)) this]

/-- Nobody is near: go on. -/
theorem no_trade {x c : ι → V} (h : ∀ i j, i ≠ j → 4 < far ((x + c) i - (x + c) j)) : rule (x, c) = (x + c, c) :=
  Prod.ext rfl (funext fun i => trade_none fun j o => absurd o.1.2 (not_le.2 (h i j o.1.1)))

/-- **Loose nodes that go apart keep their steps for ever.** -/
theorem loose {x c : ι → V} (h : ∀ i j, i ≠ j → 4 < far (x i - x j) ∧ 0 ≤ ∑ k, place (x i - x j) k * place (c i - c j) k) (n : ℕ) : rule^[n] (x, c) = (x + n • c, c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x + n • c + c = x + (n + 1) • c := by rw [succ_nsmul]; abel
    rw [Function.iterate_succ_apply', ih, no_trade, e]
    intro i j ne
    have : (x + n • c + c) i - (x + n • c + c) j = x i - x j + (n + 1) • (c i - c j) := by
      rw [e]; simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
    rw [this]
    exact (h i j ne).1.trans_le (far_out (h i j ne).2 _)

/-- **Loose nodes that come together were loose for ever.** Any number of ticks ago they were on straight lines. -/
theorem from_far {x c : ι → V} (h : ∀ i j, i ≠ j → 4 < far (x i - x j) ∧ 0 ≤ ∑ k, place (x i - x j) k * place (c j - c i) k) (n : ℕ) : rule^[n] (x - n • c, c) = (x, c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x - (n + 1) • c + c = x - n • c := by rw [succ_nsmul]; abel
    rw [Function.iterate_succ_apply, no_trade, e, ih]
    intro i j ne
    have : (x - (n + 1) • c + c) i - (x - (n + 1) • c + c) j = x i - x j + n • (c j - c i) := by
      rw [e]; simp only [Pi.sub_apply, Pi.smul_apply, smul_sub]; abel
    rw [this]
    exact (h i j ne).1.trans_le (far_out (h i j ne).2 _)

/-! ### Pairs -/

/-- **Two nodes hold each other for ever.** -/
theorem pair_holds {p r : V} (o : pairing p r = 1) (near : far (p - r) ≤ 4) (x : V) (n : ℕ) : rule^[2 * n] (fun _ : Fin 2 => x, ![p, r]) = (fun _ => x + n • (p + r), ![p, r]) := by
  have only (y : Fin 2 → V) (h : far (y 0 - y 1) ≤ 4) : Only y 0 1 :=
    ⟨⟨by decide, h⟩, fun k hk => by have := hk.1; fin_cases k <;> simp_all, fun k hk => by have := hk.1; fin_cases k <;> simp_all⟩
  have t (y : Fin 2 → V) (a b : V) (h : far (y 0 - y 1) ≤ 4) (o : pairing a b = 1) : trade y ![a, b] = ![b, a] := by
    funext i; fin_cases i
    · exact (trade_only (only y h)).trans (by simp [o])
    · exact (trade_only (only_symm (only y h))).trans (by simp [Release.comm b, o])
  have two (x : V) : rule^[2] (fun _ : Fin 2 => x, ![p, r]) = (fun _ => x + (p + r), ![p, r]) := by
    have a : rule (fun _ : Fin 2 => x, ![p, r]) = (![x + p, x + r], ![r, p]) := by
      refine Prod.ext (by funext i; fin_cases i <;> rfl) (t _ _ _ ?_ o)
      simpa using near
    rw [Function.iterate_succ_apply, Function.iterate_one, a]
    refine Prod.ext (by funext i; fin_cases i; exacts [show x + p + r = x + (p + r) by abel, show x + r + p = x + (p + r) by abel]) (t _ _ _ ?_ (by rw [Release.comm]; exact o))
    simp only [Pi.add_apply, cons_val_zero, cons_val_one]
    rw [show x + p + r - (x + r + p) = 0 by abel]
    decide
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply, two, ih, succ_nsmul]
    refine Prod.ext (funext fun _ => ?_) rfl
    change x + (p + r) + n • (p + r) = x + (n • (p + r) + (p + r))
    rw [add_assoc, add_comm (p + r)]

/-- **A pair goes on for ever if the third goes away.** `z` is where the third is, seen from the pair. In two ticks this changes by `s + s - (p + r)`. -/
theorem pair_and_third {p r s : V} (o : pairing p r = 1) (near : far (p - r) ≤ 4) (x z : V)
    (h : ∀ d ∈ [0, s - p, s - r], 4 < far (z + d) ∧ 0 ≤ ∑ k, place (z + d) k * place (s + s - (p + r)) k) (n : ℕ) :
    rule^[2 * n] (![x + z, x, x], ![s, p, r]) = (![x + z + n • (s + s), x + n • (p + r), x + n • (p + r)], ![s, p, r]) := by
  have flip (a b : V) : far (a - b) = far (b - a) := by rw [← neg_sub, far, place_neg]; simp [far]
  have only (y : Fin 3 → V) (h : far (y 1 - y 2) ≤ 4) (h1 : 4 < far (y 0 - y 1)) (h2 : 4 < far (y 0 - y 2)) : Only y 1 2 ∧ ∀ j, ¬ Only y 0 j := by
    have h1' : 4 < far (y 1 - y 0) := by rwa [flip]
    have h2' : 4 < far (y 2 - y 0) := by rwa [flip]
    refine ⟨⟨⟨by decide, h⟩, fun k hk => ?_, fun k hk => ?_⟩, fun j hj => ?_⟩
    · fin_cases k
      exacts [absurd hk.2 (not_le.2 h1'), absurd rfl hk.1, rfl]
    · fin_cases k
      exacts [absurd hk.2 (not_le.2 h2'), rfl, absurd rfl hk.1]
    · fin_cases j
      exacts [absurd rfl hj.1.1, absurd hj.1.2 (not_le.2 h1), absurd hj.1.2 (not_le.2 h2)]
  have t (y : Fin 3 → V) (a b : V) (h : far (y 1 - y 2) ≤ 4) (h1 : 4 < far (y 0 - y 1)) (h2 : 4 < far (y 0 - y 2)) (o : pairing a b = 1) : trade y ![s, a, b] = ![s, b, a] := by
    obtain ⟨u, v⟩ := only y h h1 h2
    funext i; fin_cases i
    · exact trade_none v
    · exact (trade_only u).trans (by simp [o])
    · exact (trade_only (only_symm u)).trans (by simp [Release.comm b, o])
  have two (x z : V) (h0 : 4 < far (z + (s - p))) (h1 : 4 < far (z + (s - r))) (h2 : 4 < far (z + (s + s - (p + r)))) :
      rule^[2] (![x + z, x, x], ![s, p, r]) = (![x + z + (s + s), x + (p + r), x + (p + r)], ![s, p, r]) := by
    have a : rule (![x + z, x, x], ![s, p, r]) = (![x + z + s, x + p, x + r], ![s, r, p]) := by
      refine Prod.ext (by funext i; fin_cases i <;> rfl) (t _ _ _ ?_ ?_ ?_ o)
      · change far (x + p - (x + r)) ≤ 4
        rwa [add_sub_add_left_eq_sub]
      · change 4 < far (x + z + s - (x + p))
        rwa [show x + z + s - (x + p) = z + (s - p) by abel]
      · change 4 < far (x + z + s - (x + r))
        rwa [show x + z + s - (x + r) = z + (s - r) by abel]
    rw [Function.iterate_succ_apply, Function.iterate_one, a]
    refine Prod.ext (by funext i; fin_cases i; exacts [show x + z + s + s = x + z + (s + s) by abel, show x + p + r = x + (p + r) by abel, show x + r + p = x + (p + r) by abel]) (t _ _ _ ?_ ?_ ?_ (by rw [Release.comm]; exact o))
    · change far (x + p + r - (x + r + p)) ≤ 4
      rw [show x + p + r - (x + r + p) = 0 by abel]
      decide
    · change 4 < far (x + z + s + s - (x + p + r))
      rwa [show x + z + s + s - (x + p + r) = z + (s + s - (p + r)) by abel]
    · change 4 < far (x + z + s + s - (x + r + p))
      rwa [show x + z + s + s - (x + r + p) = z + (s + s - (p + r)) by abel]
  have g (d : V) (hd : d ∈ [0, s - p, s - r]) (n : ℕ) : 4 < far (z + d + n • (s + s - (p + r))) := (h d hd).1.trans_le (far_out (h d hd).2 n)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x + z + n • (s + s) = x + n • (p + r) + (z + n • (s + s - (p + r))) := by rw [smul_sub]; abel
    rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply, ih, e, two]
    · refine Prod.ext ?_ rfl
      funext i; fin_cases i
      · change x + n • (p + r) + (z + n • (s + s - (p + r))) + (s + s) = x + z + (n + 1) • (s + s)
        rw [← e, succ_nsmul]; abel
      all_goals
        change x + n • (p + r) + (p + r) = x + (n + 1) • (p + r)
        rw [succ_nsmul]; abel
    · rw [add_right_comm]; exact g _ (by simp) n
    · rw [add_right_comm]; exact g _ (by simp) n
    · have := g 0 (by simp) (n + 1)
      rwa [add_zero, succ_nsmul, ← add_assoc] at this

/-! ### Strangers -/

/-- A pair, and a third node that comes near. The third is node `0`. -/
def meetPair : World (Fin 3) := (![![0, -2, -2, -4, -4, -4, -3, -2], 0, 0], ![![0, 1, 1, 2, 2, 1, 1, 1], ![-2, -2, -3, -4, -3, -3, -2, -1], ![-1, -1, -1, -2, -2, -2, -2, -1]])

/-- Three loose nodes. -/
def meetLoose : World (Fin 3) := (![0, ![1, -1, 0, -2, -3, -3, -3, -2], ![-1, -3, -4, -6, -5, -5, -3, -2]], ![![0, -1, -1, -2, -2, -2, -1, -1], ![1, 1, 1, 2, 2, 1, 1, 0], ![2, 2, 3, 4, 3, 2, 1, 0]])

/-- **A third node breaks a pair.** Nodes `1` and `2` would hold each other for ever. After the third has come all three go apart on straight lines, for ever. -/
theorem broken : (∀ i, meetPair.2 i ∈ ticks) ∧ (pairing (meetPair.2 1) (meetPair.2 2) = 1 ∧ far (meetPair.2 1 - meetPair.2 2) ≤ 4 ∧ meetPair.1 1 = meetPair.1 2) ∧
    ∃ w : World (Fin 3), ∀ n, rule^[n + 2] meetPair = (w.1 + n • w.2, w.2) ∧ ∀ i j, i ≠ j → 4 < far ((w.1 + n • w.2) i - (w.1 + n • w.2) j) := by
  refine ⟨by decide +kernel, by decide +kernel, rule^[2] meetPair, fun n => ?_⟩
  have h : ∀ i j, i ≠ j → 4 < far ((rule^[2] meetPair).1 i - (rule^[2] meetPair).1 j) ∧
      0 ≤ ∑ k, place ((rule^[2] meetPair).1 i - (rule^[2] meetPair).1 j) k * place ((rule^[2] meetPair).2 i - (rule^[2] meetPair).2 j) k := by decide +kernel
  refine ⟨by rw [Function.iterate_add_apply]; exact loose h n, fun i j ne => ?_⟩
  generalize rule^[2] meetPair = w at h ⊢
  have : (w.1 + n • w.2) i - (w.1 + n • w.2) j = w.1 i - w.1 j + n • (w.2 i - w.2 j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
  rw [this]
  exact (h i j ne).1.trans_le (far_out (h i j ne).2 n)

/-- **Three loose nodes make a pair.** They come from far on straight lines. From the second tick on nodes `1` and `2` hold each other for ever, and node `0` goes away. -/
theorem formed : (∀ i, meetLoose.2 i ∈ ticks) ∧ (∀ n : ℕ, rule^[n] (meetLoose.1 - n • meetLoose.2, meetLoose.2) = meetLoose) ∧
    ∃ w : World (Fin 3), w.1 1 = w.1 2 ∧ ∀ n, rule^[2 * n + 2] meetLoose = (![w.1 0 + n • (w.2 0 + w.2 0), w.1 1 + n • (w.2 1 + w.2 2), w.1 1 + n • (w.2 1 + w.2 2)], w.2) := by
  refine ⟨by decide +kernel, from_far (by decide +kernel), rule^[2] meetLoose, by decide +kernel, fun n => ?_⟩
  have e : rule^[2] meetLoose = (![(rule^[2] meetLoose).1 1 + ((rule^[2] meetLoose).1 0 - (rule^[2] meetLoose).1 1), (rule^[2] meetLoose).1 1, (rule^[2] meetLoose).1 1],
      ![(rule^[2] meetLoose).2 0, (rule^[2] meetLoose).2 1, (rule^[2] meetLoose).2 2]) := by decide +kernel
  have h := pair_and_third (p := (rule^[2] meetLoose).2 1) (r := (rule^[2] meetLoose).2 2) (s := (rule^[2] meetLoose).2 0) (by decide +kernel) (by decide +kernel)
    ((rule^[2] meetLoose).1 1) ((rule^[2] meetLoose).1 0 - (rule^[2] meetLoose).1 1) (by decide +kernel) n
  rw [← e, add_sub_cancel] at h
  rw [Function.iterate_add_apply, h]
  exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)

/-! ### Speeds of pairs -/

/-- The pairs that hold inside one hop. -/
def pairs : List (V × V) := (TickSpeeds.ticks ×ˢ TickSpeeds.ticks).filter fun a => pairing a.1 a.2 = 1 ∧ far (a.1 - a.2) ≤ 4 ∧ 0 < far (a.1 - a.2)

/-- **Pairs are not slow beside each other.** -/
theorem pair_grain : ∀ a ∈ pairs, ∀ b ∈ pairs, far (a.1 + a.2 - (b.1 + b.2)) = 0 ∨ 8 ≤ far (a.1 + a.2 - (b.1 + b.2)) := by decide +kernel

end E8Transitions.Trade
