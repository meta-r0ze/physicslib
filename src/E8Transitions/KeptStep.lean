import E8Transitions.Flow
import E8Transitions.LinkShift

/-!
# Is the mean step at a place kept?

`Flow.same_rate`: no event raises the rate of a sky with one law, if it keeps the mean step at its place. Here that premise is derived for records, as far as it is true.

**What a rule keeps that is the same at each place and each tick.** Move all by one hop, or wait one tick. This gives a state the phase of its total momentum, or of its total phase for each tick. A rule that does not see the move can join only states with the same number, up to whole turns.
* `kept_turn`: so **the total momentum and the total phase are kept, up to whole turns.** This holds for births, meetings and steps of any kind, with any number of parts.
* `kept_small`: if the change is less than one turn, it is zero. For slow records of small phase this is so.

**Does the pattern of a refresh spoil this?** A refresh has `43` ticks, and a rule may read which one it is.
* The place in the refresh is a part of the state (`E8Action.ClockRing.clockReading`). `with_clock`: a rule that reads it is one fixed rule for the state and the clock together.
* The momentum does not see it: nodes that started together have the same place in the refresh, wherever they are (`TickCount.ticks`). So `kept_turn` holds for the momentum with no change.
* The phase is weaker. `kept_slot`: a rule that repeats after `m` ticks keeps the phase for each tick up to whole parts `2π/m`, and not up to whole turns. For `m = 43` this part is `2π` events (`slot_events`). `kept_light`: **if the change is less than `6` events, the phase is kept.** So for electrons and for light the pattern does nothing.
* The laws of light (`TickLight`) and matter (`ForwardStep`) do not read the clock. For them `kept_turn` holds as it is.

An event of heavy records that reads the clock could give `2π` events of phase to the clock or take them from it. **A step with a kept bill has no such event.** `no_slot`: the common tick moves the place in the refresh by one. A bill that is kept does not change with this tick, so it is the same bill at each place of the refresh, and reads none of them. The silent step of `RootHop` is of this kind. Then the phase is kept in full, for heavy records too (`E8Action.OnePulse.no_whole_turn`).

**From momentum to steps.** `weight`: the momentum of a slow record is `3 tan μ` times its speed, with `μ` its rest phase (`ForwardStep.pair`). So the kept sum is that of the steps, each with the weight `tan μ`. But the kept phase is the sum of the `μ`. **The two weights are not the same number.**
* `rate_ratio`: an event that changes the sum of the weights from `M` to `M'` at each place changes the rate to `H' = H · M / M'`.
* `same_kinds`: so if the kinds of the records at each place are the same after, or only move between places, the rate is kept.

**One way to a push is left.** `parts_push`: a record that goes over into two of less phase has less weight after, so the parts go faster. `push_bound`: the gain is at most `tan μ / μ` in all, for any number of parts and steps. For small `μ` this is `1 + μ²/3`. With one event for each refresh, `μ = 1/43`, it is `1.0002`. The reverse, light records that join to a heavy one, slows by the same factor.

* `only_once`: and it is a gain that comes once. Whatever the records do in a history, joins and partings in any order, the speed never passes `W / Φ` times the first one, with `W` the first weight and `Φ` the kept phase. **So it is not a way to grow for good.**

**Records of many lines.** Lines that move together have one speed, so the weights add: `Σ tan μ`. `lines_least`: this is never less than the rest phase `Σ μ` of the whole. `many_lines`: if a rest phase is spread evenly over more and more lines, the weight goes to it. **So a heavy record of many lines pushes less than one of few lines, and the bound `only_once` holds for the lines.**

**A new record is paid with phase.** `few_records`: the phase of a wave of matter is at least its rest phase (`ForwardStep.pair_rises`). So if the total phase `Φ` is kept and each record has a rest phase of `μ₀` or more, there are at most `Φ / μ₀` records at any time. **Births of matter end**, and the parents pay for them. Waves with no rest phase are not bounded by this.

So **a sky of records with small rest phases does not speed up.** A push of a size that matters needs records whose rest phase is near one radian for each tick, and that turn into lighter ones everywhere at the same time.

**Premises:** the rule of an event is the same at each place. It is the same at each tick (which follows for a step with a kept bill, `no_slot`), or it reads the clock and its records are light. Records are slow, so their speed is used to the first order and their phase is the rest phase. The rest phase is below a quarter turn. That an event does not change a total by a whole turn is `kept_small` for small phases only. For a node that is a single tick and not a record, a rule can still be the same everywhere and change its steps (`Reproduction.more_nodes_obey`).
-/

noncomputable section
open Filter Topology Finset
namespace E8Transitions.KeptStep
open LinkShift

/-- `P` is the total of a state: its momentum along an axis, or its phase for each tick. The rule `M` does not see a move by one hop, or by one tick. -/
def Same {S : Type*} (P : S → ℝ) (M : S → S → ℂ) : Prop := ∀ c d, Complex.exp (P d * Complex.I) * M d c = M d c * Complex.exp (P c * Complex.I)

/-- **The total is kept, up to whole turns.** -/
theorem kept_turn {S : Type*} {P : S → ℝ} {M : S → S → ℂ} (h : Same P M) {c d : S} (hM : M d c ≠ 0) : ∃ z : ℤ, P d = P c + z * (2 * Real.pi) := by
  have e := h c d
  rw [mul_comm (M d c)] at e
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ hM e)
  refine ⟨z, ?_⟩
  have := congrArg Complex.im hz
  simpa using this

/-- **A change of less than a turn is none.** -/
theorem kept_small {S : Type*} {P : S → ℝ} {M : S → S → ℂ} (h : Same P M) {c d : S} (hM : M d c ≠ 0) (small : |P d - P c| < 2 * Real.pi) : P d = P c := by
  obtain ⟨z, hz⟩ := kept_turn h hM
  have t : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hz, add_sub_cancel_left, abs_mul, abs_of_pos t] at small
  have a : |(z : ℝ)| < 1 := by nlinarith
  have b : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast a)
  rw [hz, b]; simp

/-- **A rule that reads the clock is one rule for the state and the clock.** `U c` is the step in the slot `c`. -/
theorem with_clock {m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S] (U : ZMod m → Matrix S S ℂ) (h : ∀ c, (U c).conjTranspose * U c = 1) :
    ∃ W : Matrix (ZMod m × S) (ZMod m × S) ℂ, W.conjTranspose * W = 1 ∧ ∀ c d s t, W (d, t) (c, s) = if d = c + 1 then U c t s else 0 := by
  refine ⟨Matrix.of fun p q => if p.1 = q.1 + 1 then U q.1 p.2 q.2 else 0, ?_, fun _ _ _ _ => rfl⟩
  ext ⟨c, s⟩ ⟨c', s'⟩
  have g := congrFun (congrFun (h c) s) s'
  rw [Matrix.mul_apply] at g ⊢
  rw [Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply] at g ⊢
  rw [sum_eq_single (c + 1) (fun d _ hd => sum_eq_zero fun t _ => by simp [hd]) (by simp)]
  by_cases e : c = c'
  · subst e
    simpa [Matrix.one_apply] using g
  · have n : c + 1 ≠ c' + 1 := fun k => e (add_right_cancel k)
    simp [n, e]

/-- **If the rule repeats after `m` ticks**, the phase for each tick is kept up to whole parts of a turn. `M` is the rule of `m` ticks together. -/
theorem kept_slot {S : Type*} {m : ℕ} (hm : 0 < m) {P : S → ℝ} {M : S → S → ℂ} (h : Same (fun s => m * P s) M) {c d : S} (hM : M d c ≠ 0) : ∃ z : ℤ, P d = P c + z * (2 * Real.pi / m) := by
  obtain ⟨z, hz⟩ := kept_turn h hM
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  exact ⟨z, by field_simp; linarith⟩

/-- The common tick: the place in the refresh goes on by one, and nothing else changes. -/
def tick (m : ℕ) (S : Type*) [DecidableEq S] : Matrix (ZMod m × S) (ZMod m × S) ℂ := Matrix.of fun p q => if p.1 = q.1 + 1 ∧ p.2 = q.2 then 1 else 0

/-- A bill that may read the place in the refresh. -/
def reads {m : ℕ} {S : Type*} (H : ZMod m → Matrix S S ℂ) : Matrix (ZMod m × S) (ZMod m × S) ℂ := Matrix.of fun p q => if p.1 = q.1 then H p.1 p.2 q.2 else 0

/-- **A bill that the common tick keeps reads no place in the refresh.** -/
theorem no_slot {m : ℕ} [NeZero m] {S : Type*} [Fintype S] [DecidableEq S] {H : ZMod m → Matrix S S ℂ} (kept : tick m S * reads H = reads H * tick m S) (c : ZMod m) : H c = H 0 := by
  have next : ∀ c, H (c + 1) = H c := fun c => by
    ext s t
    have e := congrFun (congrFun kept (c + 1, s)) (c, t)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single (c, s), Fintype.sum_eq_single (c + 1, t)] at e
    · simpa [tick, reads] using e.symm
    · rintro ⟨d, u⟩ h
      by_cases k : d = c + 1 ∧ u = t
      · exact absurd (by rw [k.1, k.2]) h
      · simp [tick, k]
    · rintro ⟨d, u⟩ h
      by_cases k : d = c ∧ u = s
      · exact absurd (by rw [k.1, k.2]) h
      · have : tick m S (c + 1, s) (d, u) = 0 := ite_eq_right fun j => k ⟨(add_right_cancel j.1).symm, j.2.symm⟩
        rw [this, zero_mul]
  have all : ∀ n : ℕ, H n = H 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, next, ih]
  simpa using all c.val

/-- **The part is `2π` events**, more than six. -/
theorem slot_events : E8Substrate.OccupancyCost.massEvents (2 * Real.pi / E8Substrate.E8Values.Delta) = 2 * Real.pi ∧ 6 < 2 * Real.pi := by
  constructor
  · rw [E8Substrate.OccupancyCost.massEvents_eq]
    exact mul_div_cancel₀ _ (by norm_num [E8Substrate.E8Values.Delta_eq])
  · linarith [Real.pi_gt_three]

/-- **For light records the phase is kept**, also if the rule reads the clock. -/
theorem kept_light {S : Type*} {P : S → ℝ} {M : S → S → ℂ} (h : Same (fun s => (E8Substrate.E8Values.Delta : ℕ) * P s) M) {c d : S} (hM : M d c ≠ 0) (small : |E8Substrate.OccupancyCost.massEvents (P d - P c)| ≤ 6) : P d = P c := by
  have D : (0 : ℝ) < (E8Substrate.E8Values.Delta : ℕ) := by norm_num [E8Substrate.E8Values.Delta_eq]
  rw [E8Substrate.OccupancyCost.massEvents_eq] at small
  have := kept_small h hM (by rw [← mul_sub]; exact small.trans_lt slot_events.2)
  exact mul_left_cancel₀ D.ne' this

/-- **The momentum of a slow record is `3 tan μ` times its speed**, in every direction. -/
theorem weight {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < Real.pi / 2) : Tendsto (fun t => t / pace n μ t) (𝓝[>] 0) (𝓝 (3 * Real.tan μ)) := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have p := (pace_small hn h0 h1).inv₀ (by positivity)
  rw [show (Real.cos μ / (3 * Real.sin μ))⁻¹ = 3 * Real.tan μ by rw [Real.tan_eq_sin_div_cos]; field_simp] at p
  exact p.congr fun t => inv_div _ _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The rate goes as one over the weight.** At each of two places the weight is `M` before and `M'` after, and the momentum is kept. -/
theorem rate_ratio {p q c c' : W} (ne : p ≠ q) {H H' M M' : ℝ} (a : M' • (c' + H' • p) = M • (c + H • p)) (b : M' • (c' + H' • q) = M • (c + H • q)) : M' * H' = M * H := by
  have k : (M' * H' - M * H) • (p - q) = 0 := by
    have := congrArg₂ (· - ·) a b
    linear_combination (norm := module) this
  simpa [sub_eq_zero, ne] using k

/-- **The same kinds, the same rate**, for any numbers of parts `S` before and `T` after that stand around the place. -/
theorem same_kinds {κ κ' : Type*} (S : Finset κ) (T : Finset κ') {μ : κ → ℝ} {μ' : κ' → ℝ} {s : κ → W} {w' s' : κ' → W} {p c c' : W} {H H' : ℝ}
    (pos : 0 < ∑ k ∈ T, Real.tan (μ' k)) (kinds : ∑ k ∈ T, Real.tan (μ' k) = ∑ k ∈ S, Real.tan (μ k))
    (around : ∑ k ∈ S, Real.tan (μ k) • s k = 0) (around' : ∑ k ∈ T, Real.tan (μ' k) • s' k = 0) (law : ∀ k ∈ T, w' k = c' + H' • (p + s' k))
    (momentum : ∑ k ∈ T, Real.tan (μ' k) • w' k = ∑ k ∈ S, Real.tan (μ k) • (c + H • (p + s k))) : c' + H' • p = c + H • p := by
  refine Flow.parts_at T pos law around' ?_
  have : ∀ k ∈ S, Real.tan (μ k) • (c + H • (p + s k)) = Real.tan (μ k) • (c + H • p) + H • (Real.tan (μ k) • s k) := fun k _ => by module
  rw [momentum, sum_congr rfl this, sum_add_distrib, ← sum_smul, ← smul_sum, around, smul_zero, add_zero, kinds]

/-- **Two parts have less weight than the whole.** -/
theorem parts_push {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < Real.pi / 2) : Real.tan a + Real.tan b < Real.tan (a + b) := by
  have ta := Real.tan_pos_of_pos_of_lt_pi_div_two ha (by linarith)
  have tb := Real.tan_pos_of_pos_of_lt_pi_div_two hb (by linarith)
  have ca := Real.cos_pos_of_mem_Ioo ⟨by linarith, (by linarith : a < Real.pi / 2)⟩
  have cb := Real.cos_pos_of_mem_Ioo ⟨by linarith, (by linarith : b < Real.pi / 2)⟩
  have cs := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
  have sa := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have ss := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) (by linarith)
  have e : Real.tan a + Real.tan b = Real.sin (a + b) / (Real.cos a * Real.cos b) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_add]; field_simp
  rw [e, Real.tan_eq_sin_div_cos]
  refine div_lt_div_of_pos_left ss cs ?_
  rw [Real.cos_add]; nlinarith [mul_pos sa sb]

/-- **The most that all such events can give.** The rest phases `μ' k` of the parts add up to `μ`. -/
theorem push_bound {κ : Type*} (T : Finset κ) {μ' : κ → ℝ} {μ H H' : ℝ} (h0 : 0 < μ) (h1 : μ < Real.pi / 2) (hH : 0 ≤ H) (pos : ∀ k ∈ T, 0 < μ' k) (sum : ∑ k ∈ T, μ' k = μ)
    (rate : (∑ k ∈ T, Real.tan (μ' k)) * H' = Real.tan μ * H) : H' ≤ Real.tan μ / μ * H := by
  have le : μ ≤ ∑ k ∈ T, Real.tan (μ' k) := by
    rw [← sum]
    refine sum_le_sum fun k hk => (Real.lt_tan (pos k hk) ?_).le
    exact (single_le_sum (fun i hi => (pos i hi).le) hk).trans_lt (sum ▸ h1)
  have t := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have g : 0 < ∑ k ∈ T, Real.tan (μ' k) := h0.trans_le le
  have e : H' = Real.tan μ * H / ∑ k ∈ T, Real.tan (μ' k) := by rw [eq_div_iff g.ne', mul_comm]; exact rate
  rw [e, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) h0 le

/-- **The gain comes once.** `w n` is the total weight and `H n` the rate, and the momentum is kept. The weight is never less than the kept phase `Φ`. -/
theorem only_once {w H : ℕ → ℝ} {Φ : ℝ} (hΦ : 0 < Φ) (h0 : 0 ≤ w 0 * H 0) (kept : ∀ n, w n * H n = w 0 * H 0) (least : ∀ n, Φ ≤ w n) (n : ℕ) : H n ≤ w 0 / Φ * H 0 := by
  have p : 0 < w n := hΦ.trans_le (least n)
  have e : H n = w 0 * H 0 / w n := by rw [eq_div_iff p.ne', mul_comm]; exact kept n
  rw [e, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left h0 hΦ (least n)

/-- **Few records.** Each has a phase `ω k` of at least its rest phase, and that is at least `μ₀`. -/
theorem few_records {κ : Type*} (T : Finset κ) {ω μ : κ → ℝ} {μ₀ Φ : ℝ} (h0 : 0 < μ₀) (rest : ∀ k ∈ T, μ₀ ≤ μ k) (rises : ∀ k ∈ T, μ k ≤ ω k) (kept : ∑ k ∈ T, ω k = Φ) : (T.card : ℝ) ≤ Φ / μ₀ := by
  rw [le_div_iff₀ h0, ← kept, ← nsmul_eq_mul]
  exact card_nsmul_le_sum T ω μ₀ fun k hk => (rest k hk).trans (rises k hk)

/-- **The weight of a record of many lines is at least its rest phase.** -/
theorem lines_least {κ : Type*} (T : Finset κ) {μ : κ → ℝ} (h0 : ∀ k ∈ T, 0 ≤ μ k) (h1 : ∀ k ∈ T, μ k < Real.pi / 2) : ∑ k ∈ T, μ k ≤ ∑ k ∈ T, Real.tan (μ k) :=
  sum_le_sum fun k hk => Real.le_tan (h0 k hk) (h1 k hk)

/-- **Spread over many lines, the weight is the rest phase.** -/
theorem many_lines (μ : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * Real.tan (μ / n)) atTop (𝓝 μ) := by
  have d : HasDerivAt (fun x => Real.tan (μ * x)) μ 0 := by
    have := (Real.hasDerivAt_tan (x := μ * 0) (by simp)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul μ)
    simpa [Function.comp_def] using this
  have t := d.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine t.congr fun n => ?_
  simp [div_eq_mul_inv]

end E8Transitions.KeptStep
