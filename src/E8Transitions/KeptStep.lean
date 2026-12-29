import E8Transitions.TickCount
import E8Substrate.OccupancyCost
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Mul

/-!
# What does an event keep?

**What a rule keeps that is the same at each place and each tick.** Move all by one hop, or wait one tick. This gives a state the phase of its total momentum, or of its total phase for each tick. A rule that does not see the move can join only states with the same number, up to whole turns.
* `kept_turn`: so **the total momentum and the total phase are kept, up to whole turns.** This holds for births, meetings and steps of any kind, with any number of parts.
* `kept_small`: if the change is less than one turn, it is zero. For slow records of small phase this is so.

**Does the pattern of a refresh spoil this?** A refresh has `43` ticks, and a rule may read which one it is.
* The place in the refresh is a part of the state (`E8Action.ClockRing.clockReading`). `with_clock`: a rule that reads it is one fixed rule for the state and the clock together.
* The momentum does not see it: nodes that started together have the same place in the refresh, wherever they are (`TickCount.ticks`). So `kept_turn` holds for the momentum with no change.
* The phase is weaker. `kept_slot`: a rule that repeats after `m` ticks keeps the phase for each tick up to whole parts `2π/m`, and not up to whole turns. For `m = 43` this part is `2π` events (`slot_events`). `kept_light`: **if the change is less than `6` events, the phase is kept.** So for electrons and for light the pattern does nothing.
* The laws of light (`TickLight`) and matter (`ForwardStep`) do not read the clock. For them `kept_turn` holds as it is.

An event of heavy records that reads the clock could give `2π` events of phase to the clock or take them from it. **A step with a kept bill has no such event.** `no_slot`: the common tick moves the place in the refresh by one. A bill that is kept does not change with this tick, so it is the same bill at each place of the refresh, and reads none of them. The silent step of `RootHop` is of this kind. Then the phase is kept in full, for heavy records too (`E8Action.OnePulse.no_whole_turn`).

**A new record is paid with phase.** `few_records`: the phase of a wave of matter is at least its rest phase (`ForwardStep.pair_rises`). So if the total phase `Φ` is kept and each record has a rest phase of `μ₀` or more, there are at most `Φ / μ₀` records at any time. **Births of matter end**, and the parents pay for them. Waves with no rest phase are not bounded by this.

**Premises:** the rule of an event is the same at each place. It is the same at each tick (which follows for a step with a kept bill, `no_slot`), or it reads the clock and its records are light. That an event does not change a total by a whole turn is `kept_small` for small phases only. For a node that is a single tick and not a record, a rule can still be the same everywhere and change its steps (`Reproduction.more_nodes_obey`).
-/

noncomputable section
open Filter Topology Finset
namespace E8Transitions.KeptStep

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

/-- **Few records.** Each has a phase `ω k` of at least its rest phase, and that is at least `μ₀`. -/
theorem few_records {κ : Type*} (T : Finset κ) {ω μ : κ → ℝ} {μ₀ Φ : ℝ} (h0 : 0 < μ₀) (rest : ∀ k ∈ T, μ₀ ≤ μ k) (rises : ∀ k ∈ T, μ k ≤ ω k) (kept : ∑ k ∈ T, ω k = Φ) : (T.card : ℝ) ≤ Φ / μ₀ := by
  rw [le_div_iff₀ h0, ← kept, ← nsmul_eq_mul]
  exact card_nsmul_le_sum T ω μ₀ fun k hk => (rest k hk).trans (rises k hk)

end E8Transitions.KeptStep
