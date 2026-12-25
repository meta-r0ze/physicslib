import E8Transitions.Seed
import E8Transitions.Relative
import PersistenceMechanics.Distinguishability

/-!
# A world that does not grow

**Does a system that persists need a difference in space? No.**

**What has no relative rate in space.** `hidden_iff`, `still_iff`: the ticks of all nodes are one tick, up to the clock vector `cu`. So each node has one free bit, its label.
* `label`: `cu` costs one minimum. It shows in the sector key and not in space, in the tick count or in the clock reading.
* `still_keeps`: each difference stays what it was at the start, up to a multiple of `cu`. The multiple is at most the number of ticks. So any difference in E8 can be kept: internal states, sector keys, offsets in space.

| System with no relative step in space | Does it last? | Theorem |
| --- | --- | --- |
| All nodes in step, read by their differences | No, as a closed world. The state is the same at each tick, so it is static (`PersistenceMechanics.CausalityReadings`) | `in_step_fails` |
| Two nodes that keep different labels | Yes, if its region may grow. It grows in E8 and not in space | `Space.hidden_growth` |
| Two nodes that exchange their labels at each tick | Yes, in a region of two states. Nothing grows | `still_world`, `still_persists` |
| One record at its site, held to a reference | Yes, with all six pillars | `E8Action.Execution.RestProtocol.restRecord_six_pillars` |

`still_world` keeps each rule of `Spread`: each node takes a forward tick at each tick, and the sum is kept at each place. The nodes are at one place for ever. **So PM and the known rules for meetings permit a world that does not expand.** The exchange is one outcome that the rule allows. That it happens is not derived. `restRecord` is an execution with its own premises (SCOPE), and this module does not join the two.

**The weakest start for lasting growth.** `lasting_iff`: the collection grows for ever exactly if two nodes differ in their step in space at the start. This is the condition `K ≠ 0` for `Spread.rate`, which each meeting keeps. So it holds at all ticks or at none.
* It is **permitted**. No requirement forces it, by `still_world`.
* It is **not selected by cost**: `cost_blind`. The least cost of a difference between two ticks is one minimum. The label alone reaches it, and so does a difference in space.
* `still_or_open`: **with no preferred direction it is all or nothing.** The slice reflections take a tick that moves in space to all four corners of the tetrahedron or to all six ends of the axes. So a symmetric start stands still or opens in three dimensions.
-/

noncomputable section
open Matrix Finset Filter Topology
namespace E8Transitions.Still
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment PersistenceMechanics TickCount TickSpeeds Space Spread

/-! ## No relative rate in space -/

theorem hidden_iff : ∀ r ∈ ticks, ∀ s ∈ ticks, place r = place s ↔ (s - r = 0 ∨ s - r = ClockPlane.cu ∨ s - r = -ClockPlane.cu) := by decide +kernel

theorem label : pairing ClockPlane.cu ClockPlane.cu = 2 ∧ place ClockPlane.cu = 0 ∧ pairing ClockPlane.cu count = 0 ∧ clockReading ClockPlane.cu = 0 ∧ glueKey ClockPlane.cu ≠ 0 := by decide +kernel

theorem point_inj {a b : V} : point a = point b ↔ place a = place b := by
  refine ⟨fun h => funext fun i => ?_, fun h => by ext i; simp [point, h]⟩
  have := congrFun (congrArg WithLp.ofLp h) i
  simp only [point] at this
  have : (place a i : ℝ) = place b i := by linarith
  exact_mod_cast this

theorem rate_zero_iff {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] (v : ι → W) : rate v = 0 ↔ ∀ i j, v i = v j := by
  refine ⟨fun h i j => ?_, fun h => sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [h i j, sub_self, norm_zero, zero_pow two_ne_zero]⟩
  have p : 0 ≤ ‖v i - v j‖ ^ 2 := by positivity
  have q := pair_le v i j
  change _ ≤ rate v at q
  rw [h] at q
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))

/-- **No rate in space**: all steps are one tick, up to its label. -/
theorem still_iff {ι : Type*} [Fintype ι] (r : ι → V) (h : ∀ i, r i ∈ ticks) :
    rate (fun i => point (r i)) = 0 ↔ ∀ i j, r j - r i = 0 ∨ r j - r i = ClockPlane.cu ∨ r j - r i = -ClockPlane.cu := by
  rw [rate_zero_iff]
  exact forall_congr' fun i => forall_congr' fun j => point_inj.trans (hidden_iff _ (h i) _ (h j))

/-- **What such a collection keeps.** -/
theorem still_keeps {ι : Type*} [Fintype ι] (x r : ℕ → ι → V) (h : ∀ n i, r n i ∈ ticks) (move : ∀ n i, x (n + 1) i = x n i + r n i) (still : ∀ n, rate (fun i => point (r n i)) = 0) (n : ℕ) (i j : ι) :
    ∃ m : ℤ, |m| ≤ n ∧ x n j - x n i = x 0 j - x 0 i + m • ClockPlane.cu := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, e⟩ := ih
    have key (k : ℤ) (hk : |k| ≤ 1) (d : r n j - r n i = k • ClockPlane.cu) : ∃ m : ℤ, |m| ≤ (n + 1 : ℕ) ∧ x (n + 1) j - x (n + 1) i = x 0 j - x 0 i + m • ClockPlane.cu := by
      refine ⟨m + k, (abs_add_le _ _).trans (by push_cast; linarith), ?_⟩
      rw [move, move, add_sub_add_comm, e, d, add_smul, add_assoc]
    rcases (still_iff _ (h n)).1 (still n) i j with d | d | d
    · exact key 0 (by simp) (by simpa using d)
    · exact key 1 (by simp) (by simpa using d)
    · exact key (-1) (by simp) (by simpa using d)

/-! ## The examples -/

/-- **In step there is nothing to tell one tick from the next.** -/
theorem in_step_fails (r d : V) (inside : V → Prop) {b : V} (hb : inside b) (ne : b ≠ d) : ¬ Distinguishability.Persists inside (Relative.pair r r).step d :=
  fun h => h b hb ne .causality _ .start (Relative.together r d)

/-- The two ticks that stand still in space, in turn. -/
def turnStep (n : ℕ) : Fin 2 → V := if Even n then ![RestTicks.stillTick, RestTicks.stillTick - ClockPlane.cu] else ![RestTicks.stillTick - ClockPlane.cu, RestTicks.stillTick]

def turnPlace (n : ℕ) : Fin 2 → V := fun i => ∑ k ∈ range n, turnStep k i

/-- **A world that keeps all the rules and does not grow.** Two nodes at one place exchange their labels. Their difference is `0` and `cu` in turn. -/
theorem still_world : (∀ n i, turnStep n i ∈ ticks) ∧ (∀ n i, turnPlace (n + 1) i = turnPlace n i + turnStep n i) ∧ (∀ n, ∑ i, turnStep (n + 1) i = ∑ i, turnStep n i) ∧
    (∀ n, point (turnPlace n 0) = point (turnPlace n 1)) ∧ ∀ n, turnPlace n 0 - turnPlace n 1 = if Even n then 0 else ClockPlane.cu := by
  have a : RestTicks.stillTick ∈ ticks ∧ RestTicks.stillTick - ClockPlane.cu ∈ ticks := by decide +kernel
  have move (n : ℕ) (i : Fin 2) : turnPlace (n + 1) i = turnPlace n i + turnStep n i := sum_range_succ _ _
  have d (n : ℕ) : turnPlace n 0 - turnPlace n 1 = if Even n then 0 else ClockPlane.cu := by
    induction n with
    | zero => simp [turnPlace]
    | succ n ih =>
      rw [move, move, add_sub_add_comm, ih]
      by_cases e : Even n
      · simp [turnStep, e, Nat.even_add_one]
      · simp [turnStep, e, Nat.even_add_one]
  refine ⟨fun n i => ?_, move, fun n => ?_, fun n => ?_, d⟩
  · by_cases e : Even n <;> fin_cases i <;> simp [turnStep, e, a]
  · by_cases e : Even n <;> simp [turnStep, e, Nat.even_add_one, Fin.sum_univ_two, add_comm]
  · rw [point_inj, ← sub_eq_zero, ← place_sub, d]
    by_cases e : Even n
    · rw [ite_eq_left e]; exact (by decide +kernel : place 0 = 0)
    · rw [ite_eq_right e]; exact label.2.1

/-- **It persists** in a region of two states, so it has the six roles (`Distinguishability.persists_iff_six`). The bit tells who takes which label. In `still_world` the difference tells two ticks apart by itself. -/
theorem still_persists (u : V) (x : V × Bool) : Distinguishability.Persists (fun y => y = x ∨ y = (swing u).step x) (swing u).step x := by
  have ret (y : V × Bool) := (swing_returns u y).1
  have move (y : V × Bool) : (swing u).step y ≠ y := fun e => by
    have := congrArg Prod.snd e
    simp [swing] at this
  intro b hb ne c y hy
  obtain ⟨t, rfl⟩ := (Distinguishability.reached_iff _ _ _ _).1 hy
  cases c
  · change _ ∨ _
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih ((Distinguishability.reached_iff _ _ _ _).2 ⟨t, rfl⟩) with e | e
      · exact Or.inr (congrArg (swing u).step e)
      · left; change (swing u).step ((swing u).step^[t] x) = x; rw [show (swing u).step^[t] x = _ from e, ret]
  · exact fun e => ne ((swing u).conservation.iterate t e).symm
  · exact move _

/-! ## The weakest start -/

/-- **Lasting growth in space needs one relative step in space, and no more.** -/
theorem lasting_iff {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {x v : ℕ → ι → W} (h : History x v) : Tendsto (fun n => size (x n)) atTop atTop ↔ ∃ i j, v 0 i ≠ v 0 j := by
  constructor
  · intro t
    by_contra c
    push Not at c
    have k : ∀ n, size (x n) = size (x 0) := fun n => by
      rw [(spread_law h n).1, (rate_zero_iff _).2 c]
      have z : trend (x 0) (v 0) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [c i j, sub_self, inner_zero_right]
      rw [z]; ring
    simp only [k] at t
    exact not_tendsto_const_atTop _ _ t
  · rintro ⟨i, j, ne⟩
    refine not_bounded h (lt_of_le_of_ne (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) fun e => ne ((rate_zero_iff _).1 e.symm i j))

/-- **Cost does not choose between the label and space.** -/
theorem cost_blind : (∀ r ∈ ticks, ∀ s ∈ ticks, r ≠ s → 2 ≤ pairing (s - r) (s - r)) ∧ (∃ r ∈ ticks, ∃ s ∈ ticks, pairing (s - r) (s - r) = 2 ∧ far (s - r) = 0) ∧
    ∃ r ∈ ticks, ∃ s ∈ ticks, pairing (s - r) (s - r) = 2 ∧ far (s - r) = 3 := by decide +kernel

/-- **With no preferred direction: still, or open in three dimensions.** -/
theorem still_or_open : ∀ r ∈ ticks, place r = 0 ∨ (∀ k, ∃ a ∈ sliceRoots, ∃ b ∈ sliceRoots, place (Volume.mirror b (Volume.mirror a r)) = Seed.corner k) ∨
    ∀ s ∈ RestTicks.spacetimeTicks, ∃ a ∈ sliceRoots, ∃ b ∈ sliceRoots, place (Volume.mirror b (Volume.mirror a r)) = place s := by decide +kernel

end E8Transitions.Still
