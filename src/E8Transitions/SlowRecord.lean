import E8Transitions.Observer
import E8Transitions.OwnTurn

/-!
# A record that is slow as a whole

A settled tick moves at `√3/2` of a hop for each tick, or one hop, or not at all in space (`Observer.no_slow_pair`). So a slow thing is not one node. It is a group of
nodes that stays together. Each node is fast, and the group drifts at the **mean** of the steps.

**The rule: pass your step on.** The nodes are in a ring. At each tick each node moves by the step that it holds, and then takes the step of the next node.
* `hand_over`: one node takes the step of another with three events of the two steps themselves, if their overlap is one. If the steps are equal there is nothing to do.
* `held`, `sum_kept`: this is the same as each node going through one list of steps, from its own start in the list. The sum of the steps of the ring is kept.

**It stays together, for ever and for each size.** `neighbours`: after any number of ticks, two neighbours differ by one difference of two steps of the list. Nothing adds up.
`together`: so all distances in the ring have a bound that does not change with time.

**It drifts at the mean.** `one_turn`: after one turn of the ring each node has moved by the sum of the list. `apart`: so the offset of two records grows by the same amount at each turn.

| Record | Needs to reach | Mean speed, hops for each tick |
|---|---|---|
| Four corner ticks (`at_rest`) | `√2` hops | none |
| `4m + 1` corner ticks (`slow_itself`) | `√2` hops | `√3 / 2(4m + 1)` |
| `N` steps, each one corner tick or one axis tick (`slow_pair`) | `√3/2` of a hop | large, but two such records differ by only `√3 / 2N` |

* `slow_as_wanted`: **there are two kept records with a relative speed as small as we want, and no node in them reaches further than one hop.** So small shifts are possible.
* `grain`: two records of `N` steps have the same mean or differ by at least `√3 / 2N`. So a slower drift needs a larger ring.

**What it needs.** `must_reach`: if nodes change their steps only where they are together, a group that stays together has one step in space. So the exchange must act over a distance.
That is a premise here, and so is the ring: who passes to whom is set at the start. No theorem says that E8 makes such rings, only that it admits them.

**A break does not make the sky speed up.** `break_up`: if the internal motion of the records is set free, the sum `K` of the squares goes up, and `slowing` is `−ΔK/K` at that time.
The sign is that of a growth that speeds up. But that is the spread of the pieces. `centre_kept`: the centre of the pieces goes on as the record did, because the sum of the steps is kept.
-/

noncomputable section
open Matrix Finset Filter Topology
namespace E8Transitions.SlowRecord
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space Opening OwnRoute OwnTurn
open Volume (mirror)

/-- **To take a step.** Three events of the two steps. -/
theorem hand_over {p r : V} (hp : pairing p p = 2) (o : pairing p r = 1) : mirror p (mirror r (mirror p p)) = r := by
  have o' : pairing p (p - r) = 1 := by rw [Release.comm, pair_sub, Release.comm r, hp, o]; norm_num
  rw [three_events hp o, mirror_eq, o', one_smul]
  abel

/-- Where node `i` is after `n` ticks. All start at one place. -/
def spot (c : ℕ → V) (n i : ℕ) : V := ∑ k ∈ range n, c (i + k)

/-- **Move by the step you hold, then take the step of the next.** At tick `n` node `i` holds `c (i + n)`. -/
theorem held (c : ℕ → V) (n i : ℕ) : spot c (n + 1) i = spot c n i + c (i + n) ∧ c (i + (n + 1)) = c (i + 1 + n) :=
  ⟨sum_range_succ _ _, congrArg c (by omega)⟩

/-- **Two neighbours differ by one difference of steps.** -/
theorem neighbours (c : ℕ → V) (n i : ℕ) : spot c n i - spot c n (i + 1) = c i - c (i + n) := by
  induction n with
  | zero => simp [spot]
  | succ n h =>
    rw [(held c n i).1, (held c n (i + 1)).1, ← (held c n i).2]
    calc _ = (spot c n i - spot c n (i + 1)) + (c (i + n) - c (i + (n + 1))) := by abel
      _ = _ := by rw [h]; abel

/-- **The ring stays together.** If two steps of the list differ by at most `D`, nodes `k` apart in the ring are never further than `k D`. -/
theorem together (c : ℕ → V) {D : ℝ} (h : ∀ i j, ‖point (c i) - point (c j)‖ ≤ D) (n i k : ℕ) : ‖point (spot c n i) - point (spot c n (i + k))‖ ≤ k * D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : point (spot c n (i + k)) - point (spot c n (i + k + 1)) = point (c (i + k)) - point (c (i + k + n)) := by
      rw [← point_sub, neighbours, point_sub]
    have s := norm_add_le (point (spot c n i) - point (spot c n (i + k))) (point (spot c n (i + k)) - point (spot c n (i + k + 1)))
    rw [sub_add_sub_cancel, e] at s
    have b := h (i + k) (i + k + n)
    push_cast
    rw [← add_assoc]
    linarith

/-- The list goes round: `N` nodes. -/
theorem sum_kept {c : ℕ → V} {N : ℕ} (per : ∀ i, c (i + N) = c i) (n : ℕ) : ∑ i ∈ range N, c (i + n) = ∑ i ∈ range N, c i := by
  induction n with
  | zero => rfl
  | succ n h =>
    have a := sum_range_succ (fun i => c (i + n)) N
    rw [sum_range_succ'] at a
    have e : c (N + n) = c (0 + n) := by rw [add_comm N, per, zero_add]
    rw [e] at a
    rw [← h, ← add_right_cancel a]
    exact sum_congr rfl fun i _ => congrArg c (by omega)

/-- **One turn of the ring moves each node by the sum of the list.** -/
theorem one_turn {c : ℕ → V} {N : ℕ} (per : ∀ i, c (i + N) = c i) (m i : ℕ) : spot c (m * N) i = m • ∑ k ∈ range N, c k := by
  induction m with
  | zero => simp [spot]
  | succ m h =>
    have s : spot c (m * N + N) i = spot c (m * N) i + ∑ k ∈ range N, c (k + (i + m * N)) := by
      rw [spot, sum_range_add]
      exact congrArg _ (sum_congr rfl fun k _ => congrArg c (by omega))
    rw [Nat.succ_mul, s, sum_kept per, h, succ_nsmul]

/-- **Two records part by the same amount at each turn.** -/
theorem apart {c d : ℕ → V} {N : ℕ} (pc : ∀ i, c (i + N) = c i) (pd : ∀ i, d (i + N) = d i) (m i j : ℕ) :
    spot c (m * N) i - spot d (m * N) j = m • (∑ k ∈ range N, c k - ∑ k ∈ range N, d k) := by
  rw [one_turn pc, one_turn pd, nsmul_sub]

/-- **A ring of ticks**: each step is a settled tick, the list goes round, and each node can take the step of the next: it is the same, or the overlap is one. -/
structure Ring (c : ℕ → V) (N : ℕ) : Prop where
  tick : ∀ i, c i ∈ ticks
  round : ∀ i, c (i + N) = c i
  pass : ∀ i, c i = c (i + 1) ∨ pairing (c i) (c (i + 1)) = 1

/-- The mean step in space. -/
def mean (c : ℕ → V) (N : ℕ) : EuclideanSpace ℝ (Fin 3) := (N : ℝ)⁻¹ • point (∑ k ∈ range N, c k)

/-! ### Slow by corners -/

theorem corners_pass : ∀ i j, own i = own j ∨ pairing (own i) (own j) = 1 := by decide +kernel
theorem corners_near : ∀ i j, far (own i - own j) ≤ 8 := by decide +kernel
theorem corners_sum : place (own 0 + own 1 + own 2 + own 3) = 0 := by decide +kernel

/-- `N` steps, the four corners in turn. -/
def corners (N i : ℕ) : V := own (Fin.ofNat 4 (i % N))

theorem corners_ring (N : ℕ) : Ring (corners N) N :=
  ⟨fun _ => own_facts.2.1 _, fun i => by simp [corners], fun _ => corners_pass _ _⟩

theorem corners_reach (N i j : ℕ) : ‖point (corners N i) - point (corners N j)‖ ≤ √2 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← point_sub, point_far]
  have := corners_near (Fin.ofNat 4 (i % N)) (Fin.ofNat 4 (j % N))
  have : (far (corners N i - corners N j) : ℝ) ≤ 8 := by exact_mod_cast this
  linarith

theorem blocks (m : ℕ) : ∑ k ∈ range (4 * m), own (Fin.ofNat 4 k) = m • (own 0 + own 1 + own 2 + own 3) := by
  induction m with
  | zero => simp
  | succ m h =>
    have f (k : ℕ) (j : Fin 4) (e : k % 4 = j) : own (Fin.ofNat 4 k) = own j := congrArg own (Fin.ext e)
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, h, succ_nsmul,
      f (4 * m) 0 (by simp), f (4 * m + 1) 1 (by simp [Nat.add_mod]), f (4 * m + 1 + 1) 2 (by simp [Nat.add_mod]), f (4 * m + 1 + 1 + 1) 3 (by simp [Nat.add_mod])]
    abel

/-- **Four corners stay where they are.** After each four ticks every node is at its place again, and neighbours are never further than `√2` hops. -/
theorem at_rest (m i : ℕ) : place (spot (corners 4) (m * 4) i) = 0 := by
  have b := blocks 1
  have s : ∑ k ∈ range 4, corners 4 k = own 0 + own 1 + own 2 + own 3 := by
    rw [one_smul] at b
    rw [← b]
    exact sum_congr rfl fun k hk => by rw [corners, Nat.mod_eq_of_lt (mem_range.1 hk)]
  rw [one_turn (corners_ring 4).round, s, place_nsmul, corners_sum, smul_zero]

/-- **One corner more, and it drifts slowly.** `4m + 1` nodes: the mean step is one corner shared among all. -/
theorem slow_itself (m : ℕ) : ‖mean (corners (4 * m + 1)) (4 * m + 1)‖ = √3 / 2 / (4 * m + 1) := by
  have s : ∑ k ∈ range (4 * m + 1), corners (4 * m + 1) k = m • (own 0 + own 1 + own 2 + own 3) + own 0 := by
    rw [sum_congr rfl fun k hk => by rw [corners, Nat.mod_eq_of_lt (mem_range.1 hk)], sum_range_succ, blocks]
    exact congrArg _ (congrArg own (Fin.ext (by simp)))
  have p : far (m • (own 0 + own 1 + own 2 + own 3) + own 0) = 3 := by
    have : place (m • (own 0 + own 1 + own 2 + own 3) + own 0) = place (own 0) := by rw [place_add, place_nsmul, corners_sum, smul_zero, zero_add]
    rw [← own_facts.2.2.2 0, far, far, this]
  have n : ‖point (m • (own 0 + own 1 + own 2 + own 3) + own 0)‖ = √3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), point_far, p, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity), div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [mean, s, norm_smul, n, norm_inv, Real.norm_of_nonneg (by positivity)]
  push_cast
  field_simp

/-! ### Slow beside each other, inside one hop -/

/-- An axis tick beside the first corner. -/
def beside : V := ![0, -1, -1, -2, -2, -2, -2, -1]

theorem beside_facts : beside ∈ ticks ∧ far beside = 4 ∧ pairing (own 0) beside = 1 ∧ pairing beside (own 0) = 1 ∧ far (own 0 - beside) = 3 ∧ far (beside - own 0) = 3 := by decide +kernel

/-- `N` steps: `k` corner ticks, and then axis ticks. -/
def two (N k i : ℕ) : V := if i % N < k then own 0 else beside

theorem two_ring (N k : ℕ) : Ring (two N k) N := by
  obtain ⟨a, -, b, c, -⟩ := beside_facts
  refine ⟨fun i => ?_, fun i => by simp [two], fun i => ?_⟩
  · unfold two; split
    exacts [own_facts.2.1 0, a]
  · unfold two; split <;> split
    exacts [.inl rfl, .inr b, .inr c, .inl rfl]

/-- **No node reaches further than one hop.** -/
theorem two_reach (N k i j : ℕ) : ‖point (two N k i) - point (two N k j)‖ ≤ √3 / 2 := by
  obtain ⟨-, -, -, -, d, e⟩ := beside_facts
  have g (a : V) (h : far a = 3) : ‖point a‖ ≤ √3 / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [point_far, h, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold two
  split <;> split
  · simp; positivity
  · rw [← point_sub]; exact g _ d
  · rw [← point_sub]; exact g _ e
  · simp; positivity

theorem two_sum {N k : ℕ} (h : k ≤ N) : ∑ i ∈ range N, two N k i = k • own 0 + (N - k) • beside := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, Nat.add_sub_cancel_left]
  congr 1
  · rw [sum_congr rfl fun i hi => ?_, sum_const, card_range]
    have := mem_range.1 hi
    rw [two, Nat.mod_eq_of_lt (by omega), ite_eq_left_iff]
    exact fun n => absurd this n
  · rw [sum_congr rfl fun i hi => ?_, sum_const, card_range]
    have := mem_range.1 hi
    rw [two, Nat.mod_eq_of_lt (by omega), ite_eq_right_iff]
    exact fun n => absurd n (by omega)

/-- **Two such records part slowly**: one step in `N` is not the same. -/
theorem slow_pair {N k : ℕ} (h : k + 1 ≤ N) : ‖mean (two N (k + 1)) N - mean (two N k) N‖ = √3 / 2 / N := by
  obtain ⟨-, -, -, -, d, -⟩ := beside_facts
  have e : (k + 1) • own 0 + (N - (k + 1)) • beside - (k • own 0 + (N - k) • beside) = own 0 - beside := by
    rw [show N - k = N - (k + 1) + 1 by omega, succ_nsmul, succ_nsmul]
    abel
  have n : ‖point (own 0 - beside)‖ = √3 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), point_far, d, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity), div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [mean, mean, ← smul_sub, ← point_sub, two_sum h, two_sum (by omega), e, norm_smul, n, norm_inv, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **As slow as we want, inside one hop.** -/
theorem slow_as_wanted {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (c d : ℕ → V), Ring c N ∧ Ring d N ∧
    (∀ n i, ‖point (spot c n i) - point (spot c n (i + 1))‖ ≤ 1 ∧ ‖point (spot d n i) - point (spot d n (i + 1))‖ ≤ 1) ∧
    0 < ‖mean c N - mean d N‖ ∧ ‖mean c N - mean d N‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (√3 / 2 / ε)
  have p : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : 0 + 1 ≤ N := by exact_mod_cast p
  have s : √3 / 2 ≤ 1 := by rw [div_le_one two_pos]; exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
  have near (k n i : ℕ) : ‖point (spot (two N k) n i) - point (spot (two N k) n (i + 1))‖ ≤ 1 := by
    simpa using (together _ (two_reach N k) n i 1).trans (by simpa using s)
  refine ⟨N, two N (0 + 1), two N 0, two_ring _ _, two_ring _ _, fun n i => ⟨near _ n i, near _ n i⟩, ?_⟩
  rw [slow_pair hN']
  exact ⟨by positivity, by rw [div_lt_iff₀ p]; rwa [div_lt_iff₀ hε, mul_comm] at hN⟩

/-- **The grain of speed.** Two places that differ are at least `√3/2` of a hop apart. So records of `N` steps have the same mean step, or differ by `√3/2N` or more. -/
theorem grain (d : V) : place d = 0 ∨ 3 ≤ far d := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (space_points (place d)).1 ⟨d, rfl⟩
  by_cases z : 2 ∣ place d 0
  · obtain ⟨q, hq⟩ := z
    by_cases h : place d = 0
    · exact .inl h
    · right
      have e1 : place d 1 = 2 * (q - a) := by omega
      have e2 : place d 2 = 2 * (q - b) := by omega
      have : ¬(q = 0 ∧ q - a = 0 ∧ q - b = 0) := fun ⟨x, y, w⟩ => h (by ext i; fin_cases i <;> simp [hq, e1, e2, x] <;> omega)
      rw [far, hq, e1, e2]
      have sq (x : ℤ) (h : x ≠ 0) : 1 ≤ x ^ 2 := by have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; omega
      rcases not_and_or.1 this with g | g
      · nlinarith [sq _ g, sq_nonneg (q - a), sq_nonneg (q - b)]
      · rcases not_and_or.1 g with g | g
        · nlinarith [sq _ g, sq_nonneg q, sq_nonneg (q - b)]
        · nlinarith [sq _ g, sq_nonneg q, sq_nonneg (q - a)]
  · right
    have sq (x : ℤ) (h : x ≠ 0) : 1 ≤ x ^ 2 := by have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; omega
    have h0 := sq (place d 0) (by omega)
    have h1 := sq (place d 1) (by omega)
    have h2 := sq (place d 2) (by omega)
    unfold far
    omega

/-! ### What it needs -/

/-- **An exchange over a distance is needed.** If the nodes change their settled ticks only where they are together, and the group stays inside a bound, all steps are one step in space. -/
theorem must_reach {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℕ → ι → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ι → V) (hr : ∀ n i, r n i ∈ ticks)
    (move : ∀ n i, x (n + 1) i = x n i + point (r n i))
    (meet : ∀ n p, ∑ i ∈ univ.filter (fun i => x (n + 1) i = p), r n i = ∑ i ∈ univ.filter (fun i => x (n + 1) i = p), r (n + 1) i)
    {B : ℝ} (stays : ∀ n, Spread.size (x n) ≤ B) (i j : ι) : place (r 0 i) = place (r 0 j) := by
  by_contra ne
  obtain ⟨n, hn⟩ := ((Spread.ticks_spread x r hr move meet ne).1.eventually_gt_atTop B).exists
  exact absurd (stays n) (not_le.2 hn)

/-! ### When records break -/

/-- **A break looks like speeding up.** Records left one place `T` ticks ago, with `K` as the sum of the squares. Then the sum goes up by `ΔK`. -/
theorem break_up {K T : ℝ} (hK : 0 < K) (hT : 0 < T) (ΔK : ℝ) : Observer.slowing (Quadratic.len (T ^ 2 * K) (T * K) (K + ΔK)) 0 = -(ΔK / K) := by
  rw [Observer.slowing_general (by simp only [Quadratic.quad]; ring_nf; positivity)]
  field_simp
  ring

/-- **The centre goes on.** Pieces that share the step of the record keep the sum of the places on the line of the record. -/
theorem centre_kept {ι : Type*} [Fintype ι] (x : V) (s : ι → V) (n : ℕ) : ∑ i, (x + n • s i) = Fintype.card ι • x + n • ∑ i, s i := by
  rw [sum_add_distrib, sum_const, card_univ, smul_sum]

end E8Transitions.SlowRecord
