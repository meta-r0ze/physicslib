import E8Transitions.Relative
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# What grows in three directions

The cost of a difference is its norm in E8. The distance in space is another quantity.

**The readout.** The twelve slice roots of the clock-aligned D₄ span three directions. `axis` gives three at right angles: each is the
difference of two opposite ticks (`axis_ticks`).
* `place`: twice the three coordinates of a difference, in hops. `far` is the sum of their squares, so a distance of one hop has `far = 4`.
* `slice_metric`: the squares of the twelve overlaps with the slice roots add up to `2 · far`. So `far` prefers no slice root.
* `invisible_iff`: a difference is invisible in space exactly if no slice root overlaps it. `clock_invisible`: both clock vectors, the tick
  count and the internal D₄ are invisible.
* `space_points`: the places are the points whose three numbers are all even or all odd. So space has three dimensions.
* `far_le`: the distance in space is never more than the distance in E8.

**Two ticks can part in E8 and stay together in space.** `hidden_pair`: ticks look the same in space exactly if they are the same up to the clock
vector `cu`. `hidden_growth`: two such nodes part without bound in E8, and their distance in space is always zero.

**Meetings.** `charge`: one address `hop` overlaps each tick by exactly the square of its step in space.
  `StepCharge` says what it counts: ticks of three kinds.
* `rate_kept`: so if two ticks go in and two ticks come out with the same sum, the nodes part in space as fast as before.
* `rate_can_change`: this fails for other forward messages of the least cost.
* `swing_returns`: a kept rate does not mean a growing distance. Two nodes that exchange steps at every tick stay near each other. This is
  reversible and obeys PM's three requirements.
* `contact_once`: if nodes that met at one place then keep their steps, they never meet there again.

**The speed limit.** `one_hop`: a forward message of the least cost moves at most one hop.
* `reach`: after `n` such steps a node is at most `n` hops from its start, whatever turns it takes and whatever it meets.
* `spread`: so any two nodes are at most `D + 2n` hops apart. `spread_reached`: two opposite ticks reach `2n`.
* `no_faster`: a finite collection never spreads faster than in proportion to time for good.
* `jump`: but the rate itself can go from nothing to the most in one tick. The bound is on the distance and on the rate, not on the change
  of the rate.
* `tickless_faster`: messages that take no tick are outside the bound.
-/

noncomputable section
open Matrix Filter
namespace E8Transitions.Space
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Substrate.Splitting E8Action.ClockRing E8Action.ClockAlignment
  PersistenceMechanics TickCount TickRecord

/-! ## The readout -/

/-- Three directions in space, at right angles. Each is two hops long. -/
def axis : Fin 3 → V := ![![2, 3, 4, 6, 5, 4, 4, 2], ![2, 3, 4, 6, 5, 4, 2, 2], ![2, 3, 4, 6, 5, 4, 2, 0]]

/-- Twice the coordinates in hops. -/
def place (d : V) : Fin 3 → ℤ := fun i => pairing d (axis i)

/-- Four times the square of the distance in hops. -/
def far (d : V) : ℤ := place d 0 ^ 2 + place d 1 ^ 2 + place d 2 ^ 2

theorem axis_right : ∀ i j, pairing (axis i) (axis j) = if i = j then 4 else 0 := by decide +kernel

theorem axis_ticks : ∀ i, ∃ r ∈ RestTicks.spacetimeTicks, ∃ s ∈ RestTicks.spacetimeTicks, r + s = RestTicks.rest ∧ r - s = axis i := by
  decide +kernel

theorem place_add (a b : V) : place (a + b) = place a + place b := funext fun _ => pair_add_left _ _ _

theorem place_neg (a : V) : place (-a) = -place a := funext fun _ => pair_neg_left _ _

theorem place_sub (a b : V) : place (a - b) = place a - place b := by rw [sub_eq_add_neg, place_add, place_neg, sub_eq_add_neg]

theorem place_nsmul (n : ℕ) (a : V) : place (n • a) = (n : ℤ) • place a := by
  funext i
  change B Lattices.gram (n • a) _ = n * B Lattices.gram a _
  rw [← natCast_zsmul, B_smul_left]

theorem slice_list : sliceRoots.Perm [![-2, -3, -4, -6, -5, -4, -3, -2], ![-2, -3, -4, -6, -5, -4, -3, -1], ![-2, -3, -4, -6, -5, -4, -2, -1],
    ![0, 0, 0, 0, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![2, 3, 4, 6, 5, 4, 2, 1], ![2, 3, 4, 6, 5, 4, 3, 1],
    ![2, 3, 4, 6, 5, 4, 3, 2]] := by decide +kernel

/-- **No slice root is preferred.** -/
theorem slice_metric (d : V) : (sliceRoots.map fun s => pairing d s ^ 2).sum = 2 * far d := by
  rw [(slice_list.map _).sum_eq]
  simp [far, place, axis, pairing, Lattices.gram, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem far_nonneg (d : V) : 0 ≤ far d := by unfold far; positivity

theorem far_zero (d : V) : far d = 0 ↔ place d = 0 := by
  constructor
  · intro h
    unfold far at h
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (place d 0), sq_nonneg (place d 1), sq_nonneg (place d 2)]
  · intro h; simp [far, h]

/-- **What space cannot see.** -/
theorem invisible_iff (d : V) : place d = 0 ↔ ∀ s ∈ sliceRoots, pairing d s = 0 := by
  rw [← far_zero]
  have m := slice_metric d
  constructor
  · intro h s hs
    rw [h, mul_zero] at m
    have := List.single_le_sum (l := sliceRoots.map fun s => pairing d s ^ 2)
      (fun x hx => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx; positivity) _ (List.mem_map_of_mem hs)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (this.trans m.le) (sq_nonneg _))
  · intro h
    have : (sliceRoots.map fun s => pairing d s ^ 2).sum = 0 :=
      List.sum_eq_zero fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; rw [h t ht]; rfl
    omega

/-- **Clock, tick count and the internal D₄ are invisible in space.** -/
theorem clock_invisible : place ClockPlane.cu = 0 ∧ place ClockPlane.cv = 0 ∧ place RestTicks.rest = 0 ∧
    ∀ r ∈ internalRoots, place r = 0 := by decide +kernel

/-- **The points of space.** -/
theorem space_points (p : Fin 3 → ℤ) : (∃ d, place d = p) ↔ (2 ∣ p 0 - p 1 ∧ 2 ∣ p 0 - p 2) := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨⟨pairing d ![0, 0, 0, 0, 0, 0, 1, 0], ?_⟩, ⟨pairing d ![0, 0, 0, 0, 0, 0, 1, 1], ?_⟩⟩ <;>
      simp [place, axis, pairing, Lattices.gram, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h1 : ∀ i, B Lattices.gram ![2, 3, 4, 6, 5, 3, 2, 1] (axis i) = (![1, 1, 1] : Fin 3 → ℤ) i := by decide +kernel
    have h2 : ∀ i, B Lattices.gram ![2, 2, 3, 4, 3, 2, 1, 1] (axis i) = (![0, 2, 0] : Fin 3 → ℤ) i := by decide +kernel
    have h3 : ∀ i, B Lattices.gram ![2, 2, 3, 4, 3, 2, 1, 0] (axis i) = (![0, 0, 2] : Fin 3 → ℤ) i := by decide +kernel
    refine ⟨p 0 • ![2, 3, 4, 6, 5, 3, 2, 1] + (-a) • ![2, 2, 3, 4, 3, 2, 1, 1] + (-b) • ![2, 2, 3, 4, 3, 2, 1, 0], funext fun i => ?_⟩
    change B Lattices.gram _ (axis i) = _
    rw [B_add_left, B_add_left, B_smul_left, B_smul_left, B_smul_left, h1, h2, h3]
    fin_cases i <;> simp <;> omega

/-- **Space shows no more than E8 has.** -/
theorem far_le (d : V) : far d ≤ 4 * pairing d d := by
  have h := Q_nonneg hyp_gram ((4 : ℤ) • d - (place d 0 • axis 0 + place d 1 • axis 1 + place d 2 • axis 2))
  have o (i j) : B Lattices.gram (axis i) (axis j) = if i = j then 4 else 0 := axis_right i j
  have p (i) : B Lattices.gram d (axis i) = place d i := rfl
  simp only [Q_sub hyp_gram, B_add_left, B_add_right, B_smul_left, B_smul_right, o, p] at h
  simp at h
  change 0 ≤ 4 * (4 * pairing d d) - _ + _ at h
  unfold far
  nlinarith

/-! ## Parting in E8 but not in space -/

/-- **Ticks that look the same in space** differ by nothing or by the clock vector `cu`. -/
theorem hidden_pair : ∀ r ∈ rootList, clockReading r = 1 → ∀ s ∈ rootList, clockReading s = 1 →
    (place r = place s ↔ r = s ∨ r = s + ClockPlane.cu ∨ s = r + ClockPlane.cu) := by decide +kernel

/-- **Growth without bound that space does not see.** -/
theorem hidden_growth : ∃ r s : V, Tick r ∧ Tick s ∧ r ≠ s ∧ (∀ n : ℕ, far (n • (s - r)) = 0) ∧
    Tendsto (fun n => (Relative.pair r s).cost ((Relative.pair r s).step^[n] 0)) atTop atTop := by
  have w : ∃ r ∈ rootList, clockReading r = 1 ∧ ∃ s ∈ rootList, clockReading s = 1 ∧ r ≠ s ∧ place (s - r) = 0 := by decide +kernel
  obtain ⟨r, r1, r2, s, s1, s2, ne, h⟩ := w
  exact ⟨r, s, ⟨r1, r2⟩, ⟨s1, s2⟩, ne, fun n => (far_zero _).2 (by rw [place_nsmul, h, smul_zero]), Relative.apart ne 0⟩

/-! ## Meetings -/

/-- The address that reads the square of a tick's step in space. -/
def hop : V := ![4, 11, 8, 13, 7, 0, 0, 0]

/-- **The square of the step is a kept quantity.** -/
theorem charge : ∀ r ∈ rootList, clockReading r = 1 → far r = pairing r hop := by decide +kernel

theorem far_sub (a b : V) : far (a - b) = 2 * far a + 2 * far b - far (a + b) := by
  simp only [far, place_sub, place_add, Pi.sub_apply, Pi.add_apply]; ring

/-- **Ticks in, ticks out: the rate in space is kept.** -/
theorem rate_kept {r s c d : V} (hr : Tick r) (hs : Tick s) (hc : Tick c) (hd : Tick d) (sum : c + d = r + s) :
    far (c - d) = far (r - s) := by
  have e : pairing (c + d) hop = pairing (r + s) hop := by rw [sum]
  rw [pair_add_left, pair_add_left, ← charge c hc.1 hc.2, ← charge d hd.1 hd.2, ← charge r hr.1 hr.2, ← charge s hs.1 hs.2] at e
  rw [far_sub, far_sub, sum]; omega

/-- **For other forward messages it is not kept**, though the sum, the costs and the tick counts are. -/
theorem rate_can_change : ∃ r s c d : V, Tick r ∧ Tick s ∧ pairing c c = 2 ∧ pairing d d = 2 ∧
    1 ≤ pairing c count ∧ 1 ≤ pairing d count ∧ c + d = r + s ∧ far (c - d) ≠ far (r - s) := by
  refine ⟨![-1, -1, -1, -2, -2, -2, -2, -1], ![-1, 0, -1, -1, -1, 0, 0, 0], ![-2, -2, -3, -5, -4, -3, -2, -1],
    ![0, 1, 1, 2, 1, 1, 0, 0], ?_⟩
  unfold Tick
  decide +kernel

/-- Two nodes that exchange their steps at every tick. The bit says who takes which. -/
def swing (u : V) : Requirements.PMRequirements (V × Bool) where
  step x := (if x.2 then x.1 + u else x.1 - u, !x.2)
  cost x := (pairing x.1 x.1 : ℝ)
  finiteness c := by
    have h := (Relative.pair 0 0).finiteness c
    exact (h.prod Set.finite_univ).subset fun x hx => ⟨hx, trivial⟩
  conservation := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    cases i <;> cases j <;> simp_all
  causality := by
    rintro ⟨y, b⟩
    cases b
    · exact ⟨(y - u, true), by simp⟩
    · exact ⟨(y + u, false), by simp⟩

/-- **A kept rate with a bounded distance.** The state returns after two ticks. In each tick the two nodes part by `u` or by `-u`. -/
theorem swing_returns (u : V) (x : V × Bool) : (swing u).step ((swing u).step x) = x ∧ far (-u) = far u := by
  refine ⟨?_, by simp [far, place_neg]⟩
  obtain ⟨a, b⟩ := x
  cases b <;> simp [swing]

/-- **Two nodes meet once.** From one place, with steps that differ in space, they are never at one place again. -/
theorem contact_once {r s : V} (ne : place r ≠ place s) {n : ℕ} (hn : n ≠ 0) : far (n • (s - r)) ≠ 0 := by
  rw [Ne, far_zero, place_nsmul, place_sub, smul_eq_zero, sub_eq_zero]
  rintro (h | h)
  · exact hn (by exact_mod_cast h)
  · exact ne h.symm

/-! ## The speed limit -/

/-- The point in space, in hops. -/
def point (d : V) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => (place d i : ℝ) / 2

theorem point_add (a b : V) : point (a + b) = point a + point b := by
  ext i; simp [point, place_add]; ring

theorem point_sub (a b : V) : point (a - b) = point a - point b := by
  ext i; simp [point, place_sub]; ring

theorem point_far (d : V) : ‖point d‖ ^ 2 = far d / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [point, Real.norm_eq_abs, sq_abs, far]
  push_cast; ring

/-- A forward message of the least cost. Every tick is one. -/
def Forward (r : V) : Prop := r ∈ rootList ∧ 1 ≤ pairing r count

theorem tick_forward {r : V} (h : Tick r) : Forward r := ⟨h.1, (forward_one r h.1 h.2).ge⟩

/-- **At most one hop.** -/
theorem one_hop {r : V} (h : Forward r) : ‖point r‖ ≤ 1 := by
  have f : ∀ r ∈ rootList, 1 ≤ pairing r count → far r ≤ 4 := by decide +kernel
  have g : (far r : ℝ) ≤ 4 := by exact_mod_cast f r h.1 h.2
  have := point_far r
  nlinarith [norm_nonneg (point r)]

/-- **Reach.** `x` is any history with one forward step for each tick. -/
theorem reach (x : ℕ → V) (h : ∀ n, Forward (x (n + 1) - x n)) (n : ℕ) : ‖point (x n) - point (x 0)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : point (x (n + 1)) - point (x 0) = point (x (n + 1) - x n) + (point (x n) - point (x 0)) := by rw [point_sub]; abel
    rw [e]
    calc _ ≤ ‖point (x (n + 1) - x n)‖ + ‖point (x n) - point (x 0)‖ := norm_add_le _ _
      _ ≤ 1 + n := add_le_add (one_hop (h n)) ih
      _ = _ := by push_cast; ring

/-- The distance in space, in hops. -/
def dist (a b : V) : ℝ := ‖point a - point b‖

/-- **The rate of parting is at most two hops for each tick.** -/
theorem rate_limit {r s : V} (hr : Forward r) (hs : Forward s) (a b : V) : |dist (a + r) (b + s) - dist a b| ≤ 2 := by
  have e : point (a + r) - point (b + s) - (point a - point b) = point r - point s := by rw [point_add, point_add]; abel
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [e]
  linarith [norm_sub_le (point r) (point s), one_hop hr, one_hop hs]

/-- **Spread.** -/
theorem spread (x y : ℕ → V) (hx : ∀ n, Forward (x (n + 1) - x n)) (hy : ∀ n, Forward (y (n + 1) - y n)) (n : ℕ) :
    dist (x n) (y n) ≤ dist (x 0) (y 0) + 2 * n := by
  have e : point (x n) - point (y n) = (point (x n) - point (x 0)) + (point (x 0) - point (y 0)) - (point (y n) - point (y 0)) := by abel
  unfold dist
  rw [e]
  linarith [norm_sub_le ((point (x n) - point (x 0)) + (point (x 0) - point (y 0))) (point (y n) - point (y 0)),
    norm_add_le (point (x n) - point (x 0)) (point (x 0) - point (y 0)), reach x hx n, reach y hy n]

/-- **The limit is reached** by two opposite ticks. -/
theorem spread_reached : ∃ r s : V, Tick r ∧ Tick s ∧ ∀ n : ℕ, dist (n • r) (n • s) = 2 * n := by
  have w : ∃ r ∈ rootList, clockReading r = 1 ∧ ∃ s ∈ rootList, clockReading s = 1 ∧ r - s = axis 0 := by decide +kernel
  obtain ⟨r, r1, r2, s, s1, s2, h⟩ := w
  refine ⟨r, s, ⟨r1, r2⟩, ⟨s1, s2⟩, fun n => ?_⟩
  have f : far (axis 0) = 16 := by decide +kernel
  have q : ‖point (n • r - n • s)‖ ^ 2 = (2 * n : ℝ) ^ 2 := by
    rw [point_far, ← smul_sub, h]
    have : far (n • axis 0) = n ^ 2 * 16 := by
      rw [← f]; simp only [far, place_nsmul, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; push_cast; ring
  rw [dist, ← point_sub]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 q

/-- **A finite collection never spreads faster than time for good.** -/
theorem no_faster {ι : Type*} [Finite ι] (x : ι → ℕ → V) (h : ∀ i n, Forward (x i (n + 1) - x i n)) :
    ∃ D : ℝ, ∀ i j n, dist (x i n) (x j n) ≤ D + 2 * n := by
  obtain ⟨D, hD⟩ := (Set.finite_range fun p : ι × ι => dist (x p.1 0) (x p.2 0)).bddAbove
  exact ⟨D, fun i j n => (spread _ _ (h i) (h j) n).trans (add_le_add_left (hD ⟨(i, j), rfl⟩) _)⟩

/-- So the distance divided by the time stays bounded. -/
theorem no_faster_ratio (x y : ℕ → V) (hx : ∀ n, Forward (x (n + 1) - x n)) (hy : ∀ n, Forward (y (n + 1) - y n)) :
    ¬ Tendsto (fun n : ℕ => dist (x n) (y n) / n) atTop atTop := by
  intro t
  obtain ⟨n, h1, h2⟩ := ((t.eventually_gt_atTop (dist (x 0) (y 0) + 2)).and (eventually_ge_atTop 1)).exists
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h2
  rw [lt_div_iff₀ (by linarith)] at h1
  have := spread x y hx hy n
  have : 0 ≤ dist (x 0) (y 0) := norm_nonneg _
  nlinarith

/-- **The rate can jump.** Two nodes in step can take opposite ticks at the next tick, which is the greatest rate. -/
theorem jump : ∃ r s : V, Tick r ∧ Tick s ∧ far (r - r) = 0 ∧ far (r - s) = 16 := by
  have w : ∃ r ∈ rootList, clockReading r = 1 ∧ ∃ s ∈ rootList, clockReading s = 1 ∧ far (r - r) = 0 ∧ far (r - s) = 16 := by decide +kernel
  obtain ⟨r, r1, r2, s, s1, s2, h⟩ := w
  exact ⟨r, s, ⟨r1, r2⟩, ⟨s1, s2⟩, h⟩

/-- **Messages that take no tick are not under the limit.** -/
theorem tickless_faster : ∃ d ∈ sliceRoots, pairing d count = 0 ∧ 4 < far d := by decide +kernel

/-- **Nodes that start together and keep their steps** part in space in proportion to their distance. It is `Relative.scaling` read in space. -/
theorem scaling_in_space {ι : Type*} (v : ι → V) (z : V) (n : ℕ) (i j : ι) :
    n * dist (z + (n + 1) • v i) (z + (n + 1) • v j) = (n + 1) * dist (z + n • v i) (z + n • v j) := by
  have p (m : ℕ) (a : V) : point (m • a) = (m : ℝ) • point a := by
    ext k
    have e := congrArg (Int.cast : ℤ → ℝ) (congrFun (place_nsmul m a) k)
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at e
    change (place (m • a) k : ℝ) / 2 = m * ((place a k : ℝ) / 2)
    rw [e]; ring
  have q (m : ℕ) : dist (z + m • v i) (z + m • v j) = m * ‖point (v i) - point (v j)‖ := by
    rw [dist, point_add, point_add, add_sub_add_left_eq_sub, p, p, ← smul_sub, norm_smul, Real.norm_natCast]
  rw [q, q]; push_cast; ring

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

end E8Transitions.Space
