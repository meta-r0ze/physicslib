import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic

/-!
# The light of a charge that starts to move

One wave of light has the units `0, 1, 2, …`, each with the bill `ω`. A charge that moves pulls on the wave: it adds a unit or takes one away, with the strength `ω d`. Before the start there is no charge and no light. What is there after?

**1. The states with the pull** (`energy_state`). The pull moves the wave to a new place of rest, `still`. From there the units go up as before: `state n` has the bill `ω (n − d²)`. So each unit has the bill `ω` still, and the pull only shifts them all.

**2. What the empty wave is now** (`part_is`). The empty wave is no longer one of these states. It has a part in each of them, and the part with `n` units is `exp(−d²) d²ⁿ/n!`. This is worked out from the update, and not put in.

**3. Nothing is lost** (`parts_whole`): the parts add up to one. So the way with no light is smaller by just that which goes off with light. The mean number of units is `d²` (`parts_mean`).

**4. How much for each direction** (`directions`). A charge with the speed `β` pulls on the waves across its way, and a wave that goes along with it is pulled for longer. Over all directions and both ways to swing, the mean number between `ω` and `ω + dω` is `(2α/π)(artanh β/β − 1) dω/ω` (`units`).

**Put in.** The size of the pull of a moving charge on a light wave, `e v·ε/√(2ω)`. `UnitPull` has it from the bill of a link, with `e²` the price of a unit, and `Current.velocity` has the speed. That `e² = 4πα` is a calibration. The speed of the charge does not change when light goes off.

**Limits.** This holds for waves with a bill far below that of the charge. For short waves the charge recoils.
-/

noncomputable section
namespace E8Transitions.SuddenLight
open Finset Real

/-- The energy of the wave with the pull `ω d`, on the amplitudes of the units. -/
def energy (ω d : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ := ω * (n * v n + d * (√(n + 1) * v (n + 1) + √n * v (n - 1)))

/-- One unit more, seen from the new place of rest. -/
def lift (d : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ := √n * v (n - 1) + d * v n

/-- One unit less, seen from there. -/
def drop (d : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ := √(n + 1) * v (n + 1) + d * v n

/-- The new place of rest. -/
def still (d : ℝ) (n : ℕ) : ℝ := (-d) ^ n / √(n.factorial)

/-- The state with `n` units. -/
def state (d : ℝ) : ℕ → ℕ → ℝ
  | 0 => still d
  | n + 1 => lift d (state d n)

/-! ## 1. The states with the pull -/

theorem root (n : ℕ) : √((n + 1 : ℕ).factorial) = √(n + 1) * √(n.factorial) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; rfl

theorem still_next (d : ℝ) (n : ℕ) : √(n + 1) * still d (n + 1) = -d * still d n := by
  have a : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have b : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  simp only [still, root]; field_simp; ring

/-- **At the new place of rest no unit can be taken away.** -/
theorem drop_still (d : ℝ) : drop d (still d) = 0 := by
  funext n; simp only [drop, still_next, Pi.zero_apply]; ring

theorem energy_still (ω d : ℝ) (n : ℕ) : energy ω d (still d) n = -(ω * d ^ 2) * still d n := by
  rw [energy, still_next]
  rcases n with _ | n
  · simp; ring
  · have s := still_next d n
    have q : √((n : ℝ) + 1) * √((n : ℝ) + 1) = n + 1 := Real.mul_self_sqrt (by positivity)
    push_cast
    linear_combination (ω * √((n : ℝ) + 1)) * s - ω * still d (n + 1) * q

/-- **Each unit has the bill `ω`.** -/
theorem energy_lift (ω d : ℝ) (v : ℕ → ℝ) (n : ℕ) : energy ω d (lift d v) n = lift d (energy ω d v) n + ω * lift d v n := by
  have q : ∀ n : ℕ, √((n : ℝ) + 1) * √((n : ℝ) + 1) = n + 1 := fun n => Real.mul_self_sqrt (by positivity)
  rcases n with _ | _ | n
  · simp [energy, lift]; ring
  · have q1 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    norm_num [energy, lift]
    linear_combination (ω * d * v 1) * q1
  · have q2 := q (n + 1); have q3 := q (n + 1 + 1)
    simp only [energy, lift, show n + 1 + 1 + 1 - 1 = n + 1 + 1 from rfl, show n + 1 + 1 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl]
    push_cast at *
    linear_combination (ω * d * v (n + 1 + 1)) * q3 - (ω * d * v (n + 1 + 1)) * q2

theorem energy_state (ω d : ℝ) (n k : ℕ) : energy ω d (state d n) k = ω * (n - d ^ 2) * state d n k := by
  induction n generalizing k with
  | zero => simp only [state]; rw [energy_still]; push_cast; ring
  | succ n ih =>
    simp only [state]
    rw [energy_lift, show energy ω d (state d n) = fun k => ω * (n - d ^ 2) * state d n k from funext ih]
    simp only [lift]; push_cast; ring

/-! ## 2. The empty wave -/

/-- The part of the empty wave in the state with `n` units. -/
theorem state_empty (d : ℝ) (n : ℕ) : state d n 0 = d ^ n := by
  induction n with
  | zero => simp [state, still]
  | succ n ih => simp only [state, lift, ih]; simp; ring

/-- Amplitudes that fall off fast. -/
def Small (v : ℕ → ℝ) : Prop := ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ n, |v n| ≤ C * K ^ n / √(n.factorial)

theorem small_still (d : ℝ) : Small (still d) := ⟨1, |d| + 1, zero_le_one, by linarith [abs_nonneg d], fun n => by
  rw [still, abs_div, abs_pow, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
  gcongr; linarith⟩

theorem small_lift {d : ℝ} {v : ℕ → ℝ} (h : Small v) : Small (lift d v) := by
  obtain ⟨C, K, hC, hK, b⟩ := h
  refine ⟨C * (1 + |d|), 2 * K, by positivity, by linarith, fun n => ?_⟩
  have p : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  have K0 : 0 < K := by linarith
  have two : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have one : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have a : |√n * v (n - 1)| ≤ C * (2 * K) ^ n / √(n.factorial) := by
    rcases n with _ | n
    · simp; positivity
    · have p' : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
      have r0 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      have q : √((n : ℝ) + 1) * √((n : ℝ) + 1) = n + 1 := Real.mul_self_sqrt (by positivity)
      rw [root, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Nat.add_sub_cancel]
      push_cast at *
      calc √((n : ℝ) + 1) * |v n| ≤ √((n : ℝ) + 1) * (C * K ^ n / √(n.factorial)) := by gcongr; exact b n
        _ = C * ((n + 1) * K ^ n) / (√((n : ℝ) + 1) * √(n.factorial)) := by field_simp; rw [sq, q]
        _ ≤ _ := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
          rw [mul_pow]
          exact mul_le_mul two (pow_le_pow_right₀ hK (by omega)) (by positivity) (by positivity)
  have c : |d * v n| ≤ |d| * (C * (2 * K) ^ n / √(n.factorial)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((b n).trans ?_) (abs_nonneg _)
    gcongr; linarith
  calc |lift d v n| ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add a c
    _ = _ := by ring

theorem small_state (d : ℝ) (n : ℕ) : Small (state d n) := by
  induction n with
  | zero => exact small_still d
  | succ n ih => exact small_lift ih

theorem small_sums {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) : Summable fun n => u n * v n := by
  obtain ⟨C, K, hC, hK, b⟩ := hu
  obtain ⟨C', K', hC', hK', b'⟩ := hv
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K * K')).mul_left (C * C')) fun n => ?_
  have p : √(n.factorial : ℝ) * √(n.factorial : ℝ) = n.factorial := Real.mul_self_sqrt (by positivity)
  have p0 : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (b n) (b' n) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow, div_mul_div_comm, p]; ring

theorem drop_lift (d : ℝ) (v : ℕ → ℝ) (n : ℕ) : drop d (lift d v) n = lift d (drop d v) n + v n := by
  have q : ∀ n : ℕ, √((n : ℝ) + 1) * √((n : ℝ) + 1) = n + 1 := fun n => Real.mul_self_sqrt (by positivity)
  rcases n with _ | n
  · simp [drop, lift]; ring
  · have q1 := q n; have q2 := q (n + 1)
    simp only [drop, lift, Nat.add_sub_cancel] at *
    push_cast at *
    linear_combination (v (n + 1)) * q2 - (v (n + 1)) * q1

theorem drop_state (d : ℝ) (n k : ℕ) : drop d (state d (n + 1)) k = (n + 1) * state d n k := by
  induction n generalizing k with
  | zero => simp only [state]; rw [drop_lift, drop_still]; simp [lift]
  | succ n ih =>
    rw [state, drop_lift, show drop d (state d (n + 1)) = fun k => (n + 1) * state d n k from funext ih]
    simp only [state, lift]; push_cast; ring

/-- To add a unit on one side is to take one away on the other. -/
theorem across {d : ℝ} {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) (hs : Summable fun n => u n * drop d v n) : ∑' n, lift d u n * v n = ∑' n, u n * drop d v n := by
  have a := small_sums (small_lift (d := d) hu) hv
  have b : Summable fun n => d * (u n * v n) := (small_sums hu hv).mul_left d
  have e : ∀ n, u n * (√((n : ℝ) + 1) * v (n + 1)) = u n * drop d v n - d * (u n * v n) := fun n => by rw [drop]; ring
  have c : Summable fun n : ℕ => u n * (√((n : ℝ) + 1) * v (n + 1)) := (hs.sub b).congr fun n => (e n).symm
  have a' : Summable fun n : ℕ => √(n : ℝ) * u (n - 1) * v n := (a.sub b).congr fun n => by rw [lift]; ring
  have s : ∑' n : ℕ, √(n : ℝ) * u (n - 1) * v n = ∑' n : ℕ, u n * (√((n : ℝ) + 1) * v (n + 1)) := by
    rw [a'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    exact tsum_congr fun n => by push_cast; ring
  calc ∑' n, lift d u n * v n = ∑' n : ℕ, (√(n : ℝ) * u (n - 1) * v n + d * (u n * v n)) := tsum_congr fun n => by rw [lift]; ring
    _ = ∑' n : ℕ, (u n * (√((n : ℝ) + 1) * v (n + 1)) + d * (u n * v n)) := by rw [a'.tsum_add b, s, c.tsum_add b]
    _ = _ := tsum_congr fun n => by rw [drop]; ring

/-- The size of the state, squared. -/
theorem state_size (d : ℝ) (n : ℕ) : ∑' k, state d n k ^ 2 = n.factorial * exp (d ^ 2) := by
  induction n with
  | zero =>
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [state, still, Nat.factorial_zero, Nat.cast_one, one_mul]
    refine tsum_congr fun k => ?_
    rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, neg_sq]
  | succ n ih =>
    have e : ∀ k, state d n k * drop d (state d (n + 1)) k = (n + 1) * state d n k ^ 2 := fun k => by rw [drop_state]; ring
    have s : Summable fun k => state d n k * drop d (state d (n + 1)) k := ((small_sums (small_state d n) (small_state d n)).mul_left ((n : ℝ) + 1)).congr fun k => by rw [e]; ring
    calc ∑' k, state d (n + 1) k ^ 2 = ∑' k, lift d (state d n) k * state d (n + 1) k := tsum_congr fun k => by rw [sq]; rfl
      _ = ∑' k, (n + 1) * state d n k ^ 2 := by rw [across (small_state d n) (small_state d (n + 1)) s]; exact tsum_congr e
      _ = _ := by rw [tsum_mul_left, ih, Nat.factorial_succ]; push_cast; ring

/-- The part with `n` units, for the mean number `m`. -/
def part (m : ℝ) (n : ℕ) : ℝ := exp (-m) * m ^ n / n.factorial

/-- **What the empty wave is, once the charge moves.** -/
theorem part_is (d : ℝ) (n : ℕ) : state d n 0 ^ 2 / ∑' k, state d n k ^ 2 = part (d ^ 2) n := by
  rw [state_empty, state_size, part, exp_neg]; field_simp; ring

/-! ## 3. Nothing is lost -/

theorem part_nonneg {m : ℝ} (hm : 0 ≤ m) (n : ℕ) : 0 ≤ part m n := by unfold part; positivity

/-- **The parts add up to one.** -/
theorem parts_whole (m : ℝ) : HasSum (part m) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp m).mul_left (exp (-m))
  rw [← Real.exp_eq_exp_ℝ, ← exp_add] at h
  simp only [neg_add_cancel, exp_zero] at h
  exact h.congr_fun fun n => by rw [part]; ring

/-- The mean number of units. -/
theorem parts_mean (m : ℝ) : HasSum (fun n : ℕ => n * part m n) m := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have h := (parts_whole m).mul_left m
  rw [mul_one] at h
  refine h.congr_fun fun n => ?_
  rw [part, part, Nat.factorial_succ]; push_cast; field_simp; ring

/-! ## 4. All directions -/

/-- The mean number of units for one direction, with `x` the cosine to the way of the charge: `(α/4π²) β²(1 − x²)/(1 − βx)²` for each `dω/ω`, times `2π` for the turn around the way. -/
def oneWay (α β x : ℝ) : ℝ := α / (2 * π) * (β ^ 2 * (1 - x ^ 2) / (1 - β * x) ^ 2)

/-- The mean number of units for each `dω/ω`. -/
def units (α β : ℝ) : ℝ := 2 * α / π * (artanh β / β - 1)

/-- **All directions together.** -/
theorem directions (α : ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : ∫ x in (-1 : ℝ)..1, oneWay α β x = units α β := by
  have low : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, 0 < 1 - β * x := fun x hx => by
    rw [Set.uIcc_of_le (by norm_num)] at hx; nlinarith [hx.1, hx.2]
  -- `β²(1 − x²)/(1 − βx)² = −1 + 2/(1 − βx) − (1 − β²)/(1 − βx)²`
  have d : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x => -x - 2 / β * Real.log (1 - β * x) - (1 - β ^ 2) / β * (1 - β * x)⁻¹) (β ^ 2 * (1 - x ^ 2) / (1 - β * x) ^ 2) x := fun x hx => by
    have p := (low x hx).ne'
    have l : HasDerivAt (fun x => 1 - β * x) (-(β * 1)) x := ((hasDerivAt_id x).const_mul β).const_sub 1
    refine (((hasDerivAt_id x).neg.sub ((l.log p).const_mul (2 / β))).sub ((l.inv p).const_mul ((1 - β ^ 2) / β))).congr_deriv ?_
    field_simp; ring
  have c : ContinuousOn (fun x => β ^ 2 * (1 - x ^ 2) / (1 - β * x) ^ 2) (Set.uIcc (-1 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (pow_pos (low x hx) 2).ne'
  simp only [oneWay]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable, units, Real.artanh_eq_half_log ⟨by linarith, h1.le⟩, Real.log_div (by linarith) (by linarith)]
  have a : 1 - β ≠ 0 := by linarith
  have b : 1 + β ≠ 0 := by linarith
  have pi := Real.pi_pos.ne'
  rw [show 1 - β * 1 = 1 - β by ring, show 1 - β * -1 = 1 + β by ring]
  field_simp; ring

end E8Transitions.SuddenLight
