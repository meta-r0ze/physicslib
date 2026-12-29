import E8Transitions.WidePair
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The field of one source on the silent hops

A source stands at a place. Each place is joined to twelve others by the silent hops. The law of the links (`OneNumber.least_field`, `ShareLaw.rule_forced`) says: the sum of the differences to the twelve is zero, and at the source it is `q`. Call this `Field`. What does such a field look like, on places without end?

**1. There is one** (`there`). Start with nothing and use the law again and again. The field grows at each step, and it always stays below `C (a + |x|²)^(−1/4)` (`above`). So it has an end, and the end fades far away.

**2. It is nowhere below zero** (`not_below`), if it fades. There is no other premise.

**3. How much of it is near** (`near`). Sum the law with the weight `L² − |x|²`. The differences of this weight are the same at each place, so **the field within the distance `L` adds up to `q L²/24` at least**. This is what one over the distance would give. It holds for each field that fades, and no form of it is put in.

**4. So a pair stays together** (`pair_held`). Two records of any mass, with a saving that is some part of such a field, have a lowest state in which they never part. `WidePair.matter_bound` asks only for the mean of the saving over a wide state, and that follows from 3. `charges_held` is for two opposite charges, and `sites_held` is for the free sites that each takes from the other.

**The parity of a place.** The silent hops keep it (`E8Transitions.WhichHop`). So the field of one source is zero at each second place, and no bound of the form `s/(1 + n)` holds at all places. The mean does not mind.

**Limits.** The source is at rest, and the field is the one at rest. It is not said how large the bound pair is, or that it does not end as light.
-/

noncomputable section
namespace E8Transitions.FieldOfOne
open Finset Filter Topology E8Transitions.WidePair E8Transitions.BoundPair E8Transitions.StaysTogether E8Transitions.OutForGood

/-- What goes out of a place by the twelve hops. -/
def out (w : Place → ℝ) (p : Place) : ℝ := ∑ a, (2 * w p - w (p + hop a) - w (p - hop a))

/-- The law of the links, with the source `q` at the place zero. -/
def Field (q : ℝ) (w : Place → ℝ) : Prop := ∀ p, out w p = if p = 0 then q else 0

/-- The distance, squared. -/
def dist2 (p : Place) : ℝ := (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2

theorem dist2_nonneg (p : Place) : 0 ≤ dist2 p := by unfold dist2; positivity

/-- Along and across. -/
def along (p r : Place) : ℝ := p.1 * r.1 + p.2.1 * r.2.1 + p.2.2 * r.2.2

theorem hop_long (a : Fin 6) : dist2 (hop a) = 2 := by fin_cases a <;> norm_num [dist2, hop, SilentLight.six]

theorem dist2_add (p r : Place) : dist2 (p + r) = dist2 p + dist2 r + 2 * along p r := by
  simp only [dist2, along, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem dist2_sub (p r : Place) : dist2 (p - r) = dist2 p + dist2 r - 2 * along p r := by
  simp only [dist2, along, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

/-- The six hops see all directions alike. -/
theorem alike (p : Place) : ∑ a, along p (hop a) ^ 2 = 4 * dist2 p := by
  simp [Fin.sum_univ_six, along, dist2, hop, SilentLight.six]; ring

theorem few (R : ℝ) : {p : Place | dist2 p < R}.Finite := by
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉))).subset fun p hp => ?_
  have k : ∀ z : ℤ, (z : ℝ) ^ 2 < R → z ∈ Set.Icc (-⌈R⌉) ⌈R⌉ := fun z hz => by
    have c : z ^ 2 ≤ ⌈R⌉ := by exact_mod_cast (hz.trans_le (Int.le_ceil R)).le
    constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1), sq_nonneg z]
  have h : dist2 p < R := hp
  unfold dist2 at h
  exact ⟨k _ (by nlinarith [sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]), k _ (by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]), k _ (by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ)])⟩

/-! ## 2. Nowhere below zero -/

theorem hop_moves (a : Fin 6) (p : Place) (n : ℕ) : p + n • hop a = p → n = 0 := fun h => by
  have e : n • hop a = 0 := by simpa using h
  revert e; fin_cases a <;> simp [hop, SilentLight.six, Prod.ext_iff]

/-- **A field that fades, with no source below zero, is nowhere below zero.** -/
theorem not_below {w : Place → ℝ} (fades : Tendsto w cofinite (𝓝 0)) (law : ∀ p, 0 ≤ out w p) (p : Place) : 0 ≤ w p := by
  by_contra neg
  rw [not_le] at neg
  have fin : {x | w x ≤ w p}.Finite := by
    have := fades.eventually (lt_mem_nhds neg)
    refine (Filter.eventually_cofinite.1 this).subset fun x hx => not_lt.2 hx
  obtain ⟨b, hb, least⟩ := Set.exists_min_image _ w fin ⟨p, le_refl (w p)⟩
  have low : ∀ x, w b ≤ w x := fun x => by
    by_cases h : w x ≤ w p
    · exact least x h
    · exact (show w b ≤ w p from hb).trans (not_le.1 h).le
  -- at a lowest place all neighbours are as low
  have next : ∀ x, w x = w b → w (x + hop 0) = w b := fun x hx => by
    have l := law x
    have each : ∀ a, 2 * w x - w (x + hop a) - w (x - hop a) ≤ 0 := fun a => by linarith [low (x + hop a), low (x - hop a)]
    have z := (sum_eq_zero_iff_of_nonpos fun a _ => each a).1 (le_antisymm (sum_nonpos fun a _ => each a) l) 0 (mem_univ _)
    linarith [low (x + hop 0), low (x - hop 0)]
  have all : ∀ n : ℕ, w (b + n • hop 0) = w b := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact next _ ih
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => b + n • hop 0) (fun m n h => ?_) (fun n => ?_) fin
  · have h' : m • hop 0 = n • hop 0 := add_left_cancel h
    simpa [hop, SilentLight.six, Prod.ext_iff] using h'
  · change w _ ≤ w p; rw [all]; exact hb

/-! ## 3. How much of it is near -/

/-- The weight. -/
def dome (L : ℝ) (p : Place) : ℝ := max (L ^ 2 - dist2 p) 0

theorem dome_few (L : ℝ) : (Function.support (dome L)).Finite := (few (L ^ 2)).subset fun p hp => by
  by_contra h
  exact hp (max_eq_right (by have : L ^ 2 ≤ dist2 p := not_lt.1 h; linarith))

theorem dome_out (L : ℝ) (p : Place) : out (dome L) p ≤ if dist2 p < L ^ 2 then 24 else 0 := by
  split_ifs with h
  · have e : ∀ a, 2 * dome L p - dome L (p + hop a) - dome L (p - hop a) ≤ 4 := fun a => by
      have x := le_max_left (L ^ 2 - dist2 (p + hop a)) 0
      have y := le_max_left (L ^ 2 - dist2 (p - hop a)) 0
      rw [dist2_add, hop_long] at x
      rw [dist2_sub, hop_long] at y
      have z : dome L p = L ^ 2 - dist2 p := max_eq_left (by linarith)
      unfold dome at *
      rw [dist2_add, dist2_sub, hop_long]
      linarith
    refine (sum_le_sum fun a _ => e a).trans_eq (by norm_num)
  · refine sum_nonpos fun a _ => ?_
    have z : dome L p = 0 := max_eq_right (by linarith)
    have x : 0 ≤ dome L (p + hop a) := le_max_right _ _
    have y : 0 ≤ dome L (p - hop a) := le_max_right _ _
    rw [z]; linarith

/-- The law can be read on either side. -/
theorem across {h : Place → ℝ} (fin : (Function.support h).Finite) (w : Place → ℝ) : ∑' p, h p * out w p = ∑' p, out h p * w p := by
  have s0 : Summable fun p => h p * w p := summable_of_hasFiniteSupport (fin.subset fun p hp => fun e => hp (by simp [e]))
  have s1 : ∀ r, Summable fun p => h p * w (p + r) := fun r => summable_of_hasFiniteSupport (fin.subset fun p hp => fun e => hp (by simp [e]))
  have t : ∀ r, ∑' p, h p * w (p + r) = ∑' p, h (p - r) * w p := fun r => by
    rw [← (Equiv.addRight r).tsum_eq fun p => h (p - r) * w p]; simp
  have s2 : ∀ r, Summable fun p => h (p - r) * w p := fun r => by
    rw [← (Equiv.addRight r).summable_iff]; simpa [Function.comp_def] using s1 r
  have l : ∀ p, h p * out w p = ∑ a, (2 * (h p * w p) - h p * w (p + hop a) - h p * w (p + -hop a)) := fun p => by
    rw [out, mul_sum]; exact sum_congr rfl fun a _ => by rw [← sub_eq_add_neg]; ring
  have r : ∀ p, out h p * w p = ∑ a, (2 * (h p * w p) - h (p - -hop a) * w p - h (p - hop a) * w p) := fun p => by
    rw [out, sum_mul]; exact sum_congr rfl fun a _ => by rw [sub_neg_eq_add]; ring
  simp_rw [l, r]
  rw [Summable.tsum_finsetSum fun a _ => ((s0.mul_left 2).sub (s1 _)).sub (s1 _), Summable.tsum_finsetSum fun a _ => ((s0.mul_left 2).sub (s2 _)).sub (s2 _)]
  refine sum_congr rfl fun a _ => ?_
  rw [((s0.mul_left 2).sub (s1 _)).tsum_sub (s1 _), (s0.mul_left 2).tsum_sub (s1 _), ((s0.mul_left 2).sub (s2 _)).tsum_sub (s2 _), (s0.mul_left 2).tsum_sub (s2 _), t, t]
  simp only [sub_neg_eq_add]
  ring

/-- The field within the distance `L`. -/
def within (L : ℝ) (w : Place → ℝ) (p : Place) : ℝ := if dist2 p < L ^ 2 then w p else 0

theorem within_sums (L : ℝ) (w : Place → ℝ) : Summable (within L w) := summable_of_hasFiniteSupport ((few (L ^ 2)).subset fun p hp => by
  by_contra h; exact hp (ite_eq_right h))

/-- **There is much of the field near the source.** -/
theorem near {q : ℝ} {w : Place → ℝ} (law : Field q w) (low : ∀ p, 0 ≤ w p) (L : ℝ) : q * L ^ 2 / 24 ≤ ∑' p, within L w p := by
  have a : ∑' p, dome L p * out w p = q * L ^ 2 := by
    rw [tsum_eq_single 0 fun p hp => by rw [law p, ite_eq_right hp, mul_zero], law 0, ite_eq_left rfl]
    have : dome L 0 = L ^ 2 := by rw [dome, show dist2 0 = 0 by simp [dist2], sub_zero, max_eq_left (sq_nonneg L)]
    rw [this, mul_comm]
  have fin : (Function.support (out (dome L))).Finite := by
    have f := dome_few L
    refine (f.union (Set.finite_iUnion fun a : Fin 6 => (f.preimage (add_left_injective (hop a)).injOn).union (f.preimage (sub_left_injective (b := hop a)).injOn))).subset fun p hp => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support, not_or, not_exists, not_not] at h
    exact hp (sum_eq_zero fun a _ => by rw [h.1, (h.2 a).1, (h.2 a).2]; ring)
  have b : ∑' p, out (dome L) p * w p ≤ ∑' p, 24 * within L w p := by
    refine Summable.tsum_le_tsum (fun p => ?_) (summable_of_hasFiniteSupport (fin.subset fun p hp => fun e => hp (by simp [e]))) ((within_sums L w).mul_left _)
    refine (mul_le_mul_of_nonneg_right (dome_out L p) (low p)).trans_eq ?_
    unfold within; split_ifs <;> ring
  rw [← across (dome_few L), a, tsum_mul_left] at b
  linarith

/-! ## 1. There is one -/

/-- One over the fourth root. -/
def root4 (t : ℝ) : ℝ := t ^ (-(1 / 4) : ℝ)

theorem root4_pos {t : ℝ} (ht : 0 < t) : 0 < root4 t := Real.rpow_pos_of_pos ht _

/-- It lies below its first terms. -/
theorem root4_low {y : ℝ} (h : |y| ≤ 1 / 20) : root4 (1 + y) ≤ 1 - y / 4 + 5 / 32 * y ^ 2 - 15 / 128 * y ^ 3 + y ^ 4 := by
  obtain ⟨a, b⟩ := abs_le.1 h
  set p := 1 - y / 4 + 5 / 32 * y ^ 2 - 15 / 128 * y ^ 3 + y ^ 4 with hp
  have p0 : 0 < p := by rw [hp]; nlinarith [sq_nonneg y, sq_nonneg (y ^ 2), mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 / 20 - y)]
  have t0 : 0 < 1 + y := by linarith
  have key : 1 ≤ p ^ 4 * (1 + y) := by
    have small : ∀ k : ℕ, |y ^ (k + 1)| ≤ 1 / 20 := fun k => by
      rw [abs_pow, pow_succ]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg y) (by linarith)) h (abs_nonneg y) zero_le_one).trans_eq (one_mul _)
    have s := fun k => abs_le.1 (small k)
    have Q : 0 ≤ 1853/512 + (629/512) * y ^ 1 + (-4437/8192) * y ^ 2 + (5729/16384) * y ^ 3 + (4880105/1048576) * y ^ 4 + (1854989/524288) * y ^ 5 + (-8990161/8388608) * y ^ 6 + (9932131/16777216) * y ^ 7 + (690536209/268435456) * y ^ 8 + (885252033/268435456) * y ^ 9 + (-271983/524288) * y ^ 10 + (1955/8192) * y ^ 11 + (17/32) * y ^ 12 + (1) * y ^ 13 := by
      linarith [(s 0).1, (s 0).2, (s 1).1, (s 1).2, (s 2).1, (s 2).2, (s 3).1, (s 3).2, (s 4).1, (s 4).2, (s 5).1, (s 5).2, (s 6).1, (s 6).2, (s 7).1, (s 7).2, (s 8).1, (s 8).2, (s 9).1, (s 9).2, (s 10).1, (s 10).2, (s 11).1, (s 11).2, (s 12).1, (s 12).2]
    have e : p ^ 4 * (1 + y) - 1 = y ^ 4 * (1853/512 + (629/512) * y ^ 1 + (-4437/8192) * y ^ 2 + (5729/16384) * y ^ 3 + (4880105/1048576) * y ^ 4 + (1854989/524288) * y ^ 5 + (-8990161/8388608) * y ^ 6 + (9932131/16777216) * y ^ 7 + (690536209/268435456) * y ^ 8 + (885252033/268435456) * y ^ 9 + (-271983/524288) * y ^ 10 + (1955/8192) * y ^ 11 + (17/32) * y ^ 12 + (1) * y ^ 13) := by rw [hp]; ring
    linarith [mul_nonneg (by positivity : 0 ≤ y ^ 4) Q]
  have f : (root4 (1 + y)) ^ 4 * (1 + y) = 1 := by
    rw [root4, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ t0.ne']
  by_contra c
  have : p ^ 4 < root4 (1 + y) ^ 4 := pow_lt_pow_left₀ (not_le.1 c) p0.le (by norm_num)
  nlinarith

/-- What the field stays under. -/
def above (p : Place) : ℝ := root4 (10000 + dist2 p)

theorem above_pos (p : Place) : 0 < above p := root4_pos (by linarith [dist2_nonneg p])

theorem hop_short (a : Fin 6) (p : Place) : along p (hop a) ^ 2 ≤ 2 * dist2 p := by
  have g := hop_long a
  unfold dist2 along at *
  nlinarith [sq_nonneg ((p.1 : ℝ) * (hop a).2.1 - p.2.1 * (hop a).1), sq_nonneg ((p.1 : ℝ) * (hop a).2.2 - p.2.2 * (hop a).1), sq_nonneg ((p.2.1 : ℝ) * (hop a).2.2 - p.2.2 * (hop a).2.1)]

/-- **This can not be a field with less than nothing at its source**: more goes out of each place than comes in. -/
theorem above_out (p : Place) : 0 < out above p := by
  set D := dist2 p with hD
  have D0 : 0 ≤ D := dist2_nonneg p
  set t := 10000 + D with ht
  have t1 : 10000 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have r0 := root4_pos t0
  have a0 : above p = root4 t := rfl
  have scale : ∀ y : ℝ, |y| ≤ 1 / 20 → root4 (t * (1 + y)) ≤ root4 t * (1 - y / 4 + 5 / 32 * y ^ 2 - 15 / 128 * y ^ 3 + y ^ 4) := fun y h => by
    have : 0 ≤ 1 + y := by linarith [(abs_le.1 h).1]
    rw [root4, Real.mul_rpow t0.le this]
    exact mul_le_mul_of_nonneg_left (root4_low h) r0.le
  have one : ∀ a, root4 t * (1 / t - 5 / 4 * (1 + along p (hop a) ^ 2) / t ^ 2 - (32 + 192 * along p (hop a) ^ 2 + 64 * t * along p (hop a) ^ 2) / t ^ 4) ≤ 2 * above p - above (p + hop a) - above (p - hop a) := fun a => by
    set s := along p (hop a) with hs
    have s2 : s ^ 2 ≤ 2 * t := (hop_short a p).trans (by linarith)
    have small : ∀ z : ℝ, z ^ 2 = s ^ 2 → |(2 + 2 * z) / t| ≤ 1 / 20 := fun z hz => by
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (z - 1)]
    have x : above (p + hop a) = root4 (t * (1 + (2 + 2 * s) / t)) := by
      rw [above, dist2_add, hop_long]; congr 1; field_simp; ring
    have y : above (p - hop a) = root4 (t * (1 + (2 + 2 * -s) / t)) := by
      rw [above, dist2_sub, hop_long]; congr 1; field_simp; ring
    have x' := scale _ (small s rfl)
    have y' := scale _ (small (-s) (by ring))
    rw [x, y, a0]
    have four : s ^ 4 ≤ 2 * t * s ^ 2 := by nlinarith [sq_nonneg s]
    have low : 1 / t - 5 / 4 * (1 + s ^ 2) / t ^ 2 - (32 + 192 * s ^ 2 + 64 * t * s ^ 2) / t ^ 4 ≤ 2 - (1 - (2 + 2 * s) / t / 4 + 5 / 32 * ((2 + 2 * s) / t) ^ 2 - 15 / 128 * ((2 + 2 * s) / t) ^ 3 + ((2 + 2 * s) / t) ^ 4) - (1 - (2 + 2 * -s) / t / 4 + 5 / 32 * ((2 + 2 * -s) / t) ^ 2 - 15 / 128 * ((2 + 2 * -s) / t) ^ 3 + ((2 + 2 * -s) / t) ^ 4) := by
      have e : 2 - (1 - (2 + 2 * s) / t / 4 + 5 / 32 * ((2 + 2 * s) / t) ^ 2 - 15 / 128 * ((2 + 2 * s) / t) ^ 3 + ((2 + 2 * s) / t) ^ 4) - (1 - (2 + 2 * -s) / t / 4 + 5 / 32 * ((2 + 2 * -s) / t) ^ 2 - 15 / 128 * ((2 + 2 * -s) / t) ^ 3 + ((2 + 2 * -s) / t) ^ 4)
          - (1 / t - 5 / 4 * (1 + s ^ 2) / t ^ 2 - (32 + 192 * s ^ 2 + 64 * t * s ^ 2) / t ^ 4) = 15 / 128 * (16 + 48 * s ^ 2) / t ^ 3 + 32 * (2 * t * s ^ 2 - s ^ 4) / t ^ 4 := by field_simp; ring
      have : 0 ≤ 15 / 128 * (16 + 48 * s ^ 2) / t ^ 3 + 32 * (2 * t * s ^ 2 - s ^ 4) / t ^ 4 := add_nonneg (by positivity) (div_nonneg (by linarith) (by positivity))
      linarith
    have m := mul_le_mul_of_nonneg_left low r0.le
    linarith
  refine lt_of_lt_of_le ?_ (sum_le_sum fun a _ => one a)
  rw [← mul_sum]
  refine mul_pos r0 ?_
  have e : ∑ a, (1 / t - 5 / 4 * (1 + along p (hop a) ^ 2) / t ^ 2 - (32 + 192 * along p (hop a) ^ 2 + 64 * t * along p (hop a) ^ 2) / t ^ 4) = 6 / t - 5 / 4 * (6 + ∑ a, along p (hop a) ^ 2) / t ^ 2 - (192 + 192 * ∑ a, along p (hop a) ^ 2 + 64 * t * ∑ a, along p (hop a) ^ 2) / t ^ 4 := by
    simp only [Fin.sum_univ_six]; ring
  rw [e, alike, ← hD]
  have De : D = t - 10000 := by linarith
  have f : 6 / t - 5 / 4 * (6 + 4 * D) / t ^ 2 - (192 + 192 * (4 * D) + 64 * t * (4 * D)) / t ^ 4 = ((t + 49992.5) * t ^ 2 - (192 + 768 * D + 256 * t * D)) / t ^ 4 := by rw [De]; field_simp; ring
  rw [f]
  refine div_pos ?_ (by positivity)
  nlinarith [mul_nonneg t0.le D0, mul_pos t0 t0]

theorem above_fades : Tendsto above cofinite (𝓝 0) := by
  have r : Tendsto root4 atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have d : Tendsto (fun p : Place => 10000 + dist2 p) cofinite atTop := tendsto_atTop_add_const_left _ _ (tendsto_atTop.2 fun R => by
    rw [Filter.eventually_cofinite]; exact (few R).subset fun p hp => not_le.1 hp)
  exact r.comp d

/-- The law, used again and again. -/
def grown (q : ℝ) : ℕ → Place → ℝ
  | 0 => 0
  | n + 1 => fun p => ((if p = 0 then q else 0) + ∑ a, (grown q n (p + hop a) + grown q n (p - hop a))) / 12

theorem grown_more {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (p : Place) : grown q n p ≤ grown q (n + 1) p := by
  induction n generalizing p with
  | zero => simp only [grown, Pi.zero_apply, add_zero, sum_const_zero]; split_ifs <;> positivity
  | succ n ih =>
    change (_ + ∑ a, (grown q n (p + hop a) + grown q n (p - hop a))) / 12 ≤ (_ + ∑ a, (grown q (n + 1) (p + hop a) + grown q (n + 1) (p - hop a))) / 12
    have := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 6))) => add_le_add (ih (p + hop a)) (ih (p - hop a))
    linarith

theorem grown_under {q C : ℝ} (hC : 0 ≤ C) (top : q ≤ C * out above 0) (n : ℕ) (p : Place) : grown q n p ≤ C * above p := by
  induction n generalizing p with
  | zero => exact mul_nonneg hC (above_pos p).le
  | succ n ih =>
    have s : (if p = 0 then q else 0) ≤ C * out above p := by
      split_ifs with h
      · rw [h]; exact top
      · exact mul_nonneg hC (above_out p).le
    have g : ∑ a, (grown q n (p + hop a) + grown q n (p - hop a)) ≤ ∑ a, (C * above (p + hop a) + C * above (p - hop a)) := sum_le_sum fun a _ => add_le_add (ih _) (ih _)
    have e : C * out above p + ∑ a, (C * above (p + hop a) + C * above (p - hop a)) = 12 * (C * above p) := by
      simp only [out, Fin.sum_univ_six]; ring
    rw [grown, div_le_iff₀ (by norm_num)]; linarith

/-- **A source has a field that fades**, on places without end. -/
theorem there {q : ℝ} (hq : 0 ≤ q) : ∃ w, Field q w ∧ (∀ p, 0 ≤ w p) ∧ Tendsto w cofinite (𝓝 0) := by
  set C := q / out above 0 with hC
  have C0 : 0 ≤ C := div_nonneg hq (above_out 0).le
  have top : q ≤ C * out above 0 := by rw [hC, div_mul_cancel₀ _ (above_out 0).ne']
  have mono : ∀ p, Monotone fun n => grown q n p := fun p => monotone_nat_of_le_succ fun n => grown_more hq n p
  have bdd : ∀ p, BddAbove (Set.range fun n => grown q n p) := fun p => ⟨C * above p, by rintro _ ⟨n, rfl⟩; exact grown_under C0 top n p⟩
  let w : Place → ℝ := fun p => ⨆ n, grown q n p
  have lim : ∀ p, Tendsto (fun n => grown q n p) atTop (𝓝 (w p)) := fun p => tendsto_atTop_ciSup (mono p) (bdd p)
  have low : ∀ p, 0 ≤ w p := fun p => le_ciSup (bdd p) 0
  refine ⟨w, fun p => ?_, low, squeeze_zero low (fun p => ciSup_le fun n => grown_under C0 top n p) (by simpa using above_fades.const_mul C)⟩
  have next : Tendsto (fun n => grown q (n + 1) p) atTop (𝓝 (((if p = 0 then q else 0) + ∑ a, (w (p + hop a) + w (p - hop a))) / 12)) :=
    ((tendsto_const_nhds.add (tendsto_finsetSum _ fun a _ => (lim _).add (lim _))).div_const 12)
  have e := tendsto_nhds_unique ((lim p).comp (tendsto_add_atTop_nat 1)) next
  rw [eq_div_iff (by norm_num)] at e
  simp only [out, Fin.sum_univ_six] at *
  linarith

/-! ## 4. A pair stays together -/

theorem steps_within {L : ℝ} (hL : 0 < L) {p : Place} (h : dist2 p < L ^ 2) : (steps p : ℝ) ≤ 2 * L := by
  have s : (steps p : ℝ) = |(p.1 : ℝ)| + (|(p.2.1 : ℝ)| + |(p.2.2 : ℝ)|) := by simp [steps, Nat.cast_natAbs]
  unfold dist2 at h
  rw [← sq_abs (p.1 : ℝ), ← sq_abs (p.2.1 : ℝ), ← sq_abs (p.2.2 : ℝ)] at h
  rw [s]
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2.1 : ℝ)|), sq_nonneg (|(p.1 : ℝ)| - |(p.2.2 : ℝ)|), sq_nonneg (|(p.2.1 : ℝ)| - |(p.2.2 : ℝ)|)]

/-- **The mean over a wide state goes as one over its width.** -/
theorem field_mean {q : ℝ} {w : Place → ℝ} (law : Field q w) (low : ∀ p, 0 ≤ w p) {B : ℝ} (top : ∀ p, w p ≤ B) {L : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) :
    q * Real.exp (-4) / 192 / L * ‖widely hL‖ ^ 2 ≤ ∑' p, w p * ‖widely hL p‖ ^ 2 := by
  have L0 : 0 < L := by linarith
  have E := Real.exp_pos (-4)
  have pt : ∀ p, Real.exp (-4) * within L w p ≤ w p * ‖widely hL p‖ ^ 2 := fun p => by
    unfold within; split_ifs with h
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (low p)
      rw [widely_sq, cloud_is, ← pow_mul, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have s := steps_within L0 h
      have : (steps p : ℝ) / L ≤ 2 := (div_le_iff₀ L0).2 s
      push_cast
      rw [show 2 * (steps p : ℝ) * -(1 / L) = -(2 * (steps p / L)) by ring]
      linarith
    · rw [mul_zero]; exact mul_nonneg (low p) (sq_nonneg _)
  have ws : Summable fun p => w p * ‖widely hL p‖ ^ 2 := .of_nonneg_of_le (fun p => mul_nonneg (low p) (sq_nonneg _)) (fun p => mul_le_mul_of_nonneg_right (top p) (sq_nonneg _)) ((sq_sum (widely hL)).mul_left B)
  have a := ((within_sums L w).mul_left (Real.exp (-4))).tsum_le_tsum pt ws
  rw [tsum_mul_left] at a
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (near law low L) E.le).trans a)
  calc _ ≤ q * Real.exp (-4) / 192 / L * (8 * L ^ 3) := mul_le_mul_of_nonneg_left (widely_top hL) (by positivity)
    _ = _ := by field_simp; ring

/-- **Two records of any mass stay together in the field of a source.** The saving `v` is some part `κ` of a field at least. `R` is the rate of one record, and the pair has it twice. -/
theorem pair_held {m : ℝ} (hm : 0 < m) {R : S →L[ℂ] S} (self : IsSelfAdjoint R) (root : R * R = square m) (least : ∀ v, m * ‖v‖ ^ 2 ≤ (bill R v).re)
    {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ) {w v : Place → ℝ} (law : Field q w) (fades : Tendsto w cofinite (𝓝 0)) (part : ∀ p, κ * w p ≤ v p)
    {B : ℝ} (top : ∀ p, |v p| ≤ B) (gone : Tendsto v cofinite (𝓝 0)) :
    ∃ φ : S, ∃ level : ℝ, ‖φ‖ = 1 ∧ level < 2 * m ∧ (∀ t, turn ((2 : ℂ) • R - saving v top) t φ = Complex.exp (-(t * level) * Complex.I) • φ) ∧ 2 * m - level ≤ (bill (saving v top) φ).re := by
  have low := not_below fades fun p => by rw [law p]; split_ifs <;> linarith
  have wt : ∀ p, w p ≤ B / κ := fun p => (le_div_iff₀ hκ).2 (by linarith [part p, (le_abs_self _).trans (top p)])
  refine matter_bound hm self root least v top gone (s := κ * (q * Real.exp (-4) / 192)) (by positivity) fun L hL => ?_
  have a := mul_le_mul_of_nonneg_left (field_mean law low wt hL hq.le) hκ.le
  have ws : Summable fun p => w p * ‖widely hL p‖ ^ 2 := .of_nonneg_of_le (fun p => mul_nonneg (low p) (sq_nonneg _)) (fun p => mul_le_mul_of_nonneg_right (wt p) (sq_nonneg _)) ((sq_sum (widely hL)).mul_left _)
  have vs : Summable fun p => v p * ‖widely hL p‖ ^ 2 := .of_norm_bounded ((sq_sum (widely hL)).mul_left B) fun p => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖widely hL p‖)]; exact mul_le_mul_of_nonneg_right (top p) (sq_nonneg _)
  refine le_trans (le_of_eq (by ring)) (a.trans ?_)
  rw [← tsum_mul_left]
  refine (ws.mul_left κ).tsum_le_tsum (fun p => ?_) vs
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (part p) (sq_nonneg _)

theorem has_top {v : Place → ℝ} (gone : Tendsto v cofinite (𝓝 0)) : ∃ B, ∀ p, |v p| ≤ B := by
  have fin : {p | ¬|v p| < 1}.Finite := Filter.eventually_cofinite.1 (by simpa using gone.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1)))
  obtain ⟨C, hC⟩ := (fin.image fun p => |v p|).bddAbove
  refine ⟨max C 1, fun p => ?_⟩
  by_cases h : |v p| < 1
  · exact h.le.trans (le_max_right _ _)
  · exact (hC ⟨p, h, rfl⟩).trans (le_max_left _ _)

/-- **Two opposite charges.** They save the field of one at the place of the other (`OneNumber.pair_field`), for each price `e` of the number on a link. -/
theorem charges_held {m e : ℝ} (hm : 0 < m) (he : 0 < e) : ∃ (w : Place → ℝ) (B : ℝ) (top : ∀ p, |w p| ≤ B) (R : S →L[ℂ] S), Field e w ∧ Tendsto w cofinite (𝓝 0) ∧ IsSelfAdjoint R ∧ R * R = square m ∧
    ∃ φ : S, ∃ level : ℝ, ‖φ‖ = 1 ∧ level < 2 * m ∧ ∀ t, turn ((2 : ℂ) • R - saving w top) t φ = Complex.exp (-(t * level) * Complex.I) • φ := by
  obtain ⟨w, law, -, fades⟩ := there he.le
  obtain ⟨B, top⟩ := has_top fades
  obtain ⟨R, self, root, least⟩ := rate_there hm.le
  obtain ⟨φ, level, one, below, turns, -⟩ := pair_held hm self root least he one_pos law fades (fun p => (one_mul _).le) top fades
  exact ⟨w, B, top, R, law, fades, self, root, φ, level, one, below, turns⟩

/-- **Two records that take free sites from each other.** At the depth `φ` they save `2 m (1 − e^{−φ})` at rest (`StaysTogether.saves`). -/
theorem sites_held {m q : ℝ} (hm : 0 < m) (hq : 0 < q) : ∃ (φ : Place → ℝ) (B : ℝ) (top : ∀ p, |2 * m * (1 - Real.exp (-φ p))| ≤ B) (R : S →L[ℂ] S), Field q φ ∧ Tendsto φ cofinite (𝓝 0) ∧ IsSelfAdjoint R ∧ R * R = square m ∧
    ∃ ψ : S, ∃ level : ℝ, ‖ψ‖ = 1 ∧ level < 2 * m ∧ ∀ t, turn ((2 : ℂ) • R - saving _ top) t ψ = Complex.exp (-(t * level) * Complex.I) • ψ := by
  obtain ⟨w, law, low, fades⟩ := there hq.le
  obtain ⟨C, hC⟩ := has_top fades
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have gone : Tendsto (fun p => 2 * m * (1 - Real.exp (-w p))) cofinite (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto _).comp fades.neg).const_sub 1 |>.const_mul (2 * m)
    simpa using this
  obtain ⟨B, top⟩ := has_top gone
  obtain ⟨R, self, root, least⟩ := rate_there hm.le
  have part : ∀ p, 2 * m / (1 + C) * w p ≤ 2 * m * (1 - Real.exp (-w p)) := fun p => by
    have e : Real.exp (-w p) ≤ 1 / (1 + w p) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith [low p]) (by linarith [Real.add_one_le_exp (w p)])
    have a : w p / (1 + C) ≤ 1 - 1 / (1 + w p) := by
      have h : 0 < 1 + w p := by linarith [low p]
      rw [show 1 - 1 / (1 + w p) = w p / (1 + w p) by field_simp; ring]
      exact div_le_div_of_nonneg_left (low p) h (by linarith [(le_abs_self _).trans (hC p)])
    calc _ = 2 * m * (w p / (1 + C)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨ψ, level, one, below, turns, -⟩ := pair_held hm self root least hq (by positivity : 0 < 2 * m / (1 + C)) law fades part top gone
  exact ⟨w, B, top, R, law, fades, self, root, ψ, level, one, below, turns⟩

end E8Transitions.FieldOfOne
