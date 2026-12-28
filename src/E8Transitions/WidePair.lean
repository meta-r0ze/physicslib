import E8Transitions.BoundPair
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# To hold a pair of matter in a wide place costs little

`BoundPair.wide_pair` has a premise: a state of the width `L` costs `A/L²` at most. Here it is derived for the matter of `RootHop`, in all three directions of space.

**The bill in hops.** `far r` moves a state by `r`. `move` and `lift` are the terms `RootHop.motion` and `RootHop.lift`, written with the twelve silent hops: a phase `e^{i k r}` is a move by `r`. The square of the rate is `square = Σ move² + lift²` (`RootHop.rate_square`), and the rate is its root.
* `lift_costs`: the even part of a hop costs `‖far r v − v‖²`.
* `square_costs`: **if each silent hop changes a state by the part `δ` at most, the square of its rate is `m² + (12 m + 576) δ²` at most.**
* `rate_there`: there is a rate with this square, and it is `m` at least. `root_costs`: so it is `(rate² + m²)/(2 m)` at most, and the rate costs `δ²` too.
* `wide_changes`: the state `e^{−n/L}`, with `n` the number of steps from the centre, has `δ = 16/L`. `wide_mean`: its mean of `1/(1 + n)` is `1/(9 L)` at least.
* `matter_bound`: **so two records of any mass, with any saving that falls off as one over the distance, have a lowest state in which they never part.** No premise on the cost is left.

**Premise left.** The saving falls off as one over the distance. For the depth of a load at rest this is the field of `ShareLaw.rule_forced`.
-/

noncomputable section
namespace E8Transitions.WidePair
open Filter Topology OutForGood StaysTogether BoundPair Finset

/-- The place of one record as seen from the other. -/
abbrev Place := ℤ × ℤ × ℤ
abbrev S := State Place

theorem sq_norm {ι : Type*} (x : State ι) : ‖x‖ ^ 2 = ∑' p, ‖x p‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using this

theorem sq_sum {ι : Type*} (x : State ι) : Summable fun p => ‖x p‖ ^ 2 := by simpa using (lp.memℓp x).summable (p := 2) (by norm_num)

theorem moved_fits (r : Place) (x : S) : Memℓp (fun p => x (p + r)) 2 := memℓp_gen (by
  have := (Equiv.addRight r).summable_iff.2 (sq_sum x)
  simpa [Function.comp_def] using this)

theorem moved_norm (r : Place) (x : S) : ‖(⟨_, moved_fits r x⟩ : S)‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_norm, sq_norm]
  exact (Equiv.addRight r).tsum_eq fun p => ‖x p‖ ^ 2

section Star
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem st_add (A B : K →L[ℂ] K) : star (A + B) = star A + star B := star_add A B
theorem st_sub (A B : K →L[ℂ] K) : star (A - B) = star A - star B := star_sub A B
theorem st_smul (c : ℂ) (A : K →L[ℂ] K) : star (c • A) = star c • star A := star_smul c A
theorem st_mul (A B : K →L[ℂ] K) : star (A * B) = star B * star A := star_mul A B
theorem st_one : star (1 : K →L[ℂ] K) = 1 := star_one _
theorem st_sum {ι : Type*} (s : Finset ι) (A : ι → K →L[ℂ] K) : star (∑ i ∈ s, A i) = ∑ i ∈ s, star (A i) := star_sum s A
end Star

/-- Move a state by `r`. -/
def far (r : Place) : S →L[ℂ] S :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨_, moved_fits r x⟩
      map_add' := fun x y => by ext p; rfl
      map_smul' := fun c x => by ext p; rfl } 1 fun x => by rw [one_mul]; exact (moved_norm r x).le

theorem far_apply (r : Place) (x : S) (p : Place) : far r x p = x (p + r) := rfl
theorem far_norm (r : Place) (x : S) : ‖far r x‖ = ‖x‖ := moved_norm r x

theorem far_inner (r : Place) (x y : S) : inner ℂ x (far r y) = inner ℂ (far (-r) x) y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.addRight r).tsum_eq fun p => inner ℂ (far (-r) x p) (y p)]
  refine tsum_congr fun p => ?_
  simp only [far_apply, Equiv.coe_addRight, add_neg_cancel_right]

theorem far_star (r : Place) : star (far r) = far (-r) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun x y => ?_) |>.symm
  rw [far_inner]

theorem back_change (r : Place) (x : S) : ‖far (-r) x - x‖ = ‖far r x - x‖ := by
  have : far (-r) x - x = -far (-r) (far r x - x) := by ext p; simp [far_apply]
  rw [this, norm_neg, far_norm]

/-! ## The bill in hops -/

/-- The six silent hops, up to the way. -/
def hop (a : Fin 6) : Place := (SilentLight.six a 0, SilentLight.six a 1, SilentLight.six a 2)

/-- The part of a hop along `j`. -/
def part (a : Fin 6) (j : Fin 3) : ℝ := SilentLight.six a j / √2

/-- `RootHop.motion`: `2 sin` is `−i` times a move and back. -/
def move (j : Fin 3) : S →L[ℂ] S := (-Complex.I) • ∑ a, (part a j : ℂ) • (far (hop a) - far (-hop a))

/-- `RootHop.lift` without the mass: `2 (1 − cos)`. -/
def even : S →L[ℂ] S := ∑ a, ((2 : ℂ) • (1 : S →L[ℂ] S) - far (hop a) - far (-hop a))

def lift (m : ℝ) : S →L[ℂ] S := (m : ℂ) • (1 : S →L[ℂ] S) + even

theorem move_self (j : Fin 3) : star (move j) = move j := by
  simp only [move, st_smul, st_sum, st_sub, far_star, neg_neg]
  rw [show star (-Complex.I) = -(-Complex.I) by simp, neg_smul, ← smul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [show star (part a j : ℂ) = (part a j : ℂ) from Complex.conj_ofReal _, ← smul_neg, neg_sub]

theorem even_self : star even = even := by
  simp only [even, st_sum, st_sub, st_smul, st_one, far_star, neg_neg]
  refine sum_congr rfl fun a _ => ?_
  rw [show star (2 : ℂ) = 2 by simp]; abel

theorem lift_self (m : ℝ) : star (lift m) = lift m := by
  rw [lift, st_add, st_smul, st_one, even_self, show star (m : ℂ) = (m : ℂ) from Complex.conj_ofReal _]

/-- The square of the rate of matter. -/
def square (m : ℝ) : S →L[ℂ] S := ∑ j, move j * move j + lift m * lift m

theorem twice_is {A : S →L[ℂ] S} (h : star A = A) (v : S) : bill (A * A) v = ((‖A v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← self_in, bill, mul_apply_eq_comp]
  have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h) v (A v)
  exact this.symm

theorem bill_add (A B : S →L[ℂ] S) (v : S) : bill (A + B) v = bill A v + bill B v := by simp [bill, inner_add_right]

theorem square_bill (m : ℝ) (v : S) : (bill (square m) v).re = ∑ j, ‖move j v‖ ^ 2 + ‖lift m v‖ ^ 2 := by
  have e : bill (∑ j, move j * move j) v = ∑ j, bill (move j * move j) v := by simp only [bill, _root_.sum_apply, inner_sum]
  rw [square, bill_add, e, twice_is (lift_self m), sum_congr rfl fun j _ => twice_is (move_self j) v]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_re]

/-- **What the even part costs.** -/
theorem lift_costs (v : S) : bill even v = ((∑ a, ‖far (hop a) v - v‖ ^ 2 : ℝ) : ℂ) := by
  have e : bill even v = ∑ a, inner ℂ v (((2 : ℂ) • (1 : S →L[ℂ] S) - far (hop a) - far (-hop a)) v) := by simp only [bill, even, _root_.sum_apply, inner_sum]
  rw [e, Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← self_in]
  have n : inner ℂ (far (hop a) v) (far (hop a) v) = inner ℂ v v := by rw [self_in, self_in, far_norm]
  have b : inner ℂ v (far (-hop a) v) = inner ℂ (far (hop a) v) v := by rw [far_inner, neg_neg]
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, inner_smul_right, n, b]; ring

theorem lift_square (m : ℝ) (v : S) : ‖lift m v‖ ^ 2 = m ^ 2 * ‖v‖ ^ 2 + 2 * m * ∑ a, ‖far (hop a) v - v‖ ^ 2 + ‖even v‖ ^ 2 := by
  have c := lift_costs v
  have c' : inner ℂ (even v) v = ((∑ a, ‖far (hop a) v - v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm]; change (starRingEnd ℂ) (bill even v) = _; rw [c, Complex.conj_ofReal]
  have e : ((‖lift m v‖ ^ 2 : ℝ) : ℂ) = ((m ^ 2 * ‖v‖ ^ 2 + 2 * m * ∑ a, ‖far (hop a) v - v‖ ^ 2 + ‖even v‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ v (even v) = _ at c
    rw [← self_in]
    simp only [lift, add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, c, c', self_in]
    push_cast; ring
  exact_mod_cast e

theorem square_least {m : ℝ} (hm : 0 ≤ m) (v : S) : m ^ 2 * ‖v‖ ^ 2 ≤ (bill (square m) v).re := by
  rw [square_bill, lift_square]
  have a : 0 ≤ ∑ j, ‖move j v‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have b : 0 ≤ 2 * m * ∑ a, ‖far (hop a) v - v‖ ^ 2 := mul_nonneg (by linarith) (sum_nonneg fun _ _ => by positivity)
  nlinarith [sq_nonneg ‖even v‖]

theorem part_le (a : Fin 6) (j : Fin 3) : |part a j| ≤ 1 := by
  have h : |((SilentLight.six a j : ℤ) : ℝ)| ≤ 1 := by
    have : |SilentLight.six a j| ≤ 1 := by revert a j; decide
    exact_mod_cast this
  have s : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  rw [part, abs_div, abs_of_pos (by linarith : (0 : ℝ) < √2)]
  exact (div_le_one (by linarith)).2 (h.trans s)

/-- **The cost of a state that changes little from place to place.** -/
theorem square_costs {m δ : ℝ} (hm : 0 ≤ m) {v : S} (one : ‖v‖ = 1) (slow : ∀ a, ‖far (hop a) v - v‖ ≤ δ) : (bill (square m) v).re ≤ m ^ 2 + (12 * m + 576) * δ ^ 2 := by
  have d0 : 0 ≤ δ := (norm_nonneg _).trans (slow 0)
  have both : ∀ a, ‖(far (hop a) - far (-hop a)) v‖ ≤ 2 * δ := fun a => by
    have : (far (hop a) - far (-hop a)) v = (far (hop a) v - v) - (far (-hop a) v - v) := by rw [sub_apply]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [back_change]; linarith [slow a]
  have mv : ∀ j, ‖move j v‖ ≤ 12 * δ := fun j => by
    rw [move, smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul, _root_.sum_apply]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => (?_ : _ ≤ 2 * δ)).trans_eq (by simp; ring))
    rw [smul_apply, norm_smul, Complex.norm_real]
    exact (mul_le_mul (part_le a j) (both a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ev : ‖even v‖ ≤ 12 * δ := by
    rw [even, _root_.sum_apply]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => (?_ : _ ≤ 2 * δ)).trans_eq (by simp; ring))
    have : ((2 : ℂ) • (1 : S →L[ℂ] S) - far (hop a) - far (-hop a)) v = -((far (hop a) v - v) + (far (-hop a) v - v)) := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, two_smul]; abel
    rw [this, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [back_change]; linarith [slow a]
  have q : ∀ {x : ℝ}, 0 ≤ x → x ≤ 12 * δ → x ^ 2 ≤ 144 * δ ^ 2 := fun h0 h => by nlinarith
  rw [square_bill, lift_square, one]
  have s1 : ∑ j, ‖move j v‖ ^ 2 ≤ 3 * (144 * δ ^ 2) := (sum_le_sum fun j _ => q (norm_nonneg _) (mv j)).trans_eq (by simp)
  have s2 : ∑ a, ‖far (hop a) v - v‖ ^ 2 ≤ 6 * δ ^ 2 := (sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (slow a) 2).trans_eq (by simp)
  have s3 := q (norm_nonneg _) ev
  have s4 := mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ 2 * m)
  linarith

/-! ## The rate -/

/-- A square that is at least `m²` has a root that is at least `m`. -/
theorem root_there {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K} (selfT : IsSelfAdjoint T) {m : ℝ} (hm : 0 ≤ m) (least : ∀ v, m ^ 2 * ‖v‖ ^ 2 ≤ (bill T v).re) :
    ∃ R : K →L[ℂ] K, IsSelfAdjoint R ∧ R * R = T ∧ ∀ v, m * ‖v‖ ^ 2 ≤ (bill R v).re := by
  have cone : ∀ {A : K →L[ℂ] K}, IsSelfAdjoint A → (∀ v, 0 ≤ (bill A v).re) → 0 ≤ A := fun {A} h p => by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨h, fun v => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have := p v
    rwa [bill, ← inner_conj_symm, Complex.conj_re] at this
  have scalar : ∀ c : ℝ, IsSelfAdjoint ((c : ℂ) • (1 : K →L[ℂ] K)) := fun c => by
    rw [IsSelfAdjoint, st_smul, st_one, show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal _]
  have sb : ∀ (c : ℝ) (v : K), bill ((c : ℂ) • (1 : K →L[ℂ] K)) v = ((c * ‖v‖ ^ 2 : ℝ) : ℂ) := fun c v => by
    rw [bill, smul_apply, one_apply_eq_self, inner_smul_right, self_in]; push_cast; ring
  have sub : ∀ (A B : K →L[ℂ] K) (v : K), bill (A - B) v = bill A v - bill B v := fun A B v => by simp [bill, inner_sub_right]
  have m0 : 0 ≤ (m : ℂ) • (1 : K →L[ℂ] K) := cone (scalar m) fun v => by rw [sb, Complex.ofReal_re]; positivity
  have mm : ((m : ℂ) • (1 : K →L[ℂ] K)) * ((m : ℂ) • (1 : K →L[ℂ] K)) = ((m ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
    rw [smul_mul_smul_comm, one_mul]; congr 1; push_cast; ring
  have m2 : 0 ≤ ((m ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := cone (scalar _) fun v => by rw [sb, Complex.ofReal_re]; positivity
  have le : ((m ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ≤ T := by
    rw [← sub_nonneg]
    refine cone (selfT.sub (scalar _)) fun v => ?_
    rw [sub, sb, Complex.sub_re, Complex.ofReal_re]; linarith [least v]
  have root : CFC.sqrt (((m ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K)) = (m : ℂ) • (1 : K →L[ℂ] K) := (CFC.sqrt_eq_iff _ _ m2 m0).2 mm
  have up := CFC.sqrt_le_sqrt _ _ le
  rw [root] at up
  have R0 := CFC.sqrt_nonneg (T)
  have Rp := (ContinuousLinearMap.isPositive_def'.1 ((ContinuousLinearMap.nonneg_iff_isPositive).1 R0)).1
  refine ⟨CFC.sqrt (T), Rp, CFC.sqrt_mul_sqrt_self _ (m2.trans le), fun v => ?_⟩
  have p := (ContinuousLinearMap.isPositive_def'.1 (ContinuousLinearMap.le_def.1 up)).2 v
  rw [ContinuousLinearMap.reApplyInnerSelf_apply] at p
  have : 0 ≤ (bill (CFC.sqrt (T) - (m : ℂ) • (1 : K →L[ℂ] K)) v).re := by
    rw [bill, ← inner_conj_symm, Complex.conj_re]; exact p
  rw [sub, sb, Complex.sub_re, Complex.ofReal_re] at this
  linarith

/-- **There is a rate with this square, and it is at least the mass.** -/
theorem rate_there {m : ℝ} (hm : 0 ≤ m) : ∃ R : S →L[ℂ] S, IsSelfAdjoint R ∧ R * R = square m ∧ ∀ v, m * ‖v‖ ^ 2 ≤ (bill R v).re := by
  refine root_there ?_ hm (square_least hm)
  change star (square m) = square m
  rw [square, st_add, st_sum, st_mul, lift_self]
  congr 1; exact sum_congr rfl fun j _ => by rw [st_mul, move_self]

/-- **The rate costs no more than its square does.** -/
theorem root_costs {m : ℝ} (hm : 0 < m) {R : S →L[ℂ] S} (h : IsSelfAdjoint R) (v : S) : (bill R v).re ≤ ((bill (R * R) v).re + m ^ 2 * ‖v‖ ^ 2) / (2 * m) := by
  have s := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h) v v
  change inner ℂ (R v) v = bill R v at s
  have e : ((‖R v - (m : ℂ) • v‖ ^ 2 : ℝ) : ℂ) = bill (R * R) v - 2 * m * bill R v + ((m ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [twice_is h, ← self_in, ← self_in]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, s, self_in]
    change _ - _ * bill R v - _ = _
    push_cast; ring
  have r := congrArg Complex.re e
  rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, show (2 : ℂ) * m = ((2 * m : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at r
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖R v - (m : ℂ) • v‖]

/-! ## A wide state -/

/-- Along one axis: `u` to the power of the distance. -/
def fall (u : ℝ) (k : ℤ) : ℝ := u ^ k.natAbs

theorem fall_sum {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : HasSum (fall u) ((1 + u) / (1 - u)) := by
  have g := hasSum_geometric_of_lt_one h0.le h1
  have a : HasSum (fun n : ℕ => fall u n) (1 - u)⁻¹ := by simpa [fall] using g
  have b : HasSum (fun n : ℕ => fall u (-(n + 1 : ℤ))) (u * (1 - u)⁻¹) := by
    have e : ∀ n : ℕ, fall u (-(n + 1 : ℤ)) = u * u ^ n := fun n => by
      have : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
      rw [fall, this, pow_succ]; ring
    simp_rw [e]; exact g.mul_left u
  have := a.of_nat_of_neg_add_one b
  convert this using 1
  have : 1 - u ≠ 0 := (sub_pos.2 h1).ne'
  field_simp

/-- In space. -/
def cloud (u : ℝ) (p : Place) : ℝ := fall u p.1 * (fall u p.2.1 * fall u p.2.2)

/-- The number of steps from the centre. -/
def steps (p : Place) : ℕ := p.1.natAbs + (p.2.1.natAbs + p.2.2.natAbs)

/-- A move changes the number of steps by no more than its own. -/
theorem steps_near (p r : Place) : |(steps (p + r) : ℤ) - steps p| ≤ steps r := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨a, b, c⟩ := r
  simp only [steps, Prod.mk_add_mk, abs_le]
  omega

theorem cloud_is (u : ℝ) (p : Place) : cloud u p = u ^ steps p := by unfold cloud fall steps; rw [pow_add, pow_add]

theorem cloud_sum {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : HasSum (cloud u) (((1 + u) / (1 - u)) ^ 3) := by
  have f := fall_sum h0 h1
  have n : ∀ k, 0 ≤ fall u k := fun k => pow_nonneg h0.le _
  have two : HasSum (fun p : ℤ × ℤ => fall u p.1 * fall u p.2) (((1 + u) / (1 - u)) * ((1 + u) / (1 - u))) := f.mul f (f.summable.mul_of_nonneg f.summable n n)
  have := f.mul two (f.summable.mul_of_nonneg two.summable n fun p => mul_nonneg (n _) (n _))
  rw [show ((1 + u) / (1 - u)) ^ 3 = (1 + u) / (1 - u) * ((1 + u) / (1 - u) * ((1 + u) / (1 - u))) by ring]
  exact this

/-- One root is wider than the other, by eight at most. -/
theorem wider {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : ((1 + u) / (1 - u)) ^ 3 ≤ 8 * ((1 + u ^ 2) / (1 - u ^ 2)) ^ 3 := by
  have a : 0 < 1 - u := sub_pos.2 h1
  have b : 0 < 1 - u ^ 2 := by nlinarith
  have c : (1 + u) / (1 - u) ≤ 2 * ((1 + u ^ 2) / (1 - u ^ 2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ a b]
    nlinarith [mul_nonneg a.le (sq_nonneg (1 - u))]
  calc _ ≤ (2 * ((1 + u ^ 2) / (1 - u ^ 2))) ^ 3 := pow_le_pow_left₀ (by positivity) c 3
    _ = _ := by ring

section Wide
variable {L : ℝ} (hL : 1 ≤ L)
include hL

/-- The part that is left after one step. -/
theorem left_over : 0 < Real.exp (-(1 / L)) ∧ Real.exp (-(1 / L)) < 1 := by
  have : 0 < 1 / L := by positivity
  exact ⟨Real.exp_pos _, by simpa using Real.exp_lt_exp.2 (show -(1 / L) < 0 by linarith)⟩

theorem wide_fits : Memℓp (fun p : Place => ((cloud (Real.exp (-(1 / L))) p : ℝ) : ℂ)) 2 := by
  obtain ⟨u0, u1⟩ := left_over hL
  refine memℓp_gen ?_
  have := (cloud_sum (u := Real.exp (-(1 / L)) ^ 2) (by positivity) (by nlinarith)).summable
  refine this.congr fun p => ?_
  have e : ‖((cloud (Real.exp (-(1 / L))) p : ℝ) : ℂ)‖ = cloud (Real.exp (-(1 / L))) p := by rw [Complex.norm_real, Real.norm_of_nonneg]; rw [cloud_is]; positivity
  rw [e, cloud_is, cloud_is, ← pow_mul, mul_comm, pow_mul]; simp

/-- **The wide state.** -/
def widely : S := ⟨_, wide_fits hL⟩

theorem widely_sq (p : Place) : ‖widely hL p‖ ^ 2 = cloud (Real.exp (-(1 / L)) ^ 2) p := by
  change ‖((cloud (Real.exp (-(1 / L))) p : ℝ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, cloud_is, cloud_is, ← pow_mul, ← pow_mul, mul_comm]

theorem widely_norm : ‖widely hL‖ ^ 2 = ((1 + Real.exp (-(1 / L)) ^ 2) / (1 - Real.exp (-(1 / L)) ^ 2)) ^ 3 := by
  obtain ⟨u0, u1⟩ := left_over hL
  rw [sq_norm]
  simp_rw [widely_sq]
  exact (cloud_sum (by positivity) (by nlinarith)).tsum_eq

theorem widely_pos : 0 < ‖widely hL‖ ^ 2 := by
  obtain ⟨u0, u1⟩ := left_over hL
  rw [widely_norm]
  have : 0 < 1 - Real.exp (-(1 / L)) ^ 2 := by nlinarith
  positivity

/-- **It changes little from place to place.** -/
theorem wide_changes (a : Fin 6) : ‖far (hop a) (widely hL) - widely hL‖ ≤ 16 / L * ‖widely hL‖ := by
  have L0 : 0 < L := by linarith
  have pt : ∀ p, ‖(far (hop a) (widely hL) - widely hL) p‖ ≤ 16 / L * ‖widely hL p‖ := fun p => by
    have near : |(steps (p + hop a) : ℝ) - steps p| ≤ 2 := by
      have two : (steps (hop a) : ℤ) = 2 := by revert a; decide
      have := steps_near p (hop a)
      rw [two] at this
      exact_mod_cast this
    set c := cloud (Real.exp (-(1 / L))) with hc
    have ce : ∀ q, c q = Real.exp (-(steps q / L)) := fun q => by rw [hc, cloud_is, ← Real.exp_nat_mul]; congr 1; ring
    change ‖((c (p + hop a) : ℝ) : ℂ) - ((c p : ℝ) : ℂ)‖ ≤ 16 / L * ‖((c p : ℝ) : ℂ)‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < c p by rw [ce]; positivity)]
    have q : c (p + hop a) = c p * Real.exp (-(((steps (p + hop a) : ℝ) - steps p) / L)) := by rw [ce, ce, ← Real.exp_add]; congr 1; ring
    set t := -(((steps (p + hop a) : ℝ) - steps p) / L) with ht
    have t2 : |t| ≤ 2 / L := by rw [ht, abs_neg, abs_div, abs_of_pos L0]; exact div_le_div_of_nonneg_right near L0.le
    have t3 : |t| ≤ 2 := t2.trans ((div_le_iff₀ L0).2 (by linarith))
    have grow : |Real.exp t - 1| ≤ 8 * |t| := by
      have e2 : Real.exp 2 ≤ 8 := by
        have := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have up := Real.add_one_le_exp t
      have dn := Real.add_one_le_exp (-t)
      have m : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have b : Real.exp t ≤ 8 := (Real.exp_le_exp.2 ((le_abs_self t).trans t3)).trans e2
      rw [abs_le]
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]; constructor <;> nlinarith [Real.exp_pos t]
      · rw [abs_of_nonpos h]
        have : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 h
        constructor <;> linarith
    rw [q, show c p * Real.exp t - c p = c p * (Real.exp t - 1) by ring, abs_mul, abs_of_pos (show 0 < c p by rw [ce]; positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right (grow.trans ?_) (by rw [ce]; positivity)
    calc 8 * |t| ≤ 8 * (2 / L) := by linarith
      _ = 16 / L := by ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, sq_norm, sq_norm, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun p => ?_) (sq_sum _) ((sq_sum _).mul_left _)
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (pt p) 2

/-- **It is near enough**: the mean of one over the distance. -/
theorem wide_mean : ‖widely hL‖ ^ 2 / (9 * L) ≤ ∑' p, (1 / (1 + (steps p : ℝ))) * ‖widely hL p‖ ^ 2 := by
  have L0 : 0 < L := by linarith
  obtain ⟨u0, u1⟩ := left_over hL
  have q0 := sq_sum (widely hL)
  have cs := cloud_sum u0 u1
  -- the mean distance is at most eight widths
  have pt : ∀ p, (steps p : ℝ) * ‖widely hL p‖ ^ 2 ≤ L * cloud (Real.exp (-(1 / L))) p := fun p => by
    rw [widely_sq, cloud_is, cloud_is, ← pow_mul, mul_comm 2, pow_mul, sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp ((steps p : ℝ) / L)
    have m : Real.exp ((steps p : ℝ) / L) * Real.exp (steps p * -(1 / L)) = 1 := by rw [← Real.exp_add]; simp; ring
    have e : (steps p : ℝ) ≤ L * Real.exp ((steps p : ℝ) / L) := by
      have : (steps p : ℝ) / L ≤ Real.exp ((steps p : ℝ) / L) := by linarith
      rw [div_le_iff₀ L0] at this; linarith
    calc (steps p : ℝ) * Real.exp (steps p * -(1 / L)) ≤ L * Real.exp ((steps p : ℝ) / L) * Real.exp (steps p * -(1 / L)) := mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
      _ = L := by rw [mul_assoc, m, mul_one]
  have ds : Summable fun p => (steps p : ℝ) * ‖widely hL p‖ ^ 2 := .of_nonneg_of_le (fun p => by positivity) pt (cs.summable.mul_left L)
  have far_ : ∑' p, (steps p : ℝ) * ‖widely hL p‖ ^ 2 ≤ 8 * L * ‖widely hL‖ ^ 2 := by
    refine (ds.tsum_le_tsum pt (cs.summable.mul_left L)).trans ?_
    rw [tsum_mul_left, cs.tsum_eq, widely_norm]
    nlinarith [mul_le_mul_of_nonneg_left (wider u0 u1) L0.le]
  have tang : ∀ p, (2 / (9 * L) - (1 + (steps p : ℝ)) / (9 * L) ^ 2) * ‖widely hL p‖ ^ 2 ≤ 1 / (1 + (steps p : ℝ)) * ‖widely hL p‖ ^ 2 := fun p => by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have n : 0 < 1 + (steps p : ℝ) := by positivity
    rw [← sub_nonneg]
    have : 1 / (1 + (steps p : ℝ)) - (2 / (9 * L) - (1 + (steps p : ℝ)) / (9 * L) ^ 2) = (1 + (steps p : ℝ) - 9 * L) ^ 2 / ((1 + (steps p : ℝ)) * (9 * L) ^ 2) := by field_simp; ring
    rw [this]; positivity
  have ws : Summable fun p => 1 / (1 + (steps p : ℝ)) * ‖widely hL p‖ ^ 2 := .of_nonneg_of_le (fun p => by positivity) (fun p => by
    have : 1 / (1 + (steps p : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by have := Nat.cast_nonneg (α := ℝ) (steps p); linarith)
    nlinarith [sq_nonneg ‖widely hL p‖]) q0
  have split : ∀ p, (2 / (9 * L) - (1 + (steps p : ℝ)) / (9 * L) ^ 2) * ‖widely hL p‖ ^ 2 = (2 / (9 * L) - 1 / (9 * L) ^ 2) * ‖widely hL p‖ ^ 2 - 1 / (9 * L) ^ 2 * ((steps p : ℝ) * ‖widely hL p‖ ^ 2) := fun p => by ring
  have ls : Summable fun p => (2 / (9 * L) - (1 + (steps p : ℝ)) / (9 * L) ^ 2) * ‖widely hL p‖ ^ 2 := by
    simp_rw [split]; exact (q0.mul_left _).sub (ds.mul_left _)
  refine le_trans ?_ (ls.tsum_le_tsum tang ws)
  simp_rw [split]
  rw [(q0.mul_left _).tsum_sub (ds.mul_left _), tsum_mul_left, tsum_mul_left, ← sq_norm]
  have k : 1 / (9 * L) ^ 2 * ∑' p, (steps p : ℝ) * ‖widely hL p‖ ^ 2 ≤ 1 / (9 * L) ^ 2 * (8 * L * ‖widely hL‖ ^ 2) := mul_le_mul_of_nonneg_left far_ (by positivity)
  have g : ‖widely hL‖ ^ 2 / (9 * L) ≤ (2 / (9 * L) - 1 / (9 * L) ^ 2) * ‖widely hL‖ ^ 2 - 1 / (9 * L) ^ 2 * (8 * L * ‖widely hL‖ ^ 2) := by
    have : (2 / (9 * L) - 1 / (9 * L) ^ 2) * ‖widely hL‖ ^ 2 - 1 / (9 * L) ^ 2 * (8 * L * ‖widely hL‖ ^ 2) - ‖widely hL‖ ^ 2 / (9 * L) = (L - 1) * ‖widely hL‖ ^ 2 / (9 * L) ^ 2 := by field_simp; ring
    have h : 0 ≤ (L - 1) * ‖widely hL‖ ^ 2 / (9 * L) ^ 2 := by have := sub_nonneg.2 hL; positivity
    linarith
  linarith
end Wide

/-- **Two records of any mass, with any saving that falls off as one over the distance, have a bound state.** `R` is the rate of one record of matter in space, and the pair has it twice. `s` can be as small as one likes. -/
theorem matter_bound {m : ℝ} (hm : 0 < m) {R : S →L[ℂ] S} (self : IsSelfAdjoint R) (root : R * R = square m) (least : ∀ v, m * ‖v‖ ^ 2 ≤ (bill R v).re)
    (w : Place → ℝ) {B : ℝ} (top : ∀ p, |w p| ≤ B) (fades : Tendsto w cofinite (𝓝 0)) {s : ℝ} (hs : 0 < s) (slowly : ∀ p, s / (1 + steps p) ≤ w p) :
    ∃ φ : S, ∃ level : ℝ, ‖φ‖ = 1 ∧ level < 2 * m ∧ (∀ t, turn ((2 : ℂ) • R - saving w top) t φ = Complex.exp (-(t * level) * Complex.I) • φ) ∧ 2 * m - level ≤ (bill (saving w top) φ).re := by
  have two : ∀ v, bill ((2 : ℂ) • R) v = 2 * bill R v := fun v => by rw [bill, smul_apply, inner_smul_right]; rfl
  have self2 : IsSelfAdjoint ((2 : ℂ) • R) := by
    change star ((2 : ℂ) • R) = _
    rw [st_smul, show star R = R from self]; congr 1; simp
  have re2 : ∀ v, (bill ((2 : ℂ) • R) v).re = 2 * (bill R v).re := fun v => by
    rw [two, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  refine wide_pair (A := (12 * m + 576) * 256 / m) (s := s / 9) self2 (least := 2 * m) (fun v => by rw [re2]; linarith [least v]) w top fades (by positivity) (by positivity) fun L hL => ?_
  have L0 : 0 < L := by linarith
  have P := widely_pos hL
  have P' : 0 < ‖widely hL‖ := by by_contra h; rw [le_antisymm (not_lt.1 h) (norm_nonneg _)] at P; norm_num at P
  let c : ℂ := ((‖widely hL‖⁻¹ : ℝ) : ℂ)
  have cn : ‖c‖ = ‖widely hL‖⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have one : ‖c • widely hL‖ = 1 := by rw [norm_smul, cn, inv_mul_cancel₀ P'.ne']
  refine ⟨c • widely hL, one, ?_, ?_⟩
  · have slow : ∀ a, ‖far (hop a) (c • widely hL) - c • widely hL‖ ≤ 16 / L := fun a => by
      rw [map_smul, ← smul_sub, norm_smul, cn, inv_mul_le_iff₀ P']
      linarith [wide_changes hL a]
    have q := square_costs hm.le one slow
    have r := root_costs hm self (c • widely hL)
    rw [root, one] at r
    rw [re2]
    have e : 2 * ((m ^ 2 + (12 * m + 576) * (16 / L) ^ 2 + m ^ 2 * 1 ^ 2) / (2 * m)) = 2 * m + (12 * m + 576) * 256 / m / L ^ 2 := by field_simp; ring
    rw [← e]
    have : (bill (square m) (c • widely hL)).re + m ^ 2 * 1 ^ 2 ≤ m ^ 2 + (12 * m + 576) * (16 / L) ^ 2 + m ^ 2 * 1 ^ 2 := by linarith
    linarith [r.trans (div_le_div_of_nonneg_right this (by positivity : 0 ≤ 2 * m))]
  · have e : bill (saving w top) (c • widely hL) = ((‖widely hL‖⁻¹ ^ 2 * ∑' p, w p * ‖widely hL p‖ ^ 2 : ℝ) : ℂ) := by
      have a : bill (saving w top) (c • widely hL) = (starRingEnd ℂ) c * c * bill (saving w top) (widely hL) := by simp only [bill, map_smul, inner_smul_left, inner_smul_right]; ring
      have b : bill (saving w top) (widely hL) = ((∑' p, w p * ‖widely hL p‖ ^ 2 : ℝ) : ℂ) := by
        rw [bill, saving_bill, Complex.ofReal_tsum]
        refine tsum_congr fun p => ?_
        rw [Complex.mul_conj']; push_cast; rfl
      rw [a, b, Complex.conj_mul', cn]; push_cast; ring
    rw [e, Complex.ofReal_re]
    have ws : Summable fun p => w p * ‖widely hL p‖ ^ 2 := by
      refine .of_norm_bounded ((sq_sum (widely hL)).mul_left B) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖widely hL p‖)]
      exact mul_le_mul_of_nonneg_right (top p) (by positivity)
    have ns : Summable fun p => 1 / (1 + (steps p : ℝ)) * ‖widely hL p‖ ^ 2 := .of_nonneg_of_le (fun p => by positivity) (fun p => by
      have : 1 / (1 + (steps p : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by have := Nat.cast_nonneg (α := ℝ) (steps p); linarith)
      nlinarith [sq_nonneg ‖widely hL p‖]) (sq_sum (widely hL))
    have g : s * ∑' p, (1 / (1 + (steps p : ℝ))) * ‖widely hL p‖ ^ 2 ≤ ∑' p, w p * ‖widely hL p‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine (ns.mul_left s).tsum_le_tsum (fun p => ?_) ws
      rw [← mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_right (slowly p) (by positivity)
    have k := (mul_le_mul_of_nonneg_left (wide_mean hL) hs.le).trans g
    have f : s / 9 / L = ‖widely hL‖⁻¹ ^ 2 * (s * (‖widely hL‖ ^ 2 / (9 * L))) := by field_simp
    rw [f]
    exact mul_le_mul_of_nonneg_left k (by positivity)

end E8Transitions.WidePair
