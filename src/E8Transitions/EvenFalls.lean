import E8Transitions.RootHop

/-!
# What becomes of the even part of a hop when links are put together?

On one link of E8 the even part of a hop is as large as the odd one (`RootHop.even_forced`), and it acts as a hold. Here it is asked what a wave feels that is long beside a link.

* `even_small`: beyond the mass the even part is at most four times the square of the momentum. `odd_large`: the motion is at least `3√2` times the momentum.
* `falls`: **so the even part is less than `|k|` times the motion, and with `b` links put together it is less than `|k|/b` of it** (`grouped`). A quark on many short links feels its mass and no hold from the hop.

**And on the long link itself?** There the short waves are read together with the long ones, and this gives a new even part.
* `blind`: if the short links do not see a turn of the walls, then a reading of places taken together does not see it either.
* `turned`, `turns_back`: **let a long link have an even part that is only a number `r` added to what goes from place to place. Then there is a turn that it keeps exactly**, `Γ (1 − 2 r D)` in the place of `Γ`. So this even part is no hold.

**So a long link may not be given the hop of a short one.** With the hop of one link and its whole even part, a vacuum that is turned looks dear (`HadronAction.TurnedVacuum`), and this is of the links and not of the pair.

**By number** (`tools/nucleon_shell.py`, `R`): with a hop that keeps the turn a quark in a nucleon still keeps `0.96` to `0.99` of its spin at `n = 2.1` and `2.2`. **So the hold there is not from the even part. It is from the price of a long link**, which joins the walls of the filled waves by itself.

**Limits.** The hops are free: the phases of the links are flat. On rough links the mean hop is smaller, and what is left of the count at a place is a part of the mass `m`, which is put in. That the even part of a long link has the form of `turned` is a premise there.
-/

noncomputable section
namespace E8Transitions.EvenFalls
open Matrix Finset RootHop SilentLight

/-- How far a wave turns along each of the six links. -/
def along (k : Fin 3 → ℝ) (a : Fin 6) : ℝ := ∑ i, k i * six a i

/-- **The six links see each direction alike.** -/
theorem alike (k : Fin 3 → ℝ) : ∑ a, along k a ^ 2 = 4 * ∑ i, k i ^ 2 := by
  simp [along, six, Fin.sum_univ_six, Fin.sum_univ_three]; ring

theorem even_small {c : ℝ} (hc : 0 ≤ c) (m : ℝ) (k : Fin 3 → ℝ) : 0 ≤ lift c m k - c * m ∧ lift c m k - c * m ≤ 4 * c * ∑ i, k i ^ 2 := by
  constructor
  · linarith [lift_least (m := m) hc k]
  · have e : lift c m k - c * m = c * ∑ a, 2 * (1 - Real.cos (along k a)) := by unfold lift along; ring
    rw [e, show 4 * c * ∑ i, k i ^ 2 = c * ∑ a, along k a ^ 2 by rw [alike]; ring]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) hc
    linarith [Real.one_sub_sq_div_two_le_cos (x := along k a)]

theorem sin_low {x : ℝ} (h : |x| ≤ 1) : 3 / 4 * x ^ 2 ≤ Real.sin x * x := by
  have pos {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 3 / 4 * y ^ 2 ≤ Real.sin y * y := by
    rcases h0.eq_or_lt with e | h0
    · simp [← e]
    · have s := Real.sin_gt_sub_cube h0
      have : 3 / 4 * y ≤ Real.sin y := by nlinarith [mul_pos h0 h0, mul_nonneg h0.le (by nlinarith : (0:ℝ) ≤ 1 - y ^ 2)]
      nlinarith
  rcases le_total 0 x with p | p
  · exact pos p ((le_abs_self x).trans h)
  · have := pos (y := -x) (by linarith) ((neg_le_abs x).trans h)
    rw [Real.sin_neg] at this; linarith [this, neg_sq x, neg_mul_neg (Real.sin x) x]

theorem odd_large {c : ℝ} (hc : 0 ≤ c) {k : Fin 3 → ℝ} (long : ∀ a, |along k a| ≤ 1) : 6 * c * ∑ i, k i ^ 2 ≤ √2 * ∑ j, motion c k j * k j := by
  have e : √2 * ∑ j, motion c k j * k j = c * ∑ a, 2 * (Real.sin (along k a) * along k a) := by
    have s : √2 ≠ 0 := by positivity
    simp only [motion, along, Fin.sum_univ_six, Fin.sum_univ_three]
    field_simp; ring
  rw [e, show 6 * c * ∑ i, k i ^ 2 = c * ∑ a, 2 * (3 / 4 * along k a ^ 2) by rw [← mul_sum, ← mul_sum, alike]; ring]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by linarith [sin_low (long a)]) hc

/-- **The even part, beyond the mass, is less than the momentum times the motion.** -/
theorem falls {c : ℝ} (hc : 0 ≤ c) (m : ℝ) {k : Fin 3 → ℝ} (long : ∀ a, |along k a| ≤ 1) :
    (lift c m k - c * m) ^ 2 ≤ (∑ i, k i ^ 2) * ∑ j, motion c k j ^ 2 := by
  obtain ⟨a, b⟩ := even_small hc m k
  have o := odd_large hc long
  have cs := sum_mul_sq_le_sq_mul_sq univ (motion c k) k
  set K := ∑ i, k i ^ 2 with hK
  set S := ∑ j, motion c k j * k j
  set V := ∑ j, motion c k j ^ 2
  have K0 : 0 ≤ K := by positivity
  have V0 : 0 ≤ V := by positivity
  rcases K0.eq_or_lt with z | pos
  · rw [← z] at b ⊢; have : lift c m k - c * m = 0 := by linarith
    rw [this]; simp
  · have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have low : (6 * c * K) ^ 2 ≤ 2 * S ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) o 2
      rwa [mul_pow √2, sq2] at this
    have v : 18 * c ^ 2 * K ≤ V := by
      have : K * (18 * c ^ 2 * K) ≤ K * V := by nlinarith
      exact le_of_mul_le_mul_left this pos
    have u := pow_le_pow_left₀ a b 2
    have t : 0 ≤ c ^ 2 * K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left v K0, mul_nonneg K0 t]

/-- **With `b` links put together**: a wave with the momentum `k` on the long link has `k/b` on a short one. -/
theorem grouped {c b : ℝ} (hc : 0 ≤ c) (m : ℝ) {k : Fin 3 → ℝ} (long : ∀ a, |along (fun i => k i / b) a| ≤ 1) :
    (lift c m (fun i => k i / b) - c * m) ^ 2 ≤ (∑ i, k i ^ 2) / b ^ 2 * ∑ j, motion c (fun i => k i / b) j ^ 2 := by
  have h := falls hc m long
  simpa only [div_pow, ← sum_div] using h

/-! ## The long link -/

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **What reads places together does not see what they do not see.** -/
theorem blind {G Γ : Matrix ι ι ℂ} {Γ' : Matrix κ κ ℂ} {Q : Matrix κ ι ℂ} (q : Γ' * Q = Q * Γ) (hΓ : Γᴴ = Γ) (hΓ' : Γ'ᴴ = Γ') (h : Γ * G = -(G * Γ)) :
    Γ' * (Q * G * Qᴴ) = -(Q * G * Qᴴ * Γ') := by
  have q' : Qᴴ * Γ' = Γ * Qᴴ := by have := congrArg conjTranspose q; simpa [conjTranspose_mul, hΓ, hΓ'] using this
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, q, Matrix.mul_assoc Q Γ G, h, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc (Q * G) Qᴴ Γ', q']
  simp only [Matrix.mul_assoc]

/-- `S + r` goes from place to place, with `S` blind to the turn, and `D` is what it comes from. -/
theorem turned {S D Γ : Matrix ι ι ℂ} {r : ℂ} (h : Γ * S = -(S * Γ)) (left : D * (S + r • 1) = 1) (right : (S + r • 1) * D = 1) : Γ * D + D * Γ = (2 * r) • (D * Γ * D) := by
  have e : (S + r • 1) * Γ + Γ * (S + r • 1) = (2 * r) • Γ := by
    rw [add_mul, mul_add, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, two_mul, add_smul]; abel
  have k := congrArg (fun X => D * X * D) e
  rw [mul_smul_comm, smul_mul_assoc, mul_add D, add_mul _ _ D] at k
  rw [show D * ((S + r • 1) * Γ) * D = D * (S + r • 1) * (Γ * D) by simp only [mul_assoc], show D * (Γ * (S + r • 1)) * D = D * Γ * ((S + r • 1) * D) by simp only [mul_assoc], left, right, one_mul, mul_one] at k
  exact k

/-- **The turn that a long link keeps**, and it is a turn: done twice it does nothing. -/
theorem turns_back {D Γ : Matrix ι ι ℂ} {r : ℂ} (one : Γ * Γ = 1) (h : Γ * D + D * Γ = (2 * r) • (D * Γ * D)) :
    Γ * D + D * (Γ * (1 - (2 * r) • D)) = 0 ∧ (Γ * (1 - (2 * r) • D)) * (Γ * (1 - (2 * r) • D)) = 1 := by
  constructor
  · rw [mul_sub, mul_one, mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc D, ← h]; abel
  · have e : Γ * D * Γ + D = (2 * r) • (Γ * D * Γ * D) := by
      have := congrArg (fun X => Γ * X) h
      simp only [mul_add, mul_smul_comm, ← mul_assoc, one, one_mul] at this
      rw [add_comm]; exact this
    calc _ = Γ * Γ - (2 * r) • (Γ * Γ * D) - (2 * r) • (Γ * D * Γ - (2 * r) • (Γ * D * Γ * D)) := by
          simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]; abel
      _ = _ := by rw [← e, one, one_mul]; simp
end

end E8Transitions.EvenFalls
