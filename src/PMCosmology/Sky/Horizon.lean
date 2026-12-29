import PMCosmology.Sky.Ceiling
import PMCosmology.Sky.Neighbours
import E8Action.CapacityMetric

/-!
# Can E8 hold a push?

A push is the constant `Λ > 0` of the growth law. `Ceiling` left it out because distances are tame. That holds for a push **for good**, and with a clock that does not run slower without end. So it does not say that there is no push now. This module asks what our own gravity says.

**The clocks are counted already.** `own_law`: a thing that falls freely in the metric of a load `K/ν = N/(3r) + Λr²/3` obeys, in its own time, the law of `OneLaw`. The slowing of clocks by matter is in that law, with nothing left over. So as matter thins out, its clocks give no new growth.

**What a push is on E8.** With no matter it is a used capacity `K/ν = h² r²`, with `h² = Λ/3` (`free_is_load`): a site uses more, the farther away it is.
* `own_rate`: a thing that falls in it goes away at the constant rate `h` in its own time. `tame`: and yet its distance is tame. So **tame distances alone do not exclude a push.**
* `no_floor`: its clock gets slower than each bound. A site with finitely many contents has a slowest clock (`WaysToGrow.few_readings`). So a push does not last for good. It could last for a time.

**What excludes it: the capacity of a site is finite.** In the field law a push is one amount `c` by which `K` lies below the mean of its six neighbours, the same at each empty site.
* `push_is_even`: `ν h²` in hops. `walk`: the mean of `K` over the walks of `n` hops then grows by `c` for each hop. `no_even_push`: `K` is between `0` and `ν`, so **`c = 0`.** This is for each lattice, closed or not. `no_push_below`: also `c ≤ 0` if it lies below by at least `c` at each site. So matter that is thinner than the push everywhere does not help.
* `push_radius`: **and on the cubic lattice a push of the rate `h` reaches no farther than `1/h`.** Within that distance of each place there must be a site where it does not hold. `push_reached`: the bound is reached at one hop. So a push for the sky would need full sites, or a law that fails, that near to everyone.
* It does not matter if `K` is seen from one place or from another: the theorem holds for each centre by itself.
* What a closed lattice does add is the mean of the load, and it never pushes (`Neighbours.never_pushes`).

**This is for a field at rest.** A stretch that is the same at all places and goes on in time passes these theorems (`even_load_free`). `EvenSky` has its law.

**A field that changes with time in a pattern is no way out.** The part of gravity that reads the load has no difference in time (`MovingPull.load_now`), and the pull has no wave of its own (`no_scalar_wave`). So the theorems here hold at each tick, for small ripples. For an even sky of any size the exact laws are `Growth.expansion_law` and `own_law`, with one `Λ` for all time.

**Premises.** The field law at each site, with one `Λ` for all sites. The used capacity is between `0` and `ν`. The static metric of `E8Action.CapacityMetric`.
-/

noncomputable section
open Filter Topology Finset
namespace PMCosmology.Horizon
open E8Transitions

/-- The free share of capacity at the distance `r`. It is the rate of the clock there, squared as in `g_tt`, and the speed of light along the radius. -/
def free (h r : ℝ) : ℝ := 1 - h ^ 2 * r ^ 2

/-- This is the load that gravity leaves free, `K = ν Λ r²/3`. -/
theorem free_is_load {ν Λ h : ℝ} (hν : ν ≠ 0) (e : h ^ 2 = Λ / 3) (r : ℝ) : E8Action.WeakField.clockSpeed ν (ν * (0 / r + Λ * r ^ 2 / 3)) = free h r := by
  unfold E8Action.WeakField.clockSpeed free; rw [e, zero_div, zero_add]; field_simp

/-- The distance after `t` ticks. -/
def place (h t : ℝ) : ℝ := Real.exp (h * t) / (h * √(1 + Real.exp (2 * h * t)))

/-- Its own time. -/
def own (h t : ℝ) : ℝ := t - Real.log (1 + Real.exp (2 * h * t)) / (2 * h)

variable {h : ℝ}

theorem square (hh : 0 < h) (t : ℝ) : h ^ 2 * place h t ^ 2 = Real.exp (2 * h * t) / (1 + Real.exp (2 * h * t)) := by
  have p : 0 < 1 + Real.exp (2 * h * t) := by positivity
  rw [place, div_pow, mul_pow, Real.sq_sqrt p.le, ← Real.exp_nat_mul]
  push_cast
  rw [← mul_assoc]
  field_simp

theorem free_at (hh : 0 < h) (t : ℝ) : free h (place h t) = 1 / (1 + Real.exp (2 * h * t)) := by
  have p : 0 < 1 + Real.exp (2 * h * t) := by positivity
  rw [free, square hh]; field_simp; ring

/-- **It never passes `1/h`.** -/
theorem inside (hh : 0 < h) (t : ℝ) : 0 < place h t ∧ place h t < 1 / h := by
  have p : 0 < place h t := by unfold place; positivity
  refine ⟨p, ?_⟩
  have f : 0 < free h (place h t) := by rw [free_at hh]; positivity
  unfold free at f
  rw [lt_div_iff₀ hh]
  nlinarith [mul_pos p hh]

/-- **So it is tame.** -/
theorem tame (hh : 0 < h) (t₀ : ℝ) : Ceiling.Tame (place h) t₀ := ⟨1 / h, 0, fun t _ => by simpa using (inside hh t).2.le⟩

/-- **In its own time it grows by a fixed share.** -/
theorem own_rate (hh : 0 < h) (t : ℝ) : place h t = Real.exp (h * own h t) / h := by
  have p : 0 < 1 + Real.exp (2 * h * t) := by positivity
  have e : h * own h t = h * t - Real.log (1 + Real.exp (2 * h * t)) / 2 := by unfold own; field_simp
  rw [e, Real.exp_sub, ← Real.log_sqrt p.le, Real.exp_log (Real.sqrt_pos.2 p), place]
  field_simp

/-- **The own time goes at the free share**, for each tick. -/
theorem own_deriv (hh : 0 < h) (t : ℝ) : HasDerivAt (own h) (free h (place h t)) t := by
  have p : 0 < 1 + Real.exp (2 * h * t) := by positivity
  have e : HasDerivAt (fun t => 1 + Real.exp (2 * h * t)) (Real.exp (2 * h * t) * (2 * h)) t := by
    simpa using (((hasDerivAt_id' t).const_mul (2 * h)).exp).const_add 1
  refine ((hasDerivAt_id' t).fun_sub ((e.log p.ne').div_const (2 * h))).congr_deriv ?_
  rw [free_at hh]; field_simp; ring

theorem place_deriv (hh : 0 < h) (t : ℝ) : HasDerivAt (place h) (h * place h t * free h (place h t)) t := by
  have d := (((own_deriv hh t).const_mul h).exp).div_const h
  have q : Real.exp (h * own h t) = h * place h t := by rw [own_rate hh t]; field_simp
  have e : (fun t => Real.exp (h * own h t) / h) = place h := (funext (own_rate hh)).symm
  rw [e] at d
  refine d.congr_deriv ?_
  rw [q]; field_simp

/-- **It is slower than light at its place.** -/
theorem slower (hh : 0 < h) (t : ℝ) : h * place h t * free h (place h t) < free h (place h t) := by
  have f : 0 < free h (place h t) := by rw [free_at hh]; positivity
  have a := (lt_div_iff₀ hh).1 (inside hh t).2
  nlinarith

/-- **In its own time it is pushed**, by the rule with `Λ = 3 h²` and no matter. `x` is the distance at the own time `τ`. -/
theorem pushed (hh : 0 < h) : OneLaw.Falls (fun τ => Real.exp (h * τ) / h) (fun τ => Real.exp (h * τ)) 0 (3 * h ^ 2) 0 := by
  have e (τ : ℝ) : HasDerivAt (fun τ => Real.exp (h * τ)) (Real.exp (h * τ) * h) τ := by simpa using ((hasDerivAt_id' τ).const_mul h).exp
  refine ⟨fun τ _ => by positivity, fun τ _ => ((e τ).div_const h).congr_deriv (by field_simp), fun τ _ => (e τ).congr_deriv ?_⟩
  unfold Differences.patch; field_simp; ring

/-- **Its own time ends.** However many ticks go by, it stays below zero. -/
theorem own_ends (hh : 0 < h) (t : ℝ) : own h t < 0 := by
  have a := (inside hh t).2
  rw [own_rate hh, div_lt_div_iff_of_pos_right hh, Real.exp_lt_one_iff] at a
  exact (pos_iff_neg_of_mul_neg a).1 hh

/-- **Its clock has no floor.** It gets slower than each rate `c > 0`, and stays slower. -/
theorem no_floor (hh : 0 < h) {c : ℝ} (hc : 0 < c) : ∀ᶠ t in atTop, free h (place h t) < c := by
  have g : Tendsto (fun t : ℝ => Real.exp (2 * h * t)) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [g.eventually_gt_atTop (1 / c)] with t ht
  rw [free_at hh, div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hc).1 ht
  nlinarith

/-! ## The clocks are counted already -/

/-- **The growth law is the law of own clocks in our gravity.** `u` is the tick for each unit of own time and `v` the speed in own time. Own time gives `f u² − v²/f = 1`, and a static field keeps `f u = e`. Then `e² − 1` is the energy of `OneLaw`. -/
theorem own_law {ν N Λ r u v e : ℝ} (hν : ν ≠ 0) (hr : r ≠ 0) (hf : E8Action.WeakField.clockSpeed ν (ν * (N / 3 / r + Λ * r ^ 2 / 3)) ≠ 0)
    (own : E8Action.WeakField.clockSpeed ν (ν * (N / 3 / r + Λ * r ^ 2 / 3)) * u ^ 2 - v ^ 2 / E8Action.WeakField.clockSpeed ν (ν * (N / 3 / r + Λ * r ^ 2 / 3)) = 1)
    (kept : E8Action.WeakField.clockSpeed ν (ν * (N / 3 / r + Λ * r ^ 2 / 3)) * u = e) : OneLaw.energy N Λ r v = e ^ 2 - 1 := by
  have q : E8Action.WeakField.clockSpeed ν (ν * (N / 3 / r + Λ * r ^ 2 / 3)) = 1 - (N / (3 * r) + Λ * r ^ 2 / 3) := by
    unfold E8Action.WeakField.clockSpeed; field_simp
  set f := E8Action.WeakField.clockSpeed ν (ν * (N / 3 / r + Λ * r ^ 2 / 3))
  have k : v ^ 2 = e ^ 2 - f := by
    rw [← kept]; field_simp at own; linarith
  unfold OneLaw.energy; rw [k, q]; ring

/-! ## A finite capacity holds no push -/

variable {X : Type*}

/-- The mean of a field over the six neighbours. -/
def mean (e : Fin 3 → Equiv.Perm X) (K : X → ℝ) (x : X) : ℝ := (∑ i, (K (e i x) + K ((e i).symm x))) / 6

theorem mean_mono (e : Fin 3 → Equiv.Perm X) {K L : X → ℝ} (h : ∀ x, K x ≤ L x) (x : X) : mean e K x ≤ mean e L x := by
  unfold mean
  have := sum_le_sum fun (i : Fin 3) (_ : i ∈ univ) => add_le_add (h (e i x)) (h ((e i).symm x))
  linarith

theorem mean_add (e : Fin 3 → Equiv.Perm X) (K : X → ℝ) (c : ℝ) (x : X) : mean e (fun y => K y + c) x = mean e K x + c := by
  simp only [mean, Fin.sum_univ_three]; ring

/-- The mean of a bounded field stays below the bound, for walks of each number of hops. -/
theorem mean_le (e : Fin 3 → Equiv.Perm X) {K : X → ℝ} {B : ℝ} (h : ∀ x, K x ≤ B) (n : ℕ) (x : X) : (mean e)^[n] K x ≤ B := by
  induction n generalizing K with
  | zero => exact h x
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih fun y => (mean_mono e (L := fun _ => B) h y).trans (le_of_eq ?_)
    simp only [mean, Fin.sum_univ_three]; ring

/-- **Each hop of the walk adds the push.** -/
theorem walk (e : Fin 3 → Equiv.Perm X) {K : X → ℝ} {c : ℝ} (h : ∀ x, K x + c ≤ mean e K x) (n : ℕ) (x : X) : K x + n * c ≤ (mean e)^[n] K x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have a := mean_mono e ih x
    rw [mean_add] at a
    push_cast; linarith [h x]

/-- **A finite capacity holds no push.** If the used capacity has a top, it cannot lie below the mean of its neighbours by a fixed amount at each site. The lattice may be closed or not. -/
theorem no_push_below (e : Fin 3 → Equiv.Perm X) {K : X → ℝ} {B c : ℝ} [Nonempty X] (top : ∀ x, K x ≤ B) (h : ∀ x, K x + c ≤ mean e K x) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - K x) / c)
  have a := (div_lt_iff₀ hc).1 hn
  linarith [walk e h n x, mean_le e top n x]

/-- **No even push**, in either sense: with the capacity between `0` and `ν`, a second difference that is the same at each site is zero. -/
theorem no_even_push (e : Fin 3 → Equiv.Perm X) {K : X → ℝ} {ν c : ℝ} [Nonempty X] (low : ∀ x, 0 ≤ K x) (top : ∀ x, K x ≤ ν) (h : ∀ x, mean e K x = K x + c) : c = 0 := by
  refine le_antisymm (no_push_below e top fun x => (h x).ge) ?_
  have := no_push_below e (K := fun x => -K x) (B := 0) (c := -c) (fun x => by linarith [low x]) fun x => by
    have := h x
    simp only [mean, Fin.sum_univ_three] at this ⊢
    linarith
  linarith

/-- **The push is such a second difference.** On the cubic lattice the used capacity `ν h² r²` has the same one at each site, `ν h²`. -/
theorem push_is_even (ν h : ℝ) (x y z : ℝ) :
    (ν * h ^ 2 * ((x + 1) ^ 2 + y ^ 2 + z ^ 2) + ν * h ^ 2 * ((x - 1) ^ 2 + y ^ 2 + z ^ 2) + (ν * h ^ 2 * (x ^ 2 + (y + 1) ^ 2 + z ^ 2) + ν * h ^ 2 * (x ^ 2 + (y - 1) ^ 2 + z ^ 2))
      + (ν * h ^ 2 * (x ^ 2 + y ^ 2 + (z + 1) ^ 2) + ν * h ^ 2 * (x ^ 2 + y ^ 2 + (z - 1) ^ 2))) / 6 = ν * h ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) + ν * h ^ 2 := by
  ring

/-! ## How far can a push reach? -/

/-- The mean over the six neighbours on the cubic lattice. -/
def six (K : ℤ → ℤ → ℤ → ℝ) (x y z : ℤ) : ℝ := (K (x + 1) y z + K (x - 1) y z + K x (y + 1) z + K x (y - 1) z + K x y (z + 1) + K x y (z - 1)) / 6

/-- **A push reaches no farther than `1/h`.** If the used capacity lies between `0` and `ν`, and below the mean of its neighbours by `ν h²` at each site nearer than `√M` hops, then `h² M ≤ 1`. The centre is any site. -/
theorem push_radius {K : ℤ → ℤ → ℤ → ℝ} {ν h : ℝ} (hν : 0 < ν) (low : ∀ x y z, 0 ≤ K x y z) (top : ∀ x y z, K x y z ≤ ν) (M : ℕ)
    (push : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 < M → K x y z + ν * h ^ 2 ≤ six K x y z) : h ^ 2 * M ≤ 1 := by
  suffices H : ∀ ε > 0, (ν * h ^ 2 - ε) * M ≤ ν by
    have a : ν * h ^ 2 * M ≤ ν := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := H (δ / (M + 1)) (by positivity)
      have k : δ / (M + 1) * M ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    have : ν * (h ^ 2 * M) ≤ ν * 1 := by linarith
    exact le_of_mul_le_mul_left this hν
  intro ε hε
  set c := ν * h ^ 2 - ε with hc
  let g : ℤ × ℤ × ℤ → ℝ := fun v => K v.1 v.2.1 v.2.2 - c * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)
  let I := Finset.Icc (-(M + 1 : ℤ)) (M + 1)
  have o : ((0, 0, 0) : ℤ × ℤ × ℤ) ∈ I ×ˢ I ×ˢ I := by simp [I]; omega
  obtain ⟨⟨x, y, z⟩, hm, best⟩ := Finset.exists_max_image (I ×ˢ I ×ˢ I) g ⟨_, o⟩
  have at0 := best _ o
  simp only [g] at at0
  by_cases hr : x ^ 2 + y ^ 2 + z ^ 2 < M
  · exfalso
    have s (a : ℤ) (ha : a ^ 2 < M) : -(M : ℤ) ≤ a ∧ a ≤ M := by constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1)]
    have hx := s x (by nlinarith [sq_nonneg y, sq_nonneg z])
    have hy := s y (by nlinarith [sq_nonneg x, sq_nonneg z])
    have hz := s z (by nlinarith [sq_nonneg x, sq_nonneg y])
    have inn (a b c : ℤ) (h1 : -(M + 1 : ℤ) ≤ a ∧ a ≤ M + 1) (h2 : -(M + 1 : ℤ) ≤ b ∧ b ≤ M + 1) (h3 : -(M + 1 : ℤ) ≤ c ∧ c ≤ M + 1) : (a, b, c) ∈ I ×ˢ I ×ˢ I := by
      simp only [I, Finset.mem_product, Finset.mem_Icc]; exact ⟨h1, h2, h3⟩
    have b1 := best _ (inn (x + 1) y z (by omega) (by omega) (by omega))
    have b2 := best _ (inn (x - 1) y z (by omega) (by omega) (by omega))
    have b3 := best _ (inn x (y + 1) z (by omega) (by omega) (by omega))
    have b4 := best _ (inn x (y - 1) z (by omega) (by omega) (by omega))
    have b5 := best _ (inn x y (z + 1) (by omega) (by omega) (by omega))
    have b6 := best _ (inn x y (z - 1) (by omega) (by omega) (by omega))
    have q := push x y z hr
    simp only [g] at b1 b2 b3 b4 b5 b6
    push_cast at b1 b2 b3 b4 b5 b6
    unfold six at q
    have e : ν * h ^ 2 = c + ε := by rw [hc]; ring
    rw [e] at q
    nlinarith
  · have hr' : (M : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 := by exact_mod_cast not_lt.1 hr
    push_cast at at0
    have l := low 0 0 0
    have t := top x y z
    rcases le_or_gt c 0 with n | n
    · nlinarith [mul_nonneg (neg_nonneg.2 n) (Nat.cast_nonneg (α := ℝ) M)]
    · nlinarith [mul_le_mul_of_nonneg_left hr' n.le]

/-- **The bound is reached**, so such a push exists: at `M = 1` with `h = 1`, one empty site among full ones. -/
theorem push_reached {ν : ℝ} (hν : 0 < ν) : ∃ K : ℤ → ℤ → ℤ → ℝ, (∀ x y z, 0 ≤ K x y z) ∧ (∀ x y z, K x y z ≤ ν) ∧
    (∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 < (1 : ℕ) → K x y z + ν * 1 ^ 2 ≤ six K x y z) := by
  refine ⟨fun x y z => if x = 0 ∧ y = 0 ∧ z = 0 then 0 else ν, fun x y z => ?_, fun x y z => ?_, fun x y z h => ?_⟩
  · dsimp only; split_ifs <;> linarith
  · dsimp only; split_ifs <;> linarith
  · push_cast at h
    have a : x = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
    have b : y = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
    have c : z = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
    subst a b c
    norm_num [six]; linarith

/-- **An even used capacity passes `no_even_push`**, with nothing left over, at each size. -/
theorem even_load_free {X : Type*} (e : Fin 3 → Equiv.Perm X) (K : ℝ) (x : X) : mean e (fun _ => K) x = K + 0 := by
  simp [mean, Fin.sum_univ_three]; try ring

end PMCosmology.Horizon
