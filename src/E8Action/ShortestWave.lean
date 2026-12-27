import E8Action.LightPrice
import E8Action.WholeRate

/-!
# The shortest wave of light at the price `1/3`

At the price `1/3` light has exactly the cone of matter (`TickLight.same_cone`). Is this price safe? The one wave in question is the shortest one, with a half turn for each hop on each axis.

**1. The wave** (`tick_square`, `go_corner`). One tick takes the size `x` and the rate `r` to `x + r` and `r − 4(x + r)`. This is a matrix with the one value `−1` and only one eigenvector, `(1, −2)`. So `xₙ = (−1)ⁿ (x + n b)` and `rₙ = (−1)ⁿ (r − 2 n b)` with `b = −(2x + r)`.
* `bounded_iff`: size and rate stay bounded exactly if `b = 0`.
* `kept_form`, `corner_form`, `form_positive`: the kept energy is `(2x + r)² = b²` there. It is not negative, and it is zero for each state with `b = 0`. **So the growth costs no kept energy**, and the kept energy does not hold it. For `0 < g·size < 4` the form is positive, and it does.

**2. It is real, and it is started by ordinary things.** Let a closed world have a sign `s` that changes with each hop (`Sign`). `corner` is the part of a field with this sign, and `shake` is `2 x + r` for the difference of two axes, where changes of the frames drop out.
* `shake_flips`: the rule changes only the sign of `shake`. `rate_grows`, `square_grows`: the rate and the phase around the squares grow by a fixed step in each tick. Both are blind to the frames (`frame_quiet`), so the growth can be seen.
* `loop_shakes`: **one closed square of `m` whole units has the shake `4 m q`.** It has no charge anywhere (`WholeRate.loop_gauss`). `loop_runs`: so this state grows without bound.
* `hop_shakes`, `back_shakes`: a hop gives `−q s(x)`, and the hop back gives the same and does not take it away. The reason is `on_sheet`: matter is on one half of the places at each tick, and there the shortest wave has one sign at all places and all times. **It takes no momentum and no phase from matter.** `walk_adds`: so the pushes add up. After any way the shake is `−q` times the difference of the numbers of hops on the two axes.
* `stays_and_moves`: with `b = 0` there are states that move for ever and stay bounded.

So `b = 0` is not kept: one hop breaks it. A closed way leaves it only if it uses the three axes equally often.

**3. Finite and endless worlds** (`share_fades`, `share_runs`). At one place the shortest wave has the share `1/L³`. At a fixed time it goes to zero for long rings, and on each fixed ring it grows without bound. The two limits do not commute. All other waves together stay bounded (`LightPrice.local_start`). In time and place every closed world of D₄ has such a sign (`even_worlds`), so the wave fits on each of them.

**4. Below `1/3` the field alone holds.** `all_held`, `squares_held`: on **each** finite world, for **each** start, the rate and the phases around the squares stay bounded for all time if `0 < g < 1/3`. `inside`, `inside_strict`: and a wave of matter with the rest phase `μ` can not keep phase and momentum and give off one wave of light if `cos² μ ≤ 3 g`. **So the prices that pass both tests are `cos² μ / 3 ≤ g < 1/3`**, with `μ` the rest phase of the lightest charge (`window_holds`). There are such prices for each `μ` with mass. The end `1/3` is not one of them, for small phases on a closed world.

**What these two do not say.**
* `all_held` is for small phases, for the mean field, and with no charge that moves. A charge pushes the field in each tick, and no bound is proved with it. Nor for the cosine, nor for amplitudes on whole numbers. The phases of the links are not bounded, but they are frames.
* `inside` compares phases. It is for one wave of matter and one wave of light, both free. It says nothing of two waves of light, of a wave that is not free, or of a time too short to have one phase. And it uses the wave of the free walk, for which there is no step with a field (`JointStep`). **So it shows that one road is closed and not that a charge gives off nothing.**

**5. With the cosine** (`WholeRate`). The mean field then loses `g` times the sine of the phase around a square. `turn_bounded`: a rate changes by at most `4 g` in one tick. `alone`: the shortest wave alone is a map of two numbers. Numerically (`tools/shortest_wave.py`) small starts then stay bounded, near the root of the start, and large starts do not stay small, at `1/3` or below it. No proof is given for either.

**What does PM ask?** That what comes back stays within a finite bound at all times (`PersistenceMechanics.PillarNecessity.Persists`), and that a finite budget holds the cost (Capacity, `WholeRate.few`). A growth by equal steps fails both, though no tick makes it larger by a factor. The kept energy does not help, since it does not bound the rates here. In an endless world a start at one place passes. A closed world does not pass, at a time that grows as `L³`.

**What is the growth?** Of small phases: proved, and without end. Of the field with the cosine: not seen from one unit. Of the cost `q n²/2` for each tick: for small phases it grows as the square of the time, so it passes each budget (`WholeRate.few`).

**6. A gap in the step of matter** (`crossing`). In `ForwardStep.walk` the parts for two different axes are not orthogonal. They cancel only because two ways around a square have the same phase. So the walk loses norm where a square has a phase, and also if each hop is written on its link. The facts on hops above are about what one hop writes. `JointStep` goes on from here: no step with parts on `Spin` or on the two walls mends it, and one that holds the direction does.

**Premises.** Those of `TickLight`.
-/

noncomputable section
open Finset Filter Topology Matrix
namespace E8Action.ShortestWave
open TickLight

/-! ## The wave alone -/

/-- One tick for a wave with `l = g · size`. -/
def tick (l : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (s.1 + s.2, s.2 - l * (s.1 + s.2))

/-- The kept energy. -/
def form (l : ℝ) (s : ℝ × ℝ) : ℝ := s.2 ^ 2 + l * s.1 ^ 2 + l * (s.1 * s.2)

theorem kept_form (l : ℝ) (s : ℝ × ℝ) : form l (tick l s) = form l s := by unfold form tick; ring

/-- The matrix of one tick at the corner. -/
def cornerTick : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -4, -3]

/-- **One value and one eigenvector.** `(1, −2)` changes its sign, and `(0, 1)` gets a part of it in each tick. -/
theorem tick_square : (cornerTick + 1) * (cornerTick + 1) = 0 ∧ cornerTick *ᵥ ![1, -2] = -![1, -2] ∧ cornerTick *ᵥ ![0, 1] = -![0, 1] + ![1, -2] ∧
    ∀ v : Fin 2 → ℝ, ∀ c : ℝ, cornerTick *ᵥ v = c • v → v ≠ 0 → c = -1 ∧ v 1 = -2 * v 0 := by
  refine ⟨?_, ?_, ?_, fun v c h hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cornerTick, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i; fin_cases i <;> norm_num [cornerTick, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [cornerTick, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have a := congrFun h 0
    have b := congrFun h 1
    simp [cornerTick, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
    have v1 : v 1 = (c - 1) * v 0 := by linarith
    have q : (c + 1) ^ 2 * v 0 = 0 := by rw [v1] at b; linarith
    have v0 : v 0 ≠ 0 := fun z => hv (by ext i; fin_cases i <;> simp [v1, z])
    have : c = -1 := by have := (mul_eq_zero.1 q).resolve_right v0; have := pow_eq_zero_iff two_ne_zero |>.1 this; linarith
    exact ⟨this, by rw [v1, this]; ring⟩

/-- **The exact solution at the corner**, from any start. -/
theorem go_corner (s : ℝ × ℝ) (n : ℕ) : (tick 4)^[n] s = ((-1) ^ n * (s.1 + n * -(2 * s.1 + s.2)), (-1) ^ n * (s.2 - 2 * n * -(2 * s.1 + s.2))) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, tick]; ext <;> simp only [pow_succ] <;> push_cast <;> ring

/-- **Bounded exactly if `2x + r = 0`**, for the size and for the rate. -/
theorem bounded_iff (s : ℝ × ℝ) : ((∃ C, ∀ n, |((tick 4)^[n] s).1| ≤ C) ↔ 2 * s.1 + s.2 = 0) ∧ ((∃ C, ∀ n, |((tick 4)^[n] s).2| ≤ C) ↔ 2 * s.1 + s.2 = 0) := by
  have e (n : ℕ) (x : ℝ) : |(-1 : ℝ) ^ n * x| = |x| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have run (a b C : ℝ) (h : ∀ n : ℕ, |a + n * b| ≤ C) : b = 0 := by
    by_contra hb
    obtain ⟨n, hn⟩ := exists_nat_gt ((C + |a|) / |b|)
    rw [div_lt_iff₀ (abs_pos.2 hb)] at hn
    have t := abs_sub_abs_le_abs_sub ((n : ℝ) * b) (-a)
    rw [abs_neg, sub_neg_eq_add, abs_mul, Nat.abs_cast, add_comm _ a] at t
    linarith [h n]
  constructor
  · constructor
    · rintro ⟨C, h⟩
      have := run s.1 (-(2 * s.1 + s.2)) C fun n => by have := h n; rwa [go_corner, e] at this
      linarith
    · intro h; exact ⟨|s.1|, fun n => by rw [go_corner, e, h]; simp⟩
  · constructor
    · rintro ⟨C, h⟩
      have := run s.2 (2 * (2 * s.1 + s.2)) C fun n => by have := h n; rw [go_corner, e] at this; rwa [show s.2 + n * (2 * (2 * s.1 + s.2)) = s.2 - 2 * n * -(2 * s.1 + s.2) by ring]
      linarith
    · intro h; exact ⟨|s.2|, fun n => by rw [go_corner, e, h]; simp⟩

/-- **At the corner the kept energy is a square**, so it is zero for the states that stay, and one fixed number for those that run away. -/
theorem corner_form (s : ℝ × ℝ) : form 4 s = (2 * s.1 + s.2) ^ 2 := by unfold form; ring

/-- **Below the corner it is positive.** -/
theorem form_positive {l : ℝ} (l0 : 0 < l) (l4 : l < 4) {s : ℝ × ℝ} (hs : s ≠ 0) : 0 < form l s := by
  have e : form l s = (1 - l / 4) * s.2 ^ 2 + l * (s.1 + s.2 / 2) ^ 2 := by unfold form; ring
  rw [e]
  by_cases h : s.2 = 0
  · have : s.1 ≠ 0 := fun z => hs (Prod.ext z h)
    rw [h]; simp; positivity
  · have : 0 < 1 - l / 4 := by linarith
    positivity

/-! ## On a closed world -/

section world
variable {X : Type*} [AddCommGroup X] [Fintype X] (d : Fin 3 → X) (s : X → ℂ)

/-- A sign that changes with each hop. -/
def Sign : Prop := (∀ j x, s (x + d j) = -s x) ∧ ∀ x, s x * s x = 1

/-- The part of a field with this sign, on the links along `j`. -/
def corner (F : Fin 3 → X → ℂ) (j : Fin 3) : ℂ := ∑ x, s x * F j x

variable {d s}

omit [Fintype X] in
theorem Sign.back (h : Sign d s) (j : Fin 3) (x : X) : s (x - d j) = -s x := by
  have := h.1 j (x - d j); rw [sub_add_cancel] at this; rw [this, neg_neg]

theorem sum_ahead (h : Sign d s) (f : X → ℂ) (j : Fin 3) : ∑ x, s x * f (x + d j) = -∑ x, s x * f x := by
  rw [← Equiv.sum_comp (Equiv.addRight (d j)) fun x => s x * f x, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight, h.1]; ring

theorem sum_back (h : Sign d s) (f : X → ℂ) (j : Fin 3) : ∑ x, s x * f (x - d j) = -∑ x, s x * f x := by
  have := sum_ahead h (fun x => f (x - d j)) j
  simp only [add_sub_cancel_right] at this
  rw [this, neg_neg]

theorem corner_square (h : Sign d s) (A : Fin 3 → X → ℂ) (i j : Fin 3) : ∑ x, s x * square d A i j x = 2 * (corner s A i - corner s A j) := by
  simp only [square, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sum_ahead h, corner]; ring

/-- **The cost of the shortest wave.** Its part across has the full size `12`, and its part along the momentum has none. -/
theorem corner_cost (h : Sign d s) (A : Fin 3 → X → ℂ) (j : Fin 3) : corner s (cost d A) j = 12 * corner s A j - 4 * ∑ i, corner s A i := by
  have a : corner s (cost d A) j = ∑ i, -(2 * (2 * (corner s A i - corner s A j))) := by
    simp only [corner, cost, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have := sum_back h (fun x => square d A i j x) i
    simp only [mul_sub, sum_sub_distrib] at this ⊢
    rw [this, corner_square h, ← mul_sub]
    simp only [corner]; ring
  rw [a, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

variable (d) in
/-- One tick of `TickLight` for phases and rates. -/
def next (g : ℂ) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ) := (u.1 + u.2, u.2 - g • cost d (u.1 + u.2))

omit [Fintype X] in
/-- It is the rule `Moves`. -/
theorem next_moves (g : ℂ) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) : Moves d g fun n => ((next d g)^[n] u).1 := by
  intro n j x
  simp only [Function.iterate_succ_apply', next, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable (s) in
/-- The part of the shortest wave between two axes. -/
def apart (F : Fin 3 → X → ℂ) (i j : Fin 3) : ℂ := corner s F i - corner s F j

variable (s) in
/-- `2 x + r` for it. -/
def shake (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) (i j : Fin 3) : ℂ := 2 * apart s u.1 i j + apart s u.2 i j

omit [AddCommGroup X] in
theorem corner_add (F G : Fin 3 → X → ℂ) (j : Fin 3) : corner s (F + G) j = corner s F j + corner s G j := by simp [corner, mul_add, sum_add_distrib]

theorem apart_next (h : Sign d s) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) (i j : Fin 3) :
    apart s (next d (1 / 3) u).1 i j = apart s u.1 i j + apart s u.2 i j ∧ apart s (next d (1 / 3) u).2 i j = apart s u.2 i j - 4 * (apart s u.1 i j + apart s u.2 i j) := by
  have sm (F : Fin 3 → X → ℂ) (k : Fin 3) : corner s (u.2 - (1 / 3 : ℂ) • F) k = corner s u.2 k - 1 / 3 * corner s F k := by
    simp only [corner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun x _ => by ring
  constructor
  · simp only [apart, next, corner_add]; ring
  · simp only [apart, next, sm, corner_cost h, corner_add]; ring

/-- **The rule changes only its sign.** -/
theorem shake_flips (h : Sign d s) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) (i j : Fin 3) : shake s (next d (1 / 3) u) i j = -shake s u i j := by
  obtain ⟨a, b⟩ := apart_next h u i j
  unfold shake; rw [a, b]; ring

/-- **The rates grow by a fixed step in each tick**, by `2 shake`. -/
theorem rate_grows (h : Sign d s) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) (i j : Fin 3) (n : ℕ) :
    apart s ((next d (1 / 3))^[n] u).1 i j = (-1) ^ n * (apart s u.1 i j - n * shake s u i j) ∧ apart s ((next d (1 / 3))^[n] u).2 i j = (-1) ^ n * (apart s u.2 i j + 2 * n * shake s u i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := apart_next h ((next d (1 / 3))^[n] u) i j
    rw [a, b, ih.1, ih.2, pow_succ]
    unfold shake
    constructor <;> push_cast <;> ring

/-- **So does the phase around the squares.** -/
theorem square_grows (h : Sign d s) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) (i j : Fin 3) (n : ℕ) :
    ∑ x, s x * square d ((next d (1 / 3))^[n] u).1 i j x = (-1) ^ n * (2 * (apart s u.1 i j - n * shake s u i j)) := by
  rw [corner_square h, ← apart, (rate_grows h u i j n).1]; ring

/-- A change of the local frames does not touch it. So keeping the references does not start the growth, and does not stop it. -/
theorem frame_quiet (h : Sign d s) (A : Fin 3 → X → ℂ) (χ : X → ℂ) (i j : Fin 3) : apart s (fun j x => A j x + (χ (x + d j) - χ x)) i j = apart s A i j := by
  have c (k : Fin 3) : corner s (fun j x => A j x + (χ (x + d j) - χ x)) k = corner s A k - 2 * ∑ x, s x * χ x := by
    simp only [corner, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sum_ahead h]; ring
  rw [apart, c, c, apart]; ring

/-- If the shake is not zero, some rate passes each bound. -/
theorem runs (h : Sign d s) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) (i j : Fin 3) (b : shake s u i j ≠ 0) : ¬∃ C : ℝ, ∀ n k x, ‖((next d (1 / 3))^[n] u).2 k x‖ ≤ C := by
  rintro ⟨C, hC⟩
  have one (x : X) : ‖s x‖ = 1 := by
    have := congrArg norm (h.2 x); rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (s x)]
  have top (n : ℕ) (k : Fin 3) : ‖corner s ((next d (1 / 3))^[n] u).2 k‖ ≤ Fintype.card X * C := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _x : X, C := sum_le_sum fun x _ => by rw [norm_mul, one, one_mul]; exact hC n k x
      _ = _ := by simp
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (Fintype.card X * C) + ‖apart s u.2 i j‖) / ‖shake s u i j‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 b)] at hn
  have a := (norm_sub_le (corner s ((next d (1 / 3))^[n] u).2 i) (corner s ((next d (1 / 3))^[n] u).2 j)).trans (add_le_add (top n i) (top n j))
  rw [← apart, (rate_grows h u i j n).2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at a
  have t := norm_sub_norm_le (2 * n * shake s u i j) (-apart s u.2 i j)
  rw [norm_neg, sub_neg_eq_add, add_comm _ (apart s u.2 i j), norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat] at t
  nlinarith [mul_nonneg n.cast_nonneg (norm_nonneg (shake s u i j))]

omit [Fintype X] in
/-- **A state that stays, and is not at rest.** The shortest wave with `r = −2x` changes its sign in each tick, for ever. -/
theorem stays_and_moves (h : Sign d s) (n : ℕ) :
    ((next d (1 / 3))^[n] ((fun j x => (![1, -1, 0] : Fin 3 → ℂ) j * s x), fun j x => -2 * ((![1, -1, 0] : Fin 3 → ℂ) j * s x))).1 = fun j x => (-1) ^ n * ((![1, -1, 0] : Fin 3 → ℂ) j * s x) := by
  have c (z : ℂ) : cost d (fun j x => z * ((![1, -1, 0] : Fin 3 → ℂ) j * s x)) = fun j x => 12 * (z * ((![1, -1, 0] : Fin 3 → ℂ) j * s x)) := by
    funext j x
    rw [cost_eq]
    simp only [divergence, h.1, h.back, Fin.sum_univ_three]
    fin_cases j <;> simp <;> ring
  have both : (next d (1 / 3))^[n] ((fun j x => (![1, -1, 0] : Fin 3 → ℂ) j * s x), fun j x => -2 * ((![1, -1, 0] : Fin 3 → ℂ) j * s x))
      = (fun j x => (-1) ^ n * ((![1, -1, 0] : Fin 3 → ℂ) j * s x), fun j x => -2 * ((-1) ^ n * ((![1, -1, 0] : Fin 3 → ℂ) j * s x))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, next]
      have a : ((fun j x => (-1) ^ n * ((![1, -1, 0] : Fin 3 → ℂ) j * s x)) + fun j x => -2 * ((-1) ^ n * ((![1, -1, 0] : Fin 3 → ℂ) j * s x))) = fun (j : Fin 3) (x : X) => (-1) ^ (n + 1) * ((![1, -1, 0] : Fin 3 → ℂ) j * s x) := by
        funext j x; simp only [Pi.add_apply, pow_succ]; ring
      simp only [a, c]
      ext j x
      · rfl
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  rw [both]

/-! ## What starts it -/

variable [DecidableEq X]

/-- **A closed square of flux** of `m` whole units, on an empty world. It has no charge (`WholeRate.loop_gauss`). -/
def flux (d : Fin 3 → X) (q : ℝ) (i j : Fin 3) (x : X) (m : ℤ) : Fin 3 → X → ℂ := fun k y => q * (WholeRate.loop d i j x m 0 k y : ℂ)

omit [Fintype X] in
/-- It has no charge at any place. -/
theorem flux_gauss (i j : Fin 3) (x : X) (m : ℤ) : WholeRate.out d (WholeRate.loop d i j x m 0) = 0 := by
  rw [WholeRate.loop_gauss]; funext y; simp [WholeRate.out]

theorem loop_shakes (h : Sign d s) (q : ℝ) {i j : Fin 3} (ij : i ≠ j) (x : X) (m : ℤ) : shake s (0, flux d q i j x m) i j = 4 * m * q * s x := by
  have z (k : Fin 3) : corner s (0 : Fin 3 → X → ℂ) k = 0 := by simp [corner]
  have one (y : X) (f : X → ℂ) : ∑ w, s w * (if w = y then f w else 0) = s y * f y := by simp
  have c (k : Fin 3) : corner s (flux d q i j x m) k = q * m * ((if k = i then s x else 0) + (if k = j then s (x + d i) else 0) - (if k = i then s (x + d j) else 0) - if k = j then s x else 0) := by
    have e (w : X) : s w * flux d q i j x m k w = q * m * ((if k = i then (if w = x then s w else 0) else 0) + (if k = j then (if w = x + d i then s w else 0) else 0)
        - (if k = i then (if w = x + d j then s w else 0) else 0) - if k = j then (if w = x then s w else 0) else 0) := by
      simp only [flux, WholeRate.loop, Pi.zero_apply, zero_add, ite_and]
      push_cast
      split_ifs <;> ring
    simp only [corner, e, ← mul_sum, sum_sub_distrib, sum_add_distrib]
    congr 1
    split_ifs <;> simp
  simp only [shake, apart, z, c, h.1, ite_true, ij, ij.symm, ite_false]
  ring

/-- **One closed square of flux grows without bound.** -/
theorem loop_runs (h : Sign d s) {q : ℝ} (hq : q ≠ 0) {i j : Fin 3} (ij : i ≠ j) (x : X) {m : ℤ} (hm : m ≠ 0) :
    ¬∃ C : ℝ, ∀ n k y, ‖((next d (1 / 3))^[n] (0, flux d q i j x m)).2 k y‖ ≤ C := by
  refine runs h _ i j ?_
  rw [loop_shakes h q ij]
  have : s x ≠ 0 := left_ne_zero_of_mul_eq_one (h.2 x)
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simp [*]

omit [AddCommGroup X] in
theorem corner_hop (E : Fin 3 → X → ℂ) (q : ℂ) (j : Fin 3) (x : X) (k : Fin 3) : corner s (hop E q j x) k = corner s E k - if k = j then q * s x else 0 := by
  simp only [corner, hop, mul_sub, sum_sub_distrib]
  congr 1
  by_cases e : k = j <;> simp [e, mul_comm]

omit [AddCommGroup X] in
/-- **A hop shakes.** -/
theorem hop_shakes (A E : Fin 3 → X → ℂ) (q : ℂ) (a : Fin 3) (x : X) (i j : Fin 3) :
    shake s (A, hop E q a x) i j = shake s (A, E) i j - q * s x * ((if i = a then 1 else 0) - if j = a then 1 else 0) := by
  simp only [shake, apart, corner_hop]; split_ifs <;> ring

/-- **The hop back from the same place shakes in the same sense.** It gives `q` to the link that ends there. -/
theorem back_shakes (h : Sign d s) (A E : Fin 3 → X → ℂ) (q : ℂ) (a : Fin 3) (x : X) (i j : Fin 3) :
    shake s (A, hop E (-q) a (x - d a)) i j = shake s (A, E) i j - q * s x * ((if i = a then 1 else 0) - if j = a then 1 else 0) := by
  rw [hop_shakes, h.back]; ring

/-- The place after a hop along `a`, forward or back. -/
def goes (d : Fin 3 → X) (x : X) (a : Fin 3 × Bool) : X := if a.2 then x + d a.1 else x - d a.1

/-- What the charge does to the rates. -/
def writes (d : Fin 3 → X) (E : Fin 3 → X → ℂ) (q : ℂ) (x : X) (a : Fin 3 × Bool) : Fin 3 → X → ℂ := if a.2 then hop E q a.1 x else hop E (-q) a.1 (x - d a.1)

/-- A charge on its way: in each tick it hops, and then the links move. -/
def travel (d : Fin 3 → X) (g q : ℂ) (a : ℕ → Fin 3 × Bool) (x : X) (u : (Fin 3 → X → ℂ) × (Fin 3 → X → ℂ)) : ℕ → X × ((Fin 3 → X → ℂ) × (Fin 3 → X → ℂ))
  | 0 => (x, u)
  | n + 1 => (goes d (travel d g q a x u n).1 (a n), next d g ((travel d g q a x u n).2.1, writes d (travel d g q a x u n).2.2 q (travel d g q a x u n).1 (a n)))

omit [Fintype X] in
/-- **Matter sees one sign.** After `n` hops the place has the sign `(−1)ⁿ` of the start, so the shortest wave, which also changes its sign in each tick, has one and the same sign at every place and time where the charge is. -/
theorem on_sheet (h : Sign d s) (g q : ℂ) (a : ℕ → Fin 3 × Bool) (x : X) (u) (n : ℕ) : (-1) ^ n * s (travel d g q a x u n).1 = s x := by
  induction n with
  | zero => simp [travel]
  | succ n ih =>
    have : s (goes d (travel d g q a x u n).1 (a n)) = -s (travel d g q a x u n).1 := by unfold goes; split_ifs; exacts [h.1 _ _, h.back _ _]
    rw [travel, this, pow_succ, ← ih]; ring

/-- **The pushes add up.** After `n` ticks the shake, up to its sign, is what it was, less `q` times the difference of the numbers of hops on the two axes. Forward or back does not matter. -/
theorem walk_adds (h : Sign d s) (q : ℂ) (a : ℕ → Fin 3 × Bool) (x : X) (u) (i j : Fin 3) (n : ℕ) :
    (-1) ^ n * shake s (travel d (1 / 3) q a x u n).2 i j = shake s u i j - q * s x * (((range n).filter fun m => (a m).1 = i).card - ((range n).filter fun m => (a m).1 = j).card) := by
  induction n with
  | zero => simp [travel]
  | succ n ih =>
    have w : shake s ((travel d (1 / 3) q a x u n).2.1, writes d (travel d (1 / 3) q a x u n).2.2 q (travel d (1 / 3) q a x u n).1 (a n)) i j
        = shake s (travel d (1 / 3) q a x u n).2 i j - q * s (travel d (1 / 3) q a x u n).1 * ((if i = (a n).1 then 1 else 0) - if j = (a n).1 then 1 else 0) := by
      unfold writes
      by_cases b : (a n).2
      · rw [ite_eq_left b]; exact hop_shakes (s := s) _ _ q (a n).1 _ i j
      · rw [ite_eq_right b]; exact back_shakes h _ _ q (a n).1 _ i j
    have c (k : Fin 3) : ((((range (n + 1)).filter fun m => (a m).1 = k).card : ℕ) : ℂ) = ((range n).filter fun m => (a m).1 = k).card + if k = (a n).1 then 1 else 0 := by
      rw [range_add_one, filter_insert]
      by_cases e : (a n).1 = k
      · rw [ite_eq_left e, ite_eq_left e.symm, card_insert_of_notMem (by simp)]; push_cast; ring
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), add_zero]
    have o := on_sheet h (1 / 3) q a x u n
    rw [travel, shake_flips h, w, c, c, pow_succ]
    linear_combination ih - q * ((if i = (a n).1 then 1 else 0) - if j = (a n).1 then 1 else 0) * o

end world

/-! ## The worlds that close -/

/-- The three hops on a closed cubic lattice of the length `2M`. -/
abbrev ringStep (M : ℕ) (j : Fin 3) : Fin 3 → ZMod (2 * M) := Pi.single j 1

/-- The sign there. -/
def ringSign (M : ℕ) (x : Fin 3 → ZMod (2 * M)) : ℂ := if ∑ j, ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (x j) = 0 then 1 else -1

theorem ring_sign (M : ℕ) : Sign (ringStep M) (ringSign M) := by
  constructor
  · intro j x
    have e : ∑ i, ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) ((x + ringStep M j) i) = ∑ i, ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (x i) + 1 := by
      simp only [Pi.add_apply, map_add, sum_add_distrib, ringStep]
      congr 1
      rw [sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp
    unfold ringSign
    rw [e]
    generalize ∑ i, ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) (x i) = t
    have : t = 0 ∨ t = 1 := by revert t; decide
    rcases this with rfl | rfl
    · simp
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp
  · intro x; unfold ringSign; split_ifs <;> norm_num

/-- **Every closed world of D₄ has the sign.** A step of the spacetime lattice that takes no time has an even sum, so the shortest wave comes back to itself. A ring of an odd length is not such a world. -/
theorem even_worlds {v : Fin 4 → ℤ} (d4 : Even (∑ i, v i)) (still : v 0 = 0) : (-1 : ℤ) ^ (v 1 + v 2 + v 3).natAbs = 1 := by
  rw [Fin.sum_univ_four, still, zero_add] at d4
  exact (Int.natAbs_even.2 d4).neg_one_pow

/-! ## Finite and endless -/

/-- What one closed square of `m` units has in the rate of the shortest wave after `n` ticks, at each place of a ring of the length `2M`. -/
def share (q : ℝ) (m : ℤ) (M n : ℕ) : ℝ := |4 * m * q * (1 + 2 * n)| / (2 * M : ℝ) ^ 3

/-- It is that. -/
theorem share_is (M : ℕ) [NeZero M] (q : ℝ) {i j : Fin 3} (ij : i ≠ j) (x) (m : ℤ) (n : ℕ) :
    ‖apart (ringSign M) ((next (ringStep M) (1 / 3))^[n] (0, flux (ringStep M) q i j x m)).2 i j‖ / (2 * M : ℝ) ^ 3 = share q m M n := by
  have h := ring_sign M
  have k := loop_shakes h q ij x m
  have z : apart (ringSign M) (0 : Fin 3 → (Fin 3 → ZMod (2 * M)) → ℂ) i j = 0 := by simp [apart, corner]
  have k' : apart (ringSign M) (flux (ringStep M) q i j x m) i j = 4 * m * q * ringSign M x := by
    rw [← k, shake, z]; ring
  have one : ‖ringSign M x‖ = 1 := by unfold ringSign; split_ifs <;> simp
  rw [(rate_grows h _ i j n).2, k, k', share]
  congr 1
  rw [show (4 : ℂ) * m * q * ringSign M x + 2 * n * (4 * m * q * ringSign M x) = ((4 * m * q * (1 + 2 * n) : ℝ) : ℂ) * ringSign M x by push_cast; ring]
  rw [norm_mul, norm_mul, one, mul_one, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **First the long ring: nothing is left**, at each fixed time. -/
theorem share_fades (q : ℝ) (m : ℤ) (n : ℕ) : Tendsto (fun M => share q m M n) atTop (𝓝 0) := by
  refine Tendsto.const_div_atTop ?_ _
  exact (tendsto_pow_atTop three_ne_zero).comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

/-- **First the long time: it passes each bound**, on each ring. -/
theorem share_runs {q : ℝ} (hq : q ≠ 0) {m : ℤ} (hm : m ≠ 0) {M : ℕ} (hM : 0 < M) : Tendsto (fun n => share q m M n) atTop atTop := by
  have p : 0 < |4 * m * q| / (2 * M : ℝ) ^ 3 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have t : Tendsto (fun n : ℕ => |4 * m * q| / (2 * M : ℝ) ^ 3 * (1 + 2 * n)) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul_atTop p
  refine t.congr fun n => ?_
  rw [share, abs_mul _ (1 + 2 * (n : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < 1 + 2 * n)]; ring

/-! ## Below the end -/

section below
variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X)

/-- The phase around the square on the axes `a` and `a + 1`, as a matrix on the links. -/
def around : Matrix (Fin 3 × X) (Fin 3 × X) ℝ := fun p l =>
  (if l = (p.1, p.2) then 1 else 0) + (if l = (p.1 + 1, p.2 + d p.1) then 1 else 0) - (if l = (p.1, p.2 + d (p.1 + 1)) then 1 else 0) - if l = (p.1 + 1, p.2) then 1 else 0

theorem around_apply (A : Fin 3 × X → ℝ) (p : Fin 3 × X) : (around d *ᵥ A) p = A (p.1, p.2) + A (p.1 + 1, p.2 + d p.1) - A (p.1, p.2 + d (p.1 + 1)) - A (p.1 + 1, p.2) := by
  simp [Matrix.mulVec, dotProduct, around, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]

/-- **It is the rule of `TickLight`.** -/
theorem pull_is_cost (A : Fin 3 × X → ℝ) (j : Fin 3) (x : X) : (LinkRate.pull (around d) A (j, x) : ℂ) = cost d (fun j x => (A (j, x) : ℂ)) j x := by
  have t (v : Fin 3 × X → ℝ) : ((around d)ᵀ *ᵥ v) (j, x) = v (j, x) + v (j + 2, x - d (j + 2)) - v (j, x - d (j + 1)) - v (j + 2, x) := by
    have e (k : Fin 3) : (j = k + 1) ↔ k = j + 2 := by revert j k; decide
    have f (y a : X) : (x = y + a) ↔ y = x - a := by constructor <;> rintro rfl <;> simp
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, around, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, e, f, ite_mul, one_mul, zero_mul]
    simp
  rw [LinkRate.pull, t, around_apply, around_apply, around_apply, around_apply, cost, Fin.sum_univ_three]
  fin_cases j <;> simp [square, sub_add_cancel] <;> ring_nf

omit [DecidableEq X] in
theorem swap_slopes (a b : X → ℝ) (u v : X) : ∑ x, (a (x + u) - a x) * (b (x + v) - b x) = ∑ x, (a x - a (x - v)) * (b x - b (x - u)) := by
  have c (f : X → ℝ) (w : X) : ∑ x, f (x + w) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight w) f
  have p1 := c (fun x => a x * b (x - u)) u
  have p2 := c (fun x => a (x - v) * b x) v
  have p3 := c (fun x => a (x - v) * b (x - u)) (u + v)
  simp only [add_sub_cancel_right] at p1 p2
  have e1 (x : X) : x + (u + v) - v = x + u := by abel
  have e2 (x : X) : x + (u + v) - u = x + v := by abel
  simp only [e1, e2] at p3
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  linarith

omit [DecidableEq X] in
theorem slope_top (a : X → ℝ) (u : X) : ∑ x, (a (x + u) - a x) ^ 2 ≤ 4 * ∑ x, a x ^ 2 := by
  have c : ∑ x, a (x + u) ^ 2 = ∑ x, a x ^ 2 := Equiv.sum_comp (Equiv.addRight u) fun x => a x ^ 2
  calc _ ≤ ∑ x, (2 * a (x + u) ^ 2 + 2 * a x ^ 2) := sum_le_sum fun x _ => by nlinarith [sq_nonneg (a (x + u) + a x)]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, c]; ring

/-- **The squares cost at most `12`**, on each closed world. -/
theorem around_top (A : Fin 3 × X → ℝ) : (around d *ᵥ A) ⬝ᵥ (around d *ᵥ A) ≤ 12 * (A ⬝ᵥ A) := by
  let a (j : Fin 3) (x : X) := A (j, x)
  let S (i j : Fin 3) := ∑ x, (a j (x + d i) - a j x) ^ 2
  let R (i j : Fin 3) := ∑ x, (a i x - a i (x - d i)) * (a j x - a j (x - d j))
  have one (i j : Fin 3) : ∑ x, (a i x + a j (x + d i) - a i (x + d j) - a j x) ^ 2 = S i j + S j i - 2 * R i j := by
    have w := swap_slopes (a i) (a j) (d j) (d i)
    have R' : R i j = ∑ x, (a i (x + d j) - a i x) * (a j (x + d i) - a j x) := w.symm
    rw [R', mul_sum]
    simp only [S, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have l : (around d *ᵥ A) ⬝ᵥ (around d *ᵥ A) = (S 0 1 + S 1 0 - 2 * R 0 1) + (S 1 2 + S 2 1 - 2 * R 1 2) + (S 2 0 + S 0 2 - 2 * R 2 0) := by
    rw [← one, ← one, ← one, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [around_apply, ← sq]
    rfl
  have sym : R 2 0 = R 0 2 := sum_congr rfl fun x _ => mul_comm _ _
  have sq0 : 0 ≤ ∑ x, ((a 0 x - a 0 (x - d 0)) + (a 1 x - a 1 (x - d 1)) + (a 2 x - a 2 (x - d 2))) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have back (j : Fin 3) : ∑ x, (a j x - a j (x - d j)) ^ 2 = S j j := by
    have := Equiv.sum_comp (Equiv.addRight (d j)) fun x => (a j x - a j (x - d j)) ^ 2
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at this
    exact this.symm
  have ex : ∑ x, ((a 0 x - a 0 (x - d 0)) + (a 1 x - a 1 (x - d 1)) + (a 2 x - a 2 (x - d 2))) ^ 2 = S 0 0 + S 1 1 + S 2 2 + 2 * R 0 1 + 2 * R 1 2 + 2 * R 0 2 := by
    rw [← back 0, ← back 1, ← back 2]
    simp only [R, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have T (i j : Fin 3) : S i j ≤ 4 * ∑ x, a j x ^ 2 := slope_top (a j) (d i)
  have n : A ⬝ᵥ A = ∑ x, a 0 x ^ 2 + ∑ x, a 1 x ^ 2 + ∑ x, a 2 x ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; simp only [← sq]; rfl
  rw [l, n, sym]
  linarith [T 0 0, T 0 1, T 0 2, T 1 0, T 1 1, T 1 2, T 2 0, T 2 1, T 2 2]

/-- **Below `1/3` everything holds.** On each closed world and from each start the rates stay bounded for all time. -/
theorem all_held {g : ℝ} (g0 : 0 ≤ g) (g1 : g < 1 / 3) (u : (Fin 3 × X → ℝ) × (Fin 3 × X → ℝ)) (n : ℕ) :
    ((LinkRate.step (around d) g)^[n] u).2 ⬝ᵥ ((LinkRate.step (around d) g)^[n] u).2 ≤ LinkRate.energy (around d) g u / (1 - 3 * g) := by
  have := LinkRate.rate_bounded (around d) g g0 (Λ := 12) (around_top d) (by linarith) u n
  rwa [show g * 12 / 4 = 3 * g by ring] at this

/-- **The phases around the squares stay bounded too**, for `0 < g < 1/3`. So what is held is the rate and the squares, for small phases. The phases of the links are not: the frames are free. -/
theorem squares_held {g : ℝ} (g0 : 0 < g) (g1 : g < 1 / 3) (u : (Fin 3 × X → ℝ) × (Fin 3 × X → ℝ)) (n : ℕ) :
    (around d *ᵥ ((LinkRate.step (around d) g)^[n] u).1) ⬝ᵥ (around d *ᵥ ((LinkRate.step (around d) g)^[n] u).1) ≤ LinkRate.energy (around d) g u / (g * (1 - 3 * g)) := by
  have k : LinkRate.energy (around d) g ((LinkRate.step (around d) g)^[n] u) = LinkRate.energy (around d) g u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', LinkRate.energy_kept, ih]
  rw [le_div_iff₀ (by nlinarith), ← k]
  set v := (LinkRate.step (around d) g)^[n] u
  have t := around_top d v.2
  have p : 0 ≤ (around d *ᵥ v.2 + (6 * g) • (around d *ᵥ v.1)) ⬝ᵥ (around d *ᵥ v.2 + (6 * g) • (around d *ᵥ v.1)) := by
    rw [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (around d *ᵥ v.2) (around d *ᵥ v.1)] at p
  unfold LinkRate.energy
  nlinarith

end below

/-- **Matter can not give off light at any price from `cos² μ / 3` on.** So the lower end of the window belongs to it. -/
theorem inside {g μ : ℝ} (low : Real.cos μ ^ 2 ≤ 3 * g) (k K : Fin 3 → ℝ) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) :
    ForwardStep.phase μ k ≤ ForwardStep.phase μ (k - K) + ω := by
  refine (LightPrice.room μ k K).trans (add_le_add_right ?_ _)
  have h (x : ℝ) : 4 * Real.sin (x / 2) ^ 2 = 2 * (1 - Real.cos x) := by rw [Real.sin_sq_eq_half_sub]; ring_nf
  have sz : size K = 6 * (1 - ForwardStep.mean K) := by
    have h' (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by linarith [h x]
    rw [size, Fin.sum_univ_three, h', h', h', ForwardStep.mean]; ring
  rw [h, sz] at light
  have m := (LightPrice.mean_le K).1
  rw [← Real.arccos_cos w0 w1]
  refine Real.arccos_le_arccos ?_
  nlinarith [Real.sin_sq_add_cos_sq μ]

/-- **Strict above the lower end**, for each wave of light with a phase in it. So phase and momentum can not both be kept, for one wave of each. -/
theorem inside_strict {g μ : ℝ} (low : Real.cos μ ^ 2 < 3 * g) {k K : Fin 3 → ℝ} (hK : ForwardStep.mean K < 1) {ω : ℝ} (w0 : 0 ≤ ω) (w1 : ω ≤ Real.pi) (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) :
    ForwardStep.phase μ k < ForwardStep.phase μ (k - K) + ω := by
  refine (LightPrice.room μ k K).trans_lt (add_lt_add_right ?_ _)
  have h (x : ℝ) : 4 * Real.sin (x / 2) ^ 2 = 2 * (1 - Real.cos x) := by rw [Real.sin_sq_eq_half_sub]; ring_nf
  have sz : size K = 6 * (1 - ForwardStep.mean K) := by
    have h' (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by linarith [h x]
    rw [size, Fin.sum_univ_three, h', h', h', ForwardStep.mean]; ring
  rw [h, sz] at light
  rw [← Real.arccos_cos w0 w1]
  refine Real.arccos_lt_arccos (Real.neg_one_le_cos ω) ?_ ?_ <;> nlinarith [Real.sin_sq_add_cos_sq μ, sq_nonneg (Real.cos μ)]

/-- **The window is not empty** for a charge with a rest phase: the lower end itself is below `1/3`. -/
theorem window_holds {μ : ℝ} (hμ : Real.sin μ ≠ 0) : Real.cos μ ^ 2 / 3 < 1 / 3 := by
  have : 0 < Real.sin μ ^ 2 := by positivity
  linarith [Real.sin_sq_add_cos_sq μ]

/-! ## With the cosine -/

section cosine
variable {X : Type*} [AddCommGroup X] (d : Fin 3 → X)

/-- What the squares ask of a link if their price is the cosine of the phase around them. For small phases it is `TickLight.cost`. -/
def bend (A : Fin 3 → X → ℝ) (j : Fin 3) (x : X) : ℝ :=
  ∑ i, (Real.sin (A i (x - d i) + A j (x - d i + d i) - A i (x - d i + d j) - A j (x - d i)) - Real.sin (A i x + A j (x + d i) - A i (x + d j) - A j x))

/-- **A rate changes by at most `4 g` in one tick.** -/
theorem turn_bounded (A : Fin 3 → X → ℝ) (j : Fin 3) (x : X) : |bend d A j x| ≤ 4 := by
  have t (i : Fin 3) : |Real.sin (A i (x - d i) + A j (x - d i + d i) - A i (x - d i + d j) - A j (x - d i)) - Real.sin (A i x + A j (x + d i) - A i (x + d j) - A j x)| ≤ if i = j then 0 else 2 := by
    split_ifs with e
    · subst e; simp
    · exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (A i (x - d i) + A j (x - d i + d i) - A i (x - d i + d j) - A j (x - d i)), Real.abs_sin_le_one (A i x + A j (x + d i) - A i (x + d j) - A j x)])
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => t i).trans (le_of_eq ?_))
  rw [Fin.sum_univ_three]; fin_cases j <;> norm_num

/-- **The shortest wave alone.** With the sizes `(1, −1, 0) y` it stays of this form. So at the price `g` it is the map `y ↦ y + v`, `v ↦ v − 2 g (sin 4y + sin 2y)`. -/
theorem alone {s : X → ℝ} (h : ∀ j x, s (x + d j) = -s x) (one : ∀ x, s x = 1 ∨ s x = -1) (y : ℝ) (j : Fin 3) (x : X) :
    bend d (fun j x => s x * ((![1, -1, 0] : Fin 3 → ℝ) j * y)) j x = s x * ((![1, -1, 0] : Fin 3 → ℝ) j * (2 * (Real.sin (4 * y) + Real.sin (2 * y)))) := by
  have b (i : Fin 3) : s (x - d i) = -s x := by have := h i (x - d i); rw [sub_add_cancel] at this; rw [this, neg_neg]
  have odd (t : ℝ) : Real.sin (s x * t) = s x * Real.sin t := by rcases one x with e | e <;> rw [e] <;> simp
  have e1 (i : Fin 3) (p q : ℝ) : -s x * p + -(-s x) * q - -(-s x) * p - -s x * q = s x * (2 * (q - p)) := by ring
  have e2 (p q : ℝ) : s x * p + -s x * q - -s x * p - s x * q = -(s x * (2 * (q - p))) := by ring
  simp only [bend, h, b, e1 0, e2, Real.sin_neg, odd, Fin.sum_univ_three]
  fin_cases j <;> simp
  · rw [show 2 * (y + y) = 4 * y by ring]; ring
  · rw [show 2 * (-y - y) = -(4 * y) by ring, Real.sin_neg]; ring
end cosine

/-! ## A gap in the step of matter -/

open ForwardStep ConcreteFermion in
/-- **The parts of two axes are not orthogonal.** They cancel against the other way around the square, so only if both ways have the same phase. -/
theorem crossing : ((2 : ℂ)⁻¹ • forward 0)ᴴ * ((2 : ℂ)⁻¹ • forward 1) ≠ 0 ∧
    ∀ c : ℂ, c • (((2 : ℂ)⁻¹ • forward 0)ᴴ * ((2 : ℂ)⁻¹ • forward 1)) + ((2 : ℂ)⁻¹ • back 1)ᴴ * ((2 : ℂ)⁻¹ • back 0) = 0 ↔ c = 1 := by
  have a2 : ((√3 : ℝ) : ℂ)⁻¹ ^ 2 = 3⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b2 : ((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ca : (starRingEnd ℂ) ((√3 : ℝ) : ℂ)⁻¹ = ((√3 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have cb : (starRingEnd ℂ) ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have c3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ 3
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  set P := ((2 : ℂ)⁻¹ • forward 0)ᴴ * ((2 : ℂ)⁻¹ • forward 1) with hP
  have sum : P + ((2 : ℂ)⁻¹ • back 1)ᴴ * ((2 : ℂ)⁻¹ • back 0) = 0 := by
    rw [hP]
    simp only [forward, back, mul_inv]
    generalize ((√3 : ℝ) : ℂ)⁻¹ = a at a2 ca ⊢
    generalize ((√2 : ℝ) : ℂ)⁻¹ = b at b2 cb ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, side, alpha, beta, gamma, ca, cb, c2, c3] <;> ring_nf <;> (try simp only [Complex.I_sq, I3, a2, b2]) <;> (try ring)
  have ne : P ≠ 0 := by
    intro z
    have e := congrFun (congrFun z 0) 0
    rw [hP] at e
    simp only [forward, back, mul_inv] at e
    have pos : 0 < (√3)⁻¹ := by positivity
    generalize hr : (√3)⁻¹ = r at pos
    rw [← Complex.ofReal_inv, hr] at a2 ca e
    generalize ((√2 : ℝ) : ℂ)⁻¹ = b at b2 cb e
    simp [Matrix.mul_apply, Fin.sum_univ_four, side, alpha, beta, gamma, cb, c2, c3] at e
    ring_nf at e
    simp only [Complex.I_sq, I3, a2, b2] at e
    ring_nf at e
    have := congrArg Complex.im e
    simp at this
    linarith
  refine ⟨ne, fun c => ⟨fun h => ?_, fun h => by rw [h, one_smul]; exact sum⟩⟩
  have t : (c - 1) • P = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact add_right_cancel (h.trans sum.symm)
  rcases smul_eq_zero.1 t with q | q
  · linear_combination q
  · exact absurd q ne

end E8Action.ShortestWave
