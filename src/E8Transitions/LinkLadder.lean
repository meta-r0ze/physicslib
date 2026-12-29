import E8Action.Link.FiniteLink

/-!
# Is light on a link counted as an oscillator counts?

`LightMatter.stimulated` takes the weight `n + 1` of the oscillator as given. A link has a phase and a whole number, and the phase raises the number by one (`shift`, the free branch of `E8Action.FiniteLink`). Here is what follows from that, for one phase with the price `x²` of the number and the spring `1 − cos`.

* `commutator`: the lowering and the raising do not commute to a fixed number. They commute to the cosine of the phase.
* `exact_weight`: so in each state the weight of raising is the weight of lowering, and one, **less the mean of the spring**. This is exact.
* `ladder`: if the states of rising count are one ladder, then the weight of the step up from `n` is `n + 1` less the sum of the spring of all levels up to `n`. `ladder_limit`: for a weak wave it goes to `n + 1`. `correction`, `spring_bound`: and the error is at most `(n + 1) E/B`, for the bill `E` and the stiffness `B`.
* `loop_commutator`, `loss_bound`: for many links and their triangles the same holds, with the cosine of each flux and its share in the wave.

**By number** (`tools/link_ladder.py`), with `s` the ratio of the two scales: the weight is near `n + 1 − (n + 1)² s/4`. **So it has a ceiling, near `0.9/s`.** More light than that does not bring in more.

**Limits.** That the levels are one ladder holds for the oscillator and near it. It is a premise of `ladder`, and it is not proved for a wave on many links. There the spring is shared by all links of the wave, so the ceiling is one for the light at a place, and not for the wave.
-/
noncomputable section
namespace E8Transitions.LinkLadder
open Filter Topology

abbrev State := ℤ → ℂ

def up (v : State) (j : ℤ) := v (j-1)
def number (v : State) (j : ℤ) := (j : ℂ) * v j

theorem shift (v : State) (j : ℤ) :
    up v (E8Action.FiniteLink.free (true,j)).2 = v j ∧
    number (up v) j - up (number v) j = up v j := by
  simp [E8Action.FiniteLink.free, up, number]
  ring

/-- x sets the ratio of the number and spring scales. The two operators
are adjoints on finite support. Their squared weights use divisor 2x. -/
def lower (x : ℝ) (v : State) (j : ℤ) :=
  (x : ℂ) * number v j + (v (j+1) - up v j) / 2
def raise (x : ℝ) (v : State) (j : ℤ) :=
  (x : ℂ) * number v j - (v (j+1) - up v j) / 2

theorem commutator (x : ℝ) (v : State) (j : ℤ) :
    lower x (raise x v) j - raise x (lower x v) j =
      (x : ℂ) * (v (j+1) + up v j) := by
  simp [lower, raise, number, up]
  ring

def sq (z : ℂ) : ℝ := z.re^2 + z.im^2
def spring (v : State) (j : ℤ) : ℝ := sq (v (j+1) - v j) / 2
private def flux (v : State) (j : ℤ) : ℝ :=
  (j : ℝ) * ((v (j-1)).re * (v j).re + (v (j-1)).im * (v j).im) - sq (v j)/2

private theorem local_balance {x : ℝ} (hx : 0 < x) (v : State) (j : ℤ) :
    sq (raise x v j) / (2*x) - sq (lower x v j) / (2*x) =
      sq (v j) - spring v j - (flux v (j+1) - flux v j) := by
  rw [← sub_div, div_eq_iff (by positivity : 2*x ≠ 0)]
  simp [sq, raise, lower, number, up, spring, flux, div_eq_mul_inv]
  ring

/-- A box containing the state with a zero on either side. No periodic wrap. -/
def total (a : ℤ) (N : ℕ) (f : ℤ → ℝ) := ∑ i ∈ Finset.range N, f (a+i)

def strength (a : ℤ) (N : ℕ) (x : ℝ) (w : State) :=
  total a N fun j => sq (w j) / (2*x)

theorem exact_weight {x : ℝ} (hx : 0 < x) (v : State) (a : ℤ) (N : ℕ)
    (left : v a = 0) (right : v (a+N) = 0)
    (unit : total a N (fun j => sq (v j)) = 1) :
    strength a N x (raise x v) = strength a N x (lower x v) + 1 - total a N (spring v) := by
  have h := Finset.sum_range_sub (fun i : ℕ => flux v (a+i)) N
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at h
  have z (j : ℤ) (hj : v j = 0) : flux v j = 0 := by simp [flux,sq,hj]
  rw [z _ right, z _ left, sub_zero] at h
  have b : strength a N x (raise x v) - strength a N x (lower x v) =
      1 - total a N (spring v) := by
    unfold strength total
    rw [← Finset.sum_sub_distrib]
    simp_rw [local_balance hx v]
    rw [Finset.sum_sub_distrib, h, sub_zero, Finset.sum_sub_distrib]
    exact congrArg (· - _) unit
  linarith

/-- With stiffness B and nonnegative electric price, a total at most E
bounds the deficit by E/B. -/
theorem deficit {B E electric d : ℝ} (hb : 0 < B) (he : 0 ≤ electric)
    (bill : electric + B*d ≤ E) : d ≤ E/B := by
  rw [le_div_iff₀ hb]; nlinarith

theorem weak_limit {r l d : ℕ → ℝ} (law : ∀ i, r i = l i + 1 - d i)
    (weak : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => r i - l i) atTop (𝓝 1) := by
  simp_rw [law, show ∀ i, l i + 1 - d i - l i = 1 - d i by intro i; ring]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub weak

/-- If the strengths lie on one ladder, each rung contributes its own
spring deficit. Leakage to other states would invalidate this identification. -/
theorem ladder {w d : ℕ → ℝ} (zero : w 0 = 0)
    (step : ∀ i, w (i+1) = w i + 1 - d i) (n : ℕ) :
    w (n+1) = (n:ℝ)+1 - ∑ i ∈ Finset.range (n+1), d i := by
  induction n with
  | zero => simp [step 0, zero]
  | succ n ih => rw [step (n+1), ih, Finset.sum_range_succ d (n+1)]; push_cast; ring

/-- Uniform absolute error through rung n. -/
theorem correction {w d : ℕ → ℝ} (zero : w 0 = 0)
    (step : ∀ i, w (i+1) = w i + 1 - d i) (n : ℕ)
    {ε : ℝ} (bound : ∀ i ≤ n, d i ∈ Set.Icc 0 ε) :
    (n:ℝ)+1 - w (n+1) ∈ Set.Icc 0 (((n:ℝ)+1)*ε) := by
  rw [ladder zero step, sub_sub_cancel]
  constructor
  · exact Finset.sum_nonneg fun i hi => (bound i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  · have h := Finset.sum_le_sum (s := Finset.range (n+1)) (f := d) (g := fun _ => ε)
      fun i hi => (bound i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2
    simpa using h

/-- The quadratic number price and cosine spring have a nonnegative
deficit even when their combined price is small. -/
theorem spring_bound {B E electric : ℝ} (hb : 0 < B) (he : 0 ≤ electric)
    (v : State) (a : ℤ) (N : ℕ) (bill : electric + B * total a N (spring v) ≤ E) :
    total a N (spring v) ∈ Set.Icc 0 (E/B) := by
  refine ⟨Finset.sum_nonneg ?_, deficit hb he bill⟩
  intro i _
  unfold spring sq
  positivity

section Loops
variable {X T : Type*} [AddCommGroup X] [Fintype T]

/-- X is the integer link array. A loop adds its oriented incidence
vector b. An additive real projection F reads the mode's electric number.
F(b) is the circulation of the test mode around that loop. -/
def force (F : X →+ ℝ) (b : T → X) (v : X → ℂ) (j : X) :=
  ∑ t, (F (b t) : ℂ) * (v (j + b t) - v (j - b t)) / 2

/-- Commuting the cosine spring's force with the electric projection
gives the squared circulations weighted by the loop cosines. -/
theorem loop_commutator (F : X →+ ℝ) (b : T → X) (v : X → ℂ) (j : X) :
    force F b (fun k => (F k : ℂ) * v k) j - (F j : ℂ) * force F b v j =
      ∑ t, (F (b t) : ℂ)^2 * (v (j + b t) + v (j - b t)) / 2 := by
  unfold force
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have a : F (j + b t) = F j + F (b t) := map_add F j (b t)
  have c : F (j - b t) = F j - F (b t) := map_sub F j (b t)
  simp only [a, c]
  push_cast
  ring

/-- Relative loss of stiffness for a real normal coordinate. d is the
individual expectation of 1 minus the loop cosine. -/
def loss (F : X →+ ℝ) (b : T → X) (d : T → ℝ) :=
  (∑ t, F (b t)^2 * d t) / ∑ t, F (b t)^2

theorem loss_bound (F : X →+ ℝ) (b : T → X) (d : T → ℝ)
    (live : 0 < ∑ t, F (b t)^2) {ε : ℝ} (small : ∀ t, d t ∈ Set.Icc 0 ε) :
    loss F b d ∈ Set.Icc 0 ε := by
  unfold loss
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (small i).1) live.le
  · rw [div_le_iff₀ live, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (small i).2 (sq_nonneg _)

end Loops

/-- Fixed rung in a family of increasingly weak springs' excursions. -/
theorem ladder_limit (w d : ℕ → ℕ → ℝ) (zero : ∀ k, w k 0 = 0)
    (step : ∀ k i, w k (i+1) = w k i + 1 - d k i)
    (weak : ∀ i, Tendsto (fun k => d k i) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun k => w k n) atTop (𝓝 (n : ℝ)) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    simp_rw [step]
    simpa using (ih.add (tendsto_const_nhds (x := (1 : ℝ)))).sub (weak n)

end E8Transitions.LinkLadder
