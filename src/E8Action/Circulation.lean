import E8Action.Link.PortCoin
import E8Action.Link.LightPrice
import E8Action.Execution.MovingRecord
import E8Action.Execution.RestProtocol
import PersistenceMechanics.HeldRecord

/-!
# A record at one place: a closed flow

`JointStep.idle` found waves that stand still. What are they in space? This module uses the step of `PortCoin.carries_mass_slim`: a node holds one of six ways, the unitary `coin z (−z̄) (−z̄)` acts there, and the hop exchanges the two ends of a link. Its free waves are those of matter with the rest phase `μ`.

**1. Closed flows are held** (`flow_turns`). Give each link a flow `f`, with `f` at one end and `−f` at the other. If as much comes in as goes out at each place, the state turns at **one rate, the rest phase `μ`**. It does not spread.
* `square_turns`: the smallest one runs around a square. It is on four places and nowhere else (`square_small`), on each lattice.
* `square_held`: it passes `PersistenceMechanics.HeldRecord.Held`. The one end alone turns to the other end of its links.
* So in space there **is** a state with one rate at one place. It is not a free wave of the walk: it lives in the ways that the walk does not use.

**2. What it is not.**
* **It is not bound.** It has the same rate as a free wave at rest, so nothing is saved.
* **It does not move**, and its place is not chosen (`HeldRecord.never_moves`, `shifted`). There is one for each square.
* **The sign.** `z` and `z̄` give the same free waves. With one the flow has the rate `μ`, with the other `−μ`, and then the empty place has `μ`.
* `flux_ends`: **flux through its square ends it.** The phases around the square have to be `1`. So it feels a magnetic field and not a potential.
* Its two ends have equal drives. So it has no model of `UnitaryPillars.UnitaryProtocol`, as a wave at rest has none.

**3. What a kick does to matter** (`leak`). The waves with the momentum `k` are in the span of two states. After a change `θ` of the phases on the links the part outside the new span is
`(1 − a² − b² − c² + 2abc)/(1 − b²)`, with `a = mean k`, `b = mean (k + θ)`, `c = mean θ`.
* `rest_keeps`: **nothing leaks from a wave at rest**, for each kick.
* `straight_keeps`: nothing leaks if the momentum and the kick are both along the diagonal of space.
* `leaks`: else it can. With `a = c = 0` and `b = 1/3` all of the state leaves.
* What leaves goes to the flows of 1, since the register has nothing else. **So a kick can take moving matter to a state that stands still.**

**4. No step of this kind avoids it** (`kept_needs_six`). Let a part of the register be kept for each momentum, and so under each kick. If the carrier in it can go all six ways, it has at least six dimensions. `Spin` has four.

**5. The test on known records.** `light_held`: the light record passes exactly if its mass is not zero. `rest_held`: the rest record passes.

**6. The flow and its own field.**
* `no_current`: **a held flow is no current.** The amplitude goes around, but on each link the same weight goes both ways. So by itself it makes no flux, and it does not end itself.
* `rate_floor`: **phases on the links that are given never take a rate below `μ`**, for each field. The rates `ω` of the step have `|cos ω| ≤ cos μ`. So no field that stands still binds the carrier. A binding needs links that answer.
* By number (`tools/two_loops.py`, first order in the unit `q` of `WholeRate`, with the rule of light of `TickLight` and the lower waves taken): the answer of the light lowers all rates. At `μ = 0.03` the wave at rest goes down by `0.153 q`, and the flows by `0.118 q` to `0.190 q`. **So the lowest state of a carrier with its light is a flow**, with the momentum `(π, π, 0)`, lower than the wave at rest by `0.037 q`.
* But the flows no longer have one rate. They spread, over a time of the order `1 / (0.07 q)`, some `300` ticks. **So its own light lets the flow go.** A flow with one momentum is held and is on all places.

**7. Two flows of opposite charge bind** (by number, `tools/two_loops.py`, first order in `q`). `no_exchange`: they give each other no light, so what is between them is the pull `q G(r)` of `WholeRate.rest_far`. A flow has no cost of motion that works against it.
* The lowest state of the pair is `0.095 q` below two carriers apart, each in its lowest state. That is `0.0050` for each tick, or `0.22` of the phase of one event. It is of first order in the coupling. An orbit of free waves is of second order.
* The two stay together: they are at one place or one hop apart with the weight `0.80`.
* The pair can move. Its rate depends on its momentum, over a range of `0.03 q`. So what is held is the relation of the two, and not a place.
* Two like charges do not bind. A third carrier is held only by `0.006 q`, on `6³` places.
* `pull_has_floor`: **a clump has a floor.** The pull of any number of carriers is not below `−q G(0)/2` for each. So it grows with the number and not faster, and the pair has more than half of it.
* This is no result for a carrier and its own empty place, which can end in light.

**8. Which unitary has flows?** The symmetry of E8 leaves three phases `u`, `e`, `o` (`PortCoin.by_symmetry`).
* `square_iff`: **a flow around a square is held exactly if `e = o`.** The symmetry does not ask for this.
* By computer algebra (`tools/six_ways.py`): **the waves of the walk ask for it.** If `x² − 2a (mean k) x + b` divides the characteristic polynomial at each momentum with `a ≠ 0`, then `e = o`. And for `e = o` the rest of the polynomial is `(x − e)² (x + e)²`, which is the flows. So exact waves of the walk and flows come together, or not at all.
* `pulse_no_flow`: the pulse that E8 has by itself, all six reflections at one price, never holds a flow while it mixes. By number it has light matter with a round cone at long waves near `t = π/4`, with the mass `|4t − π|/2`. There the other odd waves are not flat, but along the axes.

**9. Is ordinary matter safe from the flows?** Next to a fixed opposite charge the lowest flow is `0.125 q` below a free carrier, by number. An orbit of the free wave is only lower by `α²/2` of the rest phase. The sign of `z` decides who can fall. With `z = e^{iμ}` the flows have the rate `μ` of the carrier at rest (`flow_turns`). With `z = e^{−iμ}` they have `−μ` and are taken, so exclusion keeps the carrier out. But then the empty place has them, with `+μ`. **So in each case the carrier or its opposite can fall.** Matter and its opposite are seen to be alike to high precision. So a carrier that is seen can not have `e = o`.

**Premises.** Those of `PortCoin`: that a node holds the way, and this unitary. The phases on the links are given and do not change by themselves, and they are `1` around the square.
-/

noncomputable section
namespace E8Action.Circulation
open Matrix Finset JointStep PortCoin PersistenceMechanics.HeldRecord

variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

/-- One tick: the unitary at the place, then the hop to the other end of the link. -/
def tick (z : ℂ) (ψ : X × Way → ℂ) : X × Way → ℂ := fun s => ∑ b, coin z (-star z) (-star z) (JointStep.flip s.2) b * ψ (s.1 + hop d s.2, b)

/-- A flow on the links, read at the ends: `f` where the link starts, and `−f` where it ends. -/
def ends (f : Fin 3 → X → ℂ) : X × Way → ℂ := fun s => if s.2.2 then f s.2.1 s.1 else -f s.2.1 (s.1 - d s.2.1)

/-- As much comes in as goes out. -/
def Closed (f : Fin 3 → X → ℂ) : Prop := ∀ x, ∑ j, (f j x - f j (x - d j)) = 0

omit [DecidableEq X] in
theorem coin_row (z : ℂ) (a : Way) (v : Way → ℂ) : ∑ b, coin z (-star z) (-star z) a b * v b = (z + star z) / 6 * ∑ b, v b - star z * v a := by
  have (b : Way) : coin z (-star z) (-star z) a b * v b = (z + star z) / 6 * v b - if a = b then star z * v b else 0 := by
    have e : coin z (-star z) (-star z) a b = (z - -star z) / 6 + (if a = b then (-star z + -star z) / 2 else 0) + if a = JointStep.flip b then (-star z - -star z) / 2 else 0 := rfl
    rw [e]; split_ifs <;> ring
  simp only [this, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq X] in
theorem tick_eq (z : ℂ) (ψ : X × Way → ℂ) (s : X × Way) : tick d z ψ s = (z + star z) / 6 * ∑ b, ψ (s.1 + hop d s.2, b) - star z * ψ (s.1 + hop d s.2, JointStep.flip s.2) :=
  coin_row z _ fun b => ψ (s.1 + hop d s.2, b)

omit [DecidableEq X] in
/-- **A closed flow turns at one rate.** For `z = e^{iμ}` it is the rest phase `μ`. -/
theorem flow_turns (z : ℂ) {f : Fin 3 → X → ℂ} (closed : Closed d f) : tick d z (ends d f) = star z • ends d f := by
  funext ⟨x, j, s⟩
  have zero (y : X) : ∑ b, ends d f (y, b) = 0 := by
    rw [Fintype.sum_prod_type]; simpa [ends, sub_eq_add_neg] using closed y
  simp only [tick_eq, zero, mul_zero, zero_sub, Pi.smul_apply, smul_eq_mul]
  cases s <;> simp [ends, JointStep.flip, hop, sub_eq_add_neg]

/-- One unit around the square of the axes `i` and `j` at `x`. -/
def square (i j : Fin 3) (x : X) : Fin 3 → X → ℂ := fun l y =>
  (if l = i ∧ y = x then 1 else 0) + (if l = j ∧ y = x + d i then 1 else 0) - (if l = i ∧ y = x + d j then 1 else 0) - if l = j ∧ y = x then 1 else 0

theorem square_closed (i j : Fin 3) (x : X) : Closed d (square d i j x) := by
  intro y
  have one (l : Fin 3) (a : X) : ∑ m, ((if m = l ∧ y = a then (1 : ℂ) else 0) - if m = l ∧ y - d m = a then 1 else 0) = (if y = a then 1 else 0) - if y = a + d l then 1 else 0 := by
    rw [sum_sub_distrib]
    congr 1
    · simp [ite_and]
    · have (m : Fin 3) : (if m = l ∧ y - d m = a then (1 : ℂ) else 0) = if m = l then (if y = a + d l then 1 else 0) else 0 := by
        by_cases h : m = l
        · subst h; simp [sub_eq_iff_eq_add]
        · simp [h]
      simp [this]
  have a := one i x
  have b := one j (x + d i)
  have c := one i (x + d j)
  have e := one j x
  have t : ∑ l, (square d i j x l y - square d i j x l (y - d l)) = (∑ m, ((if m = i ∧ y = x then (1 : ℂ) else 0) - if m = i ∧ y - d m = x then 1 else 0)) + (∑ m, ((if m = j ∧ y = x + d i then (1 : ℂ) else 0) - if m = j ∧ y - d m = x + d i then 1 else 0))
      - (∑ m, ((if m = i ∧ y = x + d j then (1 : ℂ) else 0) - if m = i ∧ y - d m = x + d j then 1 else 0)) - ∑ m, ((if m = j ∧ y = x then (1 : ℂ) else 0) - if m = j ∧ y - d m = x then 1 else 0) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by simp only [square]; ring
  rw [t, a, b, c, e, add_right_comm x (d j) (d i)]; ring

/-- **The flow around a square is held.** -/
theorem square_turns (μ : ℝ) (i j : Fin 3) (x : X) : tick d (Complex.exp (Complex.I * μ)) (ends d (square d i j x)) = Complex.exp (-(Complex.I * μ)) • ends d (square d i j x) := by
  rw [flow_turns d _ (square_closed d i j x)]
  congr 1; rw [Complex.star_def, ← Complex.exp_conj]; simp

/-- **It is on four places only.** -/
theorem square_small (i j : Fin 3) (x : X) (s : X × Way) (h : ends d (square d i j x) s ≠ 0) : s.1 = x ∨ s.1 = x + d i ∨ s.1 = x + d j ∨ s.1 = x + d i + d j := by
  obtain ⟨y, l, b⟩ := s
  by_contra no; push Not at no
  obtain ⟨n1, n2, n3, n4⟩ := no
  dsimp only at n1 n2 n3 n4
  refine h ?_
  cases b
  · have m1 : ¬(l = i ∧ y - d l = x) := by rintro ⟨rfl, e⟩; exact n2 (sub_eq_iff_eq_add.1 e)
    have m2 : ¬(l = j ∧ y - d l = x + d i) := by rintro ⟨rfl, e⟩; exact n4 (sub_eq_iff_eq_add.1 e)
    have m3 : ¬(l = i ∧ y - d l = x + d j) := by rintro ⟨rfl, e⟩; exact n4 (by rw [sub_eq_iff_eq_add.1 e, add_right_comm])
    have m4 : ¬(l = j ∧ y - d l = x) := by rintro ⟨rfl, e⟩; exact n3 (sub_eq_iff_eq_add.1 e)
    simp [ends, square, m1, m2, m3, m4]
  · simp [ends, square, n1, n2, n3]

/-- It is there: one unit leaves `x` along `i`. -/
theorem square_there {i j : Fin 3} (ij : i ≠ j) (x : X) (h : d j ≠ 0) : ends d (square d i j x) (x, (i, true)) = 1 := by
  simp [ends, square, ij, h]

/-- The tick as a matrix, on a finite lattice. -/
def tickMatrix [Fintype X] (z : ℂ) : Matrix (X × Way) (X × Way) ℂ := fun s r => if r.1 = s.1 + hop d s.2 then coin z (-star z) (-star z) (JointStep.flip s.2) r.2 else 0

theorem tickMatrix_is [Fintype X] (z : ℂ) (ψ : X × Way → ℂ) : tickMatrix d z *ᵥ ψ = tick d z ψ := by
  funext s
  simp only [mulVec, dotProduct, tickMatrix, tick, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [sum_eq_single (s.1 + hop d s.2)]
  · simp
  · intro y _ h; simp [h]
  · simp

/-- **The flow around a square is a held record.** Its two parts are the two ends of the links. -/
theorem square_held [Fintype X] (μ : ℝ) {i j : Fin 3} (ij : i ≠ j) (x : X) (hi : d i ≠ 0) (hj : d j ≠ 0) (hij : d i ≠ d j) :
    Held (tickMatrix d (Complex.exp (Complex.I * μ))) (Complex.exp (-(Complex.I * μ))) (ends d (square d i j x)) (fun s => s.2.2) := by
  refine ⟨fun h => ?_, by rw [tickMatrix_is, square_turns], fun h => ?_⟩
  · have := congrFun h (x, (i, true))
    rw [square_there d ij x hj] at this; exact one_ne_zero this
  · -- at `x + d i` only one start of a link has weight, so the start alone is mixed
    have := congrFun h (x, (i, true))
    rw [tickMatrix_is, tick_eq] at this
    simp only [Pi.smul_apply, smul_eq_mul, cut, JointStep.flip, Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, add_zero, mul_zero, sub_zero, square_there d ij x hj, hop] at this
    have total : ∑ l, ends d (square d i j x) (x + d i, (l, true)) = 1 := by
      have (l : Fin 3) : ends d (square d i j x) (x + d i, (l, true)) = if l = j then 1 else 0 := by
        simp [ends, square, hi, hij]
      simp [this]
    rw [total] at this
    have n := congrArg norm this
    have z1 : star (Complex.exp (Complex.I * μ)) = Complex.exp (-(Complex.I * μ)) := by rw [Complex.star_def, ← Complex.exp_conj]; simp
    have r1 : ‖Complex.exp (-(Complex.I * μ))‖ = 1 := by rw [show -(Complex.I * (μ : ℂ)) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have r2 : ‖Complex.exp (Complex.I * μ)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [mul_one, mul_one, r1, norm_div, z1] at n
    have t := norm_add_le (Complex.exp (Complex.I * μ)) (Complex.exp (-(Complex.I * μ)))
    rw [r1, r2] at t
    norm_num at n; linarith

/-- **Flux through the square ends it.** `v` are the amplitudes that leave the four corners in turn, `w` those that come back, and `p` the phases of the four links. A held flow has `w` from `v` by the link, and the sum zero at each corner. -/
theorem flux_ends {v w p : Fin 4 → ℂ} (link : ∀ c, w (c + 1) = -(p c * v c)) (corner : ∀ c, v c + w c = 0) (flux : p 0 * p 1 * p 2 * p 3 ≠ 1) : v = 0 := by
  have n (c) : v (c + 1) = p c * v c := by linear_combination corner (c + 1) - link c
  have a1 := n 0; have a2 := n 1; have a3 := n 2; have a0 := n 3
  norm_num [Fin.ext_iff] at a1 a2 a3 a0
  have e : v 0 * (p 0 * p 1 * p 2 * p 3 - 1) = 0 := by
    have : v 0 = p 3 * (p 2 * (p 1 * (p 0 * v 0))) := by rw [← a1]; rw [show p 1 * v 1 = v 2 from a2.symm, show p 2 * v 2 = v 3 from a3.symm]; exact a0
    linear_combination (-1 : ℂ) * this
  have z : v 0 = 0 := (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 flux)
  rw [z, mul_zero] at a1; rw [a1, mul_zero] at a2; rw [a2, mul_zero] at a3
  funext c; fin_cases c <;> assumption

/-! ## Which unitary has flows -/

/-- One tick with any unitary that has the symmetry of E8. -/
def stepBy (u e o : ℂ) (ψ : X × Way → ℂ) : X × Way → ℂ := fun s => ∑ b, coin u e o (JointStep.flip s.2) b * ψ (s.1 + hop d s.2, b)

omit [DecidableEq X] in
theorem stepBy_eq (u e o : ℂ) (ψ : X × Way → ℂ) (s : X × Way) :
    stepBy d u e o ψ s = (u - e) / 6 * ∑ b, ψ (s.1 + hop d s.2, b) + (e + o) / 2 * ψ (s.1 + hop d s.2, JointStep.flip s.2) + (e - o) / 2 * ψ (s.1 + hop d s.2, s.2) := by
  have (b : Way) : coin u e o (JointStep.flip s.2) b * ψ (s.1 + hop d s.2, b) =
      (u - e) / 6 * ψ (s.1 + hop d s.2, b) + (if JointStep.flip s.2 = b then (e + o) / 2 * ψ (s.1 + hop d s.2, b) else 0) + if s.2 = b then (e - o) / 2 * ψ (s.1 + hop d s.2, b) else 0 := by
    have h : coin u e o (JointStep.flip s.2) b = (u - e) / 6 + (if JointStep.flip s.2 = b then (e + o) / 2 else 0) + if JointStep.flip s.2 = JointStep.flip b then (e - o) / 2 else 0 := rfl
    have g : JointStep.flip s.2 = JointStep.flip b ↔ s.2 = b := ⟨fun h => by rw [← JointStep.flip_flip s.2, h, JointStep.flip_flip], fun h => by rw [h]⟩
    rw [h]; simp only [g]; split_ifs <;> ring
  simp only [stepBy, this, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]

/-- **A flow around a square is held exactly if the unitary treats what is even and what is odd alike.** -/
theorem square_iff (u e o : ℂ) {i j : Fin 3} (ij : i ≠ j) (x : X) (hi : d i ≠ 0) (hj : d j ≠ 0) (hs : d i + d j ≠ 0) :
    (∃ l : ℂ, stepBy d u e o (ends d (square d i j x)) = l • ends d (square d i j x)) ↔ e = o := by
  have zero (y : X) : ∑ b, ends d (square d i j x) (y, b) = 0 := by
    rw [Fintype.sum_prod_type]; simpa [ends, sub_eq_add_neg] using square_closed d i j x y
  constructor
  · rintro ⟨l, h⟩
    have := congrFun h (x - d i, (i, true))
    rw [stepBy_eq] at this
    have a : x - d i ≠ x := fun h => hi (sub_eq_self.1 h)
    have b : x - d i ≠ x + d j := fun h => hs (by rw [sub_eq_iff_eq_add, add_assoc] at h; rw [add_comm]; exact left_eq_add.1 h)
    simp only [hop, JointStep.flip, zero, mul_zero, zero_add, ite_true, sub_add_cancel, square_there d ij x hj, Pi.smul_apply, smul_eq_mul, Bool.not_true] at this
    simp [ends, square, ij, a, b] at this
    linear_combination this
  · rintro rfl
    refine ⟨-e, funext fun s => ?_⟩
    obtain ⟨y, l, b⟩ := s
    rw [stepBy_eq, zero]
    cases b <;> simp [ends, JointStep.flip, hop, sub_eq_add_neg]

/-- **The pulse of the six reflections holds no flow while it mixes.** If it holds one, it is the unit. -/
theorem pulse_no_flow (t : ℝ) {i j : Fin 3} (ij : i ≠ j) (x : X) (hi : d i ≠ 0) (hj : d j ≠ 0) (hs : d i + d j ≠ 0)
    (held : ∃ l : ℂ, stepBy d (Complex.exp (-(6 * Complex.I * t))) 1 (Complex.exp (-(2 * Complex.I * t))) (ends d (square d i j x)) = l • ends d (square d i j x)) :
    coin (Complex.exp (-(6 * Complex.I * t))) 1 (Complex.exp (-(2 * Complex.I * t))) = 1 := by
  have h := ((square_iff d _ _ _ ij x hi hj hs).1 held).symm
  have six : Complex.exp (-(6 * Complex.I * t)) = 1 := by
    rw [show -(6 * Complex.I * (t : ℂ)) = (3 : ℕ) * (-(2 * Complex.I * t)) by push_cast; ring, Complex.exp_nat_mul, h, one_pow]
  rw [h, six, coin_one]

/-- **A clump has a floor.** `s` are the charges, `±1`, and `G` is a pull whose energy is never below zero for any charges at these places, with the same `G₀` at one place. The sum over the ordered pairs is not below `−G₀` for each carrier, so the pull of a clump is not below `−G₀/2` for each. -/
theorem pull_has_floor {n : ℕ} (G : Fin n → Fin n → ℝ) (G₀ : ℝ) (own : ∀ a, G a a = G₀) (pos : ∀ c : Fin n → ℝ, 0 ≤ ∑ a, ∑ b, c a * c b * G a b) (s : Fin n → ℝ) (unit : ∀ a, s a * s a = 1) :
    -(n * G₀) ≤ ∑ a, ∑ b, if a = b then 0 else s a * s b * G a b := by
  have h := pos s
  have e : ∑ a, ∑ b, s a * s b * G a b = (∑ a, ∑ b, if a = b then 0 else s a * s b * G a b) + n * G₀ := by
    have (a b : Fin n) : s a * s b * G a b = (if a = b then 0 else s a * s b * G a b) + if a = b then G₀ else 0 := by
      split_ifs with k
      · subst k; rw [unit, own]; ring
      · ring
    calc _ = ∑ a, ∑ b, ((if a = b then 0 else s a * s b * G a b) + if a = b then G₀ else 0) := sum_congr rfl fun a _ => sum_congr rfl fun b _ => this a b
      _ = _ := by simp [sum_add_distrib]
  linarith

/-! ## The flow and a field -/

omit [DecidableEq X] in
/-- **A held flow is no current.** On each link the weight at the two ends is the same, and the hop exchanges them. -/
theorem no_current (f : Fin 3 → X → ℂ) (x : X) (j : Fin 3) : ‖ends d f (x, (j, true))‖ = ‖ends d f (x + d j, (j, false))‖ := by simp [ends]

omit [DecidableEq X] in
/-- **Two flows have no current between them.** The part of the hop that is odd in the phase of a link reads the difference of the two ends, and it is zero for each pair of flows. So to first order two carriers in flows give each other no light. -/
theorem no_exchange (f g : Fin 3 → X → ℂ) (x : X) (j : Fin 3) : star (ends d f (x, (j, true))) * ends d g (x, (j, true)) - star (ends d f (x + d j, (j, false))) * ends d g (x + d j, (j, false)) = 0 := by simp [ends]

/-- **No given phases on the links take a rate below `μ`.** `S` is the hop with any phases, and `P` reads the sum of the six ways. -/
theorem rate_floor {n : Type*} [Fintype n] [DecidableEq n] {S P : Matrix n n ℂ} (s : S * S = 1) (sh : Sᴴ = S) (p : P * P = P) (ph : Pᴴ = P) {μ ω : ℝ} {v : n → ℂ} (hv : v ≠ 0)
    (wave : (S * (Complex.exp (Complex.I * μ) • P - Complex.exp (-(Complex.I * μ)) • (1 - P))) *ᵥ v = Complex.exp (-(Complex.I * ω)) • v) : Real.cos ω ^ 2 ≤ Real.cos μ ^ 2 := by
  have square (Q : Matrix n n ℂ) (q : Q * Q = Q) (qh : Qᴴ = Q) : ∃ a : ℝ, 0 ≤ a ∧ star v ⬝ᵥ (Q *ᵥ v) = a := by
    refine ⟨∑ i, ‖(Q *ᵥ v) i‖ ^ 2, by positivity, ?_⟩
    rw [← JointStep.dot_norm, star_mulVec, qh, ← dotProduct_mulVec, mulVec_mulVec, q]
  obtain ⟨a, a0, ha⟩ := square P p ph
  obtain ⟨b, b0, hb⟩ := square (1 - P) (by rw [mul_sub, mul_one, sub_mul, one_mul, p]; abel) (by rw [conjTranspose_sub, conjTranspose_one, ph])
  have whole : 0 < a + b := by
    have t : star v ⬝ᵥ v = ((a + b : ℝ) : ℂ) := by
      push_cast; rw [← ha, ← hb, sub_mulVec, one_mulVec, dotProduct_sub]; ring
    rw [JointStep.dot_norm] at t
    have t' : ∑ c, ‖v c‖ ^ 2 = a + b := by exact_mod_cast t
    rw [← t']
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
  -- the overlap of `v` with `S v` is a real number
  have back : S *ᵥ v = Complex.exp (Complex.I * ω) • ((Complex.exp (Complex.I * μ) • P - Complex.exp (-(Complex.I * μ)) • (1 - P)) *ᵥ v) := by
    have := congrArg (S *ᵥ ·) wave
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, s, Matrix.one_mul, mulVec_smul] at this
    rw [this, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  have h1 : star v ⬝ᵥ (S *ᵥ v) = Complex.exp (Complex.I * ω) * (Complex.exp (Complex.I * μ) * a - Complex.exp (-(Complex.I * μ)) * b) := by
    rw [back, dotProduct_smul, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, ha, hb]; simp only [smul_eq_mul]
  have h2 : star (star v ⬝ᵥ (S *ᵥ v)) = star v ⬝ᵥ (S *ᵥ v) := by
    have t := star_dotProduct v (S *ᵥ v)
    rw [star_mulVec, sh, ← dotProduct_mulVec] at t
    exact t.symm
  have im : Real.sin (ω + μ) * a = Real.sin (ω - μ) * b := by
    have e : star v ⬝ᵥ (S *ᵥ v) = Complex.exp (((ω + μ : ℝ) : ℂ) * Complex.I) * a - Complex.exp (((ω - μ : ℝ) : ℂ) * Complex.I) * b := by
      rw [h1, mul_sub, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
    have z := Complex.conj_eq_iff_im.1 h2
    rw [e] at z
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im] at z
    linarith
  have prod : 0 ≤ Real.sin (ω + μ) * Real.sin (ω - μ) := by
    have e : Real.sin (ω + μ) * Real.sin (ω - μ) * (a + b) = Real.sin (ω - μ) ^ 2 * b + Real.sin (ω + μ) ^ 2 * a - (Real.sin (ω + μ) - Real.sin (ω - μ)) * (Real.sin (ω + μ) * a - Real.sin (ω - μ) * b) := by ring
    rw [im, sub_self, mul_zero, sub_zero] at e
    have : 0 ≤ Real.sin (ω + μ) * Real.sin (ω - μ) * (a + b) := by rw [e]; positivity
    exact nonneg_of_mul_nonneg_left this whole
  rw [Real.sin_add, Real.sin_sub] at prod
  nlinarith [Real.sin_sq_add_cos_sq ω, Real.sin_sq_add_cos_sq μ]

/-! ## What a kick does -/

/-- All six ways alike, after a hop with the momentum `k`. The waves with the momentum `k` are in the span of `wave 0` and `wave k`. -/
def wave (k : Fin 3 → ℝ) : Way → ℂ := fun a => (((√6)⁻¹ : ℝ) : ℂ) * ph k (JointStep.flip a)

theorem wave_dot (k K : Fin 3 → ℝ) : star (wave k) ⬝ᵥ wave K = (ForwardStep.mean (K - k) : ℂ) := by
  have r : (starRingEnd ℂ) (((√6)⁻¹ : ℝ) : ℂ) = (((√6)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have t (a : Way) : star (wave k) a * wave K a = 1 / 6 * ph (K - k) (JointStep.flip a) := by
    have p : star (ph k (JointStep.flip a)) * ph K (JointStep.flip a) = ph (K - k) (JointStep.flip a) := by
      obtain ⟨j, s⟩ := a
      cases s <;> simp [ph, JointStep.flip, ← Complex.exp_conj, ← Complex.exp_add] <;> congr 1 <;> ring
    simp only [wave, Pi.star_apply, star_mul', RCLike.star_def, r] at p ⊢
    rw [← six_share, ← p]; ring
  simp only [dotProduct, t, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_bool, JointStep.flip, Bool.not_true, Bool.not_false]
  have c (j : Fin 3) := (sum_ph (K - k) j).1
  simp only [add_comm (ph (K - k) (_, false)), c, Fin.sum_univ_three, ForwardStep.mean]
  push_cast; ring

/-- **What a kick takes out of the waves.** `r` is the part of the state that is at right angles to both states of the new span, times `1 − b²`. Its share of the state is `(1 − a² − b² − c² + 2abc) / (1 − b²)`. -/
theorem leak (k θ : Fin 3 → ℝ) : let a := ForwardStep.mean k; let b := ForwardStep.mean (k + θ); let c := ForwardStep.mean θ
    let r := ((1 - b ^ 2 : ℝ) : ℂ) • wave k - ((a - b * c : ℝ) : ℂ) • wave 0 - ((c - a * b : ℝ) : ℂ) • wave (k + θ)
    star (wave 0) ⬝ᵥ r = 0 ∧ star (wave (k + θ)) ⬝ᵥ r = 0 ∧ star r ⬝ᵥ r = (((1 - b ^ 2) * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) : ℝ) : ℂ) := by
  intro a b c r
  have ev (K : Fin 3 → ℝ) : ForwardStep.mean (-K) = ForwardStep.mean K := by simp [ForwardStep.mean]
  have m0 : ForwardStep.mean 0 = 1 := by simp [ForwardStep.mean]; norm_num
  have d00 : star (wave 0) ⬝ᵥ wave 0 = 1 := by rw [wave_dot]; simp [m0]
  have d0k : star (wave 0) ⬝ᵥ wave k = (a : ℂ) := by rw [wave_dot, sub_zero]
  have d0t : star (wave 0) ⬝ᵥ wave (k + θ) = (b : ℂ) := by rw [wave_dot, sub_zero]
  have dk0 : star (wave k) ⬝ᵥ wave 0 = (a : ℂ) := by rw [wave_dot, zero_sub, ev]
  have dkk : star (wave k) ⬝ᵥ wave k = 1 := by rw [wave_dot, sub_self]; simp [m0]
  have dkt : star (wave k) ⬝ᵥ wave (k + θ) = (c : ℂ) := by rw [wave_dot, add_sub_cancel_left]
  have dt0 : star (wave (k + θ)) ⬝ᵥ wave 0 = (b : ℂ) := by rw [wave_dot, zero_sub, ev]
  have dtk : star (wave (k + θ)) ⬝ᵥ wave k = (c : ℂ) := by rw [wave_dot, sub_add_cancel_left, ev]
  have dtt : star (wave (k + θ)) ⬝ᵥ wave (k + θ) = 1 := by rw [wave_dot, sub_self]; simp [m0]
  have h0 : star (wave 0) ⬝ᵥ r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, d00, d0k, d0t]; push_cast; ring
  have ht : star (wave (k + θ)) ⬝ᵥ r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, dt0, dtk, dtt]; push_cast; ring
  refine ⟨h0, ht, ?_⟩
  have hk : star (wave k) ⬝ᵥ r = ((1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c : ℝ) : ℂ) := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, dk0, dkk, dkt]; push_cast; ring
  have e : star r = ((1 - b ^ 2 : ℝ) : ℂ) • star (wave k) - ((a - b * c : ℝ) : ℂ) • star (wave 0) - ((c - a * b : ℝ) : ℂ) • star (wave (k + θ)) := by
    simp only [r, star_sub, star_smul, RCLike.star_def, Complex.conj_ofReal]
  rw [e, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, h0, ht, hk]
  push_cast; simp

/-- The share that leaks, times `1 − b²`. -/
def lost (k θ : Fin 3 → ℝ) : ℝ := 1 - ForwardStep.mean k ^ 2 - ForwardStep.mean (k + θ) ^ 2 - ForwardStep.mean θ ^ 2 + 2 * ForwardStep.mean k * ForwardStep.mean (k + θ) * ForwardStep.mean θ

/-- **A wave at rest loses nothing**, for each kick. -/
theorem rest_keeps (θ : Fin 3 → ℝ) : lost 0 θ = 0 := by
  have m0 : ForwardStep.mean 0 = 1 := by simp [ForwardStep.mean]; norm_num
  rw [lost, m0, zero_add]; ring

/-- **Nor does a wave along the diagonal of space that is kicked along it.** -/
theorem straight_keeps (s t : ℝ) : lost (LightPrice.diagonal s) (LightPrice.diagonal t) = 0 := by
  rw [lost, show LightPrice.diagonal s + LightPrice.diagonal t = LightPrice.diagonal (s + t) from rfl, LightPrice.mean_diagonal, LightPrice.mean_diagonal, LightPrice.mean_diagonal, Real.cos_add]
  have a := Real.sin_sq_add_cos_sq s
  have b := Real.sin_sq_add_cos_sq t
  have e : (Real.sin s * Real.sin t) ^ 2 = (1 - Real.cos s ^ 2) * (1 - Real.cos t ^ 2) := by rw [mul_pow]; congr 1 <;> linarith
  linear_combination -e

/-- **There are kicks that take all of the state out**: the share is `1`. -/
theorem leaks : let k := LightPrice.diagonal (Real.pi / 2); let θ : Fin 3 → ℝ := ![-(Real.pi / 2), 0, Real.pi]
    lost k θ / (1 - ForwardStep.mean (k + θ) ^ 2) = 1 := by
  have a : ForwardStep.mean (LightPrice.diagonal (Real.pi / 2)) = 0 := by rw [LightPrice.mean_diagonal, Real.cos_pi_div_two]
  have c : ForwardStep.mean ![-(Real.pi / 2), 0, Real.pi] = 0 := by simp [ForwardStep.mean]
  have b : ForwardStep.mean (LightPrice.diagonal (Real.pi / 2) + ![-(Real.pi / 2), 0, Real.pi]) = 1 / 3 := by
    have : Real.cos (Real.pi / 2 + Real.pi) = 0 := by rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    simp [ForwardStep.mean, LightPrice.diagonal, this]
  simp only [lost, a, b, c]; norm_num

/-- The six phases are independent. -/
theorem phases_apart {p q : Type*} (Y : Way → Matrix p q ℂ) (h : ∀ k, ∑ a, ph k a • Y a = 0) (a : Way) : Y a = 0 := by
  have pp (j : Fin 3) : Y (j, true) + Y (j, false) = 0 := by
    have h0 := h 0
    have h1 := h (Pi.single j Real.pi)
    have d : ∑ a, ph 0 a • Y a - ∑ a, ph (Pi.single j Real.pi) a • Y a = (2 : ℂ) • (Y (j, true) + Y (j, false)) := by
      rw [← sum_sub_distrib, Fintype.sum_prod_type, sum_eq_single j]
      · simp [ph, Complex.exp_neg, mul_comm Complex.I]; module
      · intro i _ ij; simp [ph, Pi.single_eq_of_ne ij]
      · simp
    rw [h0, h1, sub_zero] at d
    exact (smul_eq_zero.1 d.symm).resolve_left two_ne_zero
  have mm (j : Fin 3) : Y (j, true) - Y (j, false) = 0 := by
    have h0 := h (Pi.single j (Real.pi / 2))
    have h1 := h (Pi.single j (-(Real.pi / 2)))
    have e : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    have e' : Complex.exp (-(Complex.I * (Real.pi / 2))) = -Complex.I := by rw [Complex.exp_neg, e, Complex.inv_I]
    have d : ∑ a, ph (Pi.single j (Real.pi / 2)) a • Y a - ∑ a, ph (Pi.single j (-(Real.pi / 2))) a • Y a = (2 * Complex.I) • (Y (j, true) - Y (j, false)) := by
      rw [← sum_sub_distrib, Fintype.sum_prod_type, sum_eq_single j]
      · simp [ph, e, e']; module
      · intro i _ ij; simp [ph, Pi.single_eq_of_ne ij]
      · simp
    rw [h0, h1, sub_zero] at d
    exact (smul_eq_zero.1 d.symm).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  obtain ⟨j, s⟩ := a
  have e : (2 : ℂ) • Y (j, true) = 0 := by
    have : (2 : ℂ) • Y (j, true) = (Y (j, true) + Y (j, false)) + (Y (j, true) - Y (j, false)) := by rw [two_smul]; abel
    rw [this, pp, mm, add_zero]
  have t : Y (j, true) = 0 := (smul_eq_zero.1 e).resolve_left two_ne_zero
  cases s
  · have := pp j; rwa [t, zero_add] at this
  · exact t

/-- **What is kept under each kick has six dimensions.** `A` are the six parts of a step with exact norm. `J` puts the kept part in the register, and it is the same for each momentum. The carrier in it can go each way. -/
theorem kept_needs_six {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Way → Matrix n n ℂ) (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (J : Matrix n m ℂ) (iso : Jᴴ * J = 1)
    (kept : ∀ k, ∃ M : Matrix m m ℂ, (∑ a, ph k a • A a) * J = J * M) (goes : ∀ a, A a * J ≠ 0) : 6 ≤ Fintype.card m := by
  have copy (a : Way) : A a * J = J * (Jᴴ * (A a * J)) := by
    have z := phases_apart (fun a => A a * J - J * (Jᴴ * (A a * J))) (fun k => by
      obtain ⟨M, hM⟩ := kept k
      have e : ∑ a, ph k a • (A a * J - J * (Jᴴ * (A a * J))) = (∑ a, ph k a • A a) * J - J * (Jᴴ * ((∑ a, ph k a • A a) * J)) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_sub, sum_sub_distrib]
      rw [e, hM, ← Matrix.mul_assoc Jᴴ, iso, Matrix.one_mul, sub_self]) a
    exact sub_eq_zero.1 z
  have w := no_copy (w := fun a => Jᴴ * (A a * J)) (A := A) J iso copy o
  have nz (a : Way) : Jᴴ * (A a * J) ≠ 0 := fun h => goes a (by rw [copy a, h, Matrix.mul_zero])
  simpa using enough_room (fun a => Jᴴ * (A a * J)) (fun a b ab => w a b ab) nz

/-! ## The test on known records -/

open Execution.MovingRecord in
/-- **The light record is held exactly if its mass is not zero.** -/
theorem light_held (ε m : ℝ) : Held (recordGenerator ε m) (lightEnergy ε m) (lightMode ε m) (fun i => i = 0) ↔ m ≠ 0 := by
  constructor
  · rintro h rfl
    refine h.joined ?_
    funext i; fin_cases i <;> simp [cut, lightMode, mulVec, dotProduct]
  · intro hm
    have b := lightMode_both ε m hm
    refine ⟨fun h => b.1 (congrFun h 0), light_mode ε m, fun h => ?_⟩
    have := congrFun h 1
    simp [cut, lightMode, recordGenerator, PersistenceMechanics.UnitaryPillars.generator, mulVec, dotProduct, hm] at this

open Execution.RestProtocol in
/-- **The rest record is held.** Its parts are the two walls. -/
theorem rest_held (d : ℝ) : Held (ReferenceDetuning.Hw d 0) (restEnergy d) (restMode d) (fun x => x.isLeft) := by
  refine ⟨fun h => ?_, rest_mode d, fun h => ?_⟩
  · simpa [restMode] using congrFun h (Sum.inl 2)
  · have := congrFun h (Sum.inr 0)
    simp [cut, restMode, ReferenceDetuning.Hw, ConcreteFermion.beta, ConcreteFermion.gamma, DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, fromBlocks, mulVec, vecMul, dotProduct, Fin.sum_univ_four, Fintype.sum_sum_type] at this

end E8Action.Circulation
