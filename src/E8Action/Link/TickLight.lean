import E8Action.ForwardStep
import E8Action.Link.LinkRate
import E8Action.ResponseLaw

/-!
# Light on the links that matter uses

**Which links?** A link holds the phase of a hop (`GaugeTransport`). Matter hops with the six ticks of spacetime (`E8Transitions.RestTicks.every_tick_hops`, `ForwardStep`), one hop along an axis. So the phases that matter meets are on the links along the axes. `LinkRate` put them on the twelve links of space, the slice of D₄. `slice_falls_behind`: there each price that lets fields persist makes light slower than matter. This module puts them where matter hops.

**The rule** is that of `LinkRate`: a link has a phase and a rate, the phase gains the rate, and the rate loses `g` times the cost. The smallest closed way of ticks is a square, so the cost is that of the squares (`square`, `cost`). The general part of `LinkRate` holds here: the rule loses nothing (`step_back`), the net rate out of a place is kept (`charge_kept`), and so is an energy (`energy_kept`).
* The rate is the electric field `E`, on the links. The phase around a square is the magnetic field `B`, on the squares. There are three of each and **no other numbers**.
* `frame_blind`: a change of the local frames does not show.
* `cost_wave`, `goes`: in every direction two waves go across, with `4 sin² (ω/2) = g · 4 Σ sin² (Kⱼ/2)`.

**The price is `1/3` or just below it.**
* `above_runs`: from `1/3` on, the shortest wave runs away. Above it the growth is exponential.
* `below_slow`: below `1/3` light is slower than matter without mass, at every momentum. `LightPrice.gives_off`: charged matter with the rest phase `μ` then gives off light for ever, if `3g < cos² μ`.
* `same_cone`: **at `1/3` light has exactly the cone of matter, at every momentum and in every direction.** `LightPrice.never`: there no matter can give off light by itself, at any speed. It also can not a little below, down to `cos² μ / 3` for the rest phase `μ` (`ShortestWave.inside`).
* **`1/3` itself does not hold on a closed world, for small phases.** The one shortest wave grows by one step for each tick, and one hop or one closed square of flux starts it (`ShortestWave`). All other waves together stay bounded (`LightPrice.local_start`). Below `1/3` every field on every closed world stays bounded (`ShortestWave.all_held`).

**The charge.** A charge that hops takes `q` off the rate of the link that it uses (`hop`).
* `hop_gauss`: the divergence of the rates changes by exactly the change of the charge, at each place.
* `cost_gauss`: the rule itself never changes the divergence, for any field, at any wavelength. **So a charge leaves no mark of its way.**
* `rest`, `slope_divergence`, `lap_six`: the field at rest is the slope of the potential of `ResponseLaw`. So it is the field of Coulomb, exactly, on each lattice.
* `wave_divergence`: on a wave the divergence is `2i Σ sin(Kⱼ/2) εⱼ`.
* There is no magnetic charge, because `B` is a phase around a square (`MaxwellLattice.no_magnetic_charge`).

**Premises.** That a link has a rate, as in `LinkRate`. That the cost is the square of the phase around a square, so small phases. That a hop writes on its own link only, and along it. The size `q` is in `WholeRate`: it is one whole unit of the rate, and it is the coupling `4π α/√3`.

**What this replaces.** A second law of light, a pair of a carrier and an empty line, was in the repo for a day (git: `src/E8Action/CarrierPair.lean`, `PairHold`, `SharedWave`, `LinkField` at `5337fb0a`). In long waves it has the same Maxwell equations. But it has ten more numbers that nothing uses, it leaves marks in short waves, and its two parts can not be matter.
-/

noncomputable section
open Finset
namespace E8Action.TickLight
open ForwardStep

/-! ## On the links -/

section links
variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

omit [DecidableEq X] in
/-- `E j x` is on the link from `x` to `x + d j`. What goes out of a place, less what comes in. -/
def divergence (E : Fin 3 → X → ℂ) (x : X) : ℂ := ∑ j, (E j x - E j (x - d j))

/-- A charge `q` goes from `x` to `x + d j`. -/
def hop (E : Fin 3 → X → ℂ) (q : ℂ) (j : Fin 3) (x : X) : Fin 3 → X → ℂ := fun i y => E i y - if i = j ∧ y = x then q else 0

/-- **The hop keeps the law of Gauss.** -/
theorem hop_gauss (E : Fin 3 → X → ℂ) (q : ℂ) (j : Fin 3) (x y : X) :
    divergence d (hop E q j x) y = divergence d E y + ((if y = x + d j then q else 0) - if y = x then q else 0) := by
  have s : ∑ i, ((if i = j ∧ y = x then q else 0) - if i = j ∧ y - d i = x then q else 0) = (if y = x then q else 0) - if y = x + d j then q else 0 := by
    rw [sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
    simp [sub_eq_iff_eq_add]
  rw [divergence, divergence, ← neg_sub (if y = x then q else 0), ← s, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [hop]; ring

omit [DecidableEq X] in
/-- **The slope of a potential.** -/
theorem slope_divergence (φ : X → ℂ) (x : X) : divergence d (fun j x => φ x - φ (x + d j)) x = ∑ j, (2 * φ x - φ (x + d j) - φ (x - d j)) := by
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_add_cancel]; ring

/-- **It is the response of `ResponseLaw`**, where the six neighbours are different places. -/
theorem lap_six [Fintype X] (six : Function.Injective fun a : Fin 3 × Bool => if a.2 then d a.1 else -d a.1) (φ : X → ℝ) (x : X) :
    ResponseLaw.lap (fun j => Equiv.addRight (d j)) φ x = ∑ j, (2 * φ x - φ (x + d j) - φ (x - d j)) := by
  classical
  set g : Fin 3 × Bool → X := fun a => x + if a.2 then d a.1 else -d a.1 with hg
  have inj : Function.Injective g := fun a b h => six (add_left_cancel h)
  have adj (y : X) : ResponseLaw.Adj (fun j => Equiv.addRight (d j)) x y ↔ y = x ∨ ∃ a, g a = y := by
    simp only [ResponseLaw.Adj, SplitUpdate.Near, Equiv.coe_addRight, Equiv.addRight_symm, hg, Prod.exists, Bool.exists_bool, Fin.exists_fin_succ]
    simp [eq_comm]
    tauto
  have z (y : X) (h : y ∉ univ.image g) : ResponseLaw.summand (fun j => Equiv.addRight (d j)) φ x y = 0 := by
    unfold ResponseLaw.summand ResponseLaw.w
    split_ifs with k
    · rcases (adj y).1 k with rfl | ⟨a, ha⟩
      · simp
      · exact absurd (mem_image.2 ⟨a, mem_univ _, ha⟩) h
    · simp
  rw [ResponseLaw.lap, ← sum_subset (subset_univ (univ.image g)) fun y _ h => z y h, sum_image inj.injOn, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have one (a) : ResponseLaw.summand (fun j => Equiv.addRight (d j)) φ x (g a) = φ x - φ (g a) := by
    unfold ResponseLaw.summand ResponseLaw.w
    rw [ite_eq_left ((adj _).2 (.inr ⟨a, rfl⟩)), one_mul]
  rw [Fintype.sum_bool, one, one]
  simp only [hg, ite_true, Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
  ring
end links

/-- **The divergence of a wave.** `ε j` is the size on the links along `j`, read at their middle. -/
theorem wave_divergence (K : Fin 3 → ℝ) (ε : Fin 3 → ℂ) (x : Fin 3 → ℤ) :
    divergence (fun j => Pi.single j (1 : ℤ)) (fun j y => ε j * Complex.exp (Complex.I * ((∑ i, K i * y i) + K j / 2 : ℝ))) x =
      2 * Complex.I * (∑ j, Complex.sin (K j / 2 : ℝ) * ε j) * Complex.exp (Complex.I * (∑ i, K i * x i : ℝ)) := by
  rw [divergence, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have e : ∑ i, K i * (((x - Pi.single j 1 : Fin 3 → ℤ) i : ℤ) : ℝ) = ∑ i, K i * (x i : ℝ) - K j := by
    simp [mul_sub, sum_sub_distrib, Pi.single_apply]
  rw [e, Complex.sin]
  have a : Complex.exp (Complex.I * ((∑ i, K i * (x i : ℝ)) + K j / 2 : ℝ)) = Complex.exp (Complex.I * (∑ i, K i * (x i : ℝ) : ℝ)) * Complex.exp ((K j / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have b : Complex.exp (Complex.I * ((∑ i, K i * (x i : ℝ)) - K j + K j / 2 : ℝ)) = Complex.exp (Complex.I * (∑ i, K i * (x i : ℝ) : ℝ)) * Complex.exp (-(K j / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [a, b]
  linear_combination ((ε j) * Complex.exp (Complex.I * (∑ i, K i * (x i : ℝ) : ℝ)) * (Complex.exp ((K j / 2 : ℝ) * Complex.I) - Complex.exp (-(K j / 2 : ℝ) * Complex.I))) * Complex.I_sq

/-! ## The rule -/

section rule
variable {X : Type*} [AddCommGroup X] (d : Fin 3 → X)

/-- Around the square on the ticks `i` and `j`. -/
def square (A : Fin 3 → X → ℂ) (i j : Fin 3) (x : X) : ℂ := A i x + A j (x + d i) - A i (x + d j) - A j x

/-- What the squares at a link ask of it. It is the variation of the sum of all `square ^ 2 / 2`. -/
def cost (A : Fin 3 → X → ℂ) (j : Fin 3) (x : X) : ℂ := ∑ i, (square d A i j (x - d i) - square d A i j x)

/-- A history of the phases. The rate of a link is the change of its phase, and it loses `g` times the cost. -/
def Moves (g : ℂ) (A : ℕ → Fin 3 → X → ℂ) : Prop := ∀ n j x, A (n + 2) j x - 2 * A (n + 1) j x + A n j x = -g * cost d (A (n + 1)) j x

/-- **Second differences and the slope of the divergence.** -/
theorem cost_eq (A : Fin 3 → X → ℂ) (j : Fin 3) (x : X) :
    cost d A j x = ∑ i, (2 * A j x - A j (x + d i) - A j (x - d i)) + (divergence d A (x + d j) - divergence d A x) := by
  rw [divergence, divergence, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [square, sub_add_cancel, sub_add_eq_add_sub]
  ring

/-- **A change of the local frames does not show.** -/
theorem frame_blind (A : Fin 3 → X → ℂ) (χ : X → ℂ) : cost d (fun j x => A j x + (χ (x + d j) - χ x)) = cost d A := by
  funext j x
  refine sum_congr rfl fun i _ => ?_
  simp only [square, add_right_comm x (d j) (d i), add_right_comm (x - d i) (d j) (d i)]
  ring

/-- **The rule never changes the divergence of the rates**, at any place and for any field. So no way of a charge leaves a mark but the charge itself. -/
theorem cost_gauss (A : Fin 3 → X → ℂ) (x : X) : divergence d (cost d A) x = 0 := by
  have e : divergence d (cost d A) x = ∑ j, ∑ i, ((square d A i j (x - d i) - square d A i j x) - (square d A i j (x - d j - d i) - square d A i j (x - d j))) := by
    simp only [divergence, cost, sum_sub_distrib]
  have a : ∑ j, ∑ i, ((square d A i j (x - d i) - square d A i j x) - (square d A i j (x - d j - d i) - square d A i j (x - d j))) =
      -∑ j, ∑ i, ((square d A i j (x - d i) - square d A i j x) - (square d A i j (x - d j - d i) - square d A i j (x - d j))) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have o (y : X) : square d A j i y = -square d A i j y := by simp only [square]; ring
    rw [o, o, o, o, sub_right_comm x (d i) (d j)]
    ring
  rw [e]
  exact self_eq_neg.1 a
end rule

/-! ## Waves -/

/-- The wave with the momentum `K` and the sizes `ε`, read at the middle of each link. -/
def wave (K : Fin 3 → ℝ) (ε : Fin 3 → ℂ) (j : Fin 3) (x : Fin 3 → ℤ) : ℂ := ε j * Complex.exp (Complex.I * ((∑ i, K i * x i) + K j / 2 : ℝ))

/-- One hop along an axis. -/
def unit (j : Fin 3) : Fin 3 → ℤ := Pi.single j 1

/-- Four times the sum of `sin² (Kⱼ/2)`. -/
def size (K : Fin 3 → ℝ) : ℝ := 4 * ∑ j, Real.sin (K j / 2) ^ 2

/-- **A wave across.** If the sizes have no part along the momentum, the cost is `size K` times the wave, in every direction. There are two such waves for each momentum. -/
theorem cost_wave (K : Fin 3 → ℝ) (ε : Fin 3 → ℂ) (across : ∑ j, Complex.sin (K j / 2 : ℝ) * ε j = 0) (j : Fin 3) (x : Fin 3 → ℤ) :
    cost unit (wave K ε) j x = size K * wave K ε j x := by
  have z (y) : divergence unit (wave K ε) y = 0 := by
    have := wave_divergence K ε y
    rw [across, mul_zero, zero_mul] at this
    exact this
  rw [cost_eq, z, z, sub_zero, add_zero]
  have one (i : Fin 3) : 2 * wave K ε j x - wave K ε j (x + unit i) - wave K ε j (x - unit i) = (4 * Real.sin (K i / 2) ^ 2 : ℝ) * wave K ε j x := by
    have p : ∑ l, K l * (((x + unit i) l : ℤ) : ℝ) = ∑ l, K l * (x l : ℝ) + K i := by simp [unit, mul_add, sum_add_distrib, Pi.single_apply]
    have m : ∑ l, K l * (((x - unit i) l : ℤ) : ℝ) = ∑ l, K l * (x l : ℝ) - K i := by simp [unit, mul_sub, sum_sub_distrib, Pi.single_apply]
    simp only [wave, p, m]
    generalize ∑ l, K l * (x l : ℝ) = S
    have a : Complex.exp (Complex.I * ((S + K i) + K j / 2 : ℝ)) = Complex.exp (Complex.I * (S + K j / 2 : ℝ)) * Complex.exp ((K i : ℝ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have b : Complex.exp (Complex.I * ((S - K i) + K j / 2 : ℝ)) = Complex.exp (Complex.I * (S + K j / 2 : ℝ)) * Complex.exp (-(K i : ℝ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have c : Complex.exp ((K i : ℝ) * Complex.I) + Complex.exp (-(K i : ℝ) * Complex.I) = ((2 - 4 * Real.sin (K i / 2) ^ 2 : ℝ) : ℂ) := by
      have h : 2 - 4 * Real.sin (K i / 2) ^ 2 = 2 * Real.cos (K i) := by rw [Real.sin_sq_eq_half_sub]; ring_nf
      rw [h]; push_cast [Complex.cos]; ring
    rw [a, b]
    push_cast at c ⊢
    linear_combination -(ε j * Complex.exp (Complex.I * (S + K j / 2))) * c
  rw [sum_congr rfl fun i _ => one i, ← sum_mul, size, mul_sum]
  push_cast; ring

/-- **It goes** if `4 sin² (ω/2) = g · size K`. -/
theorem goes {K : Fin 3 → ℝ} {ε : Fin 3 → ℂ} (across : ∑ j, Complex.sin (K j / 2 : ℝ) * ε j = 0) {g ω : ℝ} (h : 4 * Real.sin (ω / 2) ^ 2 = g * size K) :
    Moves unit g fun n j x => Complex.exp (-(Complex.I * (ω * n : ℝ))) * wave K ε j x := by
  intro n j x
  have s : cost unit (fun j x => Complex.exp (-(Complex.I * (ω * (n + 1 : ℕ) : ℝ))) * wave K ε j x) j x = Complex.exp (-(Complex.I * (ω * (n + 1 : ℕ) : ℝ))) * cost unit (wave K ε) j x := by
    simp only [cost, square, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  dsimp only
  rw [s, cost_wave K ε across]
  have a : Complex.exp (-(Complex.I * (ω * (n + 2 : ℕ) : ℝ))) = Complex.exp (-(Complex.I * (ω * (n + 1 : ℕ) : ℝ))) * Complex.exp (-(ω : ℝ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have b : Complex.exp (-(Complex.I * (ω * n : ℝ))) = Complex.exp (-(Complex.I * (ω * (n + 1 : ℕ) : ℝ))) * Complex.exp ((ω : ℝ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have c : Complex.exp ((ω : ℝ) * Complex.I) + Complex.exp (-(ω : ℝ) * Complex.I) = 2 - (g : ℂ) * (size K : ℝ) := by
    have h' : 2 - g * size K = 2 * Real.cos ω := by rw [← h, Real.sin_sq_eq_half_sub]; ring_nf
    have := congrArg (fun r : ℝ => (r : ℂ)) h'
    push_cast at this
    rw [this, Complex.cos]; ring
  rw [a, b]
  linear_combination Complex.exp (-(Complex.I * (ω * (n + 1 : ℕ) : ℝ))) * wave K ε j x * c

/-! ## One price -/

/-- **At the price `1/3` light and matter have one cone**, at every momentum. The right side is the wave of the massless step of matter (`ForwardStep.walk_wave`). -/
theorem same_cone (K : Fin 3 → ℝ) (ω : ℝ) : 4 * Real.sin (ω / 2) ^ 2 = 1 / 3 * size K ↔ Real.cos ω = mean K := by
  rw [light_cone, size, Fin.sum_univ_three]; constructor <;> intro h <;> linarith

/-- **Below it light falls behind** at every momentum but zero. -/
theorem below_slow {g ω ω' : ℝ} (hg : g < 1 / 3) {K : Fin 3 → ℝ} (hK : mean K < 1) (w1 : ω ≤ Real.pi) (w0 : 0 ≤ ω') (light : 4 * Real.sin (ω / 2) ^ 2 = g * size K) (matter : Real.cos ω' = mean K) : ω < ω' := by
  have m := (same_cone K ω').2 matter
  have s : 0 < size K := by
    have h (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by rw [Real.sin_sq_eq_half_sub]; ring_nf
    rw [size, Fin.sum_univ_three, h, h, h]; unfold mean at hK; linarith
  have l : Real.cos ω' < Real.cos ω := by
    have h (x : ℝ) : 4 * Real.sin (x / 2) ^ 2 = 2 * (1 - Real.cos x) := by rw [Real.sin_sq_eq_half_sub]; ring_nf
    rw [h] at light m
    nlinarith
  by_contra c
  exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi w0 w1 (not_lt.1 c)) (not_le.2 l)

/-- The size of a wave after `n` updates, and its rate, from a kick of one unit. `l` is the price times `size K`. -/
def run (l : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => ((run l n).1 + (run l n).2, (run l n).2 - l * ((run l n).1 + (run l n).2))

/-- A wave after a kick follows the rule. -/
theorem kicked {K : Fin 3 → ℝ} {ε : Fin 3 → ℂ} (across : ∑ j, Complex.sin (K j / 2 : ℝ) * ε j = 0) (g : ℝ) : Moves unit g fun n j x => (run (g * size K) n).1 * wave K ε j x := by
  intro n j x
  have s : cost unit (fun j x => ((run (g * size K) (n + 1)).1 : ℂ) * wave K ε j x) j x = (run (g * size K) (n + 1)).1 * cost unit (wave K ε) j x := by
    simp only [cost, square, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  dsimp only
  rw [s, cost_wave _ ε across]
  simp only [run]; push_cast; ring

theorem size_corner : size (fun _ => Real.pi) = 12 := by simp [size]; norm_num

/-- **From the price `1/3` on, the shortest wave runs away.** -/
theorem above_runs {g : ℝ} (hg : 1 / 3 ≤ g) {ε : Fin 3 → ℂ} (across : ∑ j, ε j = 0) :
    (Moves unit g fun n j x => (run (12 * g) n).1 * wave (fun _ => Real.pi) ε j x) ∧ ∀ n : ℕ, (n : ℝ) ≤ |(run (12 * g) n).1| := by
  constructor
  · have := kicked (K := fun _ => Real.pi) (ε := ε) (by simpa using across) g
    rwa [size_corner, mul_comm g] at this
  · have key (n : ℕ) : (n : ℝ) ≤ (-1) ^ n * -(run (12 * g) n).1 ∧ 1 ≤ (-1) ^ n * (2 * (run (12 * g) n).1 + (run (12 * g) n).2) := by
      induction n with
      | zero => simp [run]
      | succ n ih =>
        obtain ⟨a, b⟩ := ih
        have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
        simp only [run, pow_succ]
        push_cast
        constructor
        · nlinarith
        · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ g - 1 / 3) (by linarith : (0:ℝ) ≤ (-1) ^ n * -(run (12 * g) n).1 + (-1) ^ n * (2 * (run (12 * g) n).1 + (run (12 * g) n).2))]
    intro n
    have := (key n).1
    have e : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    calc (n : ℝ) ≤ (-1) ^ n * -(run (12 * g) n).1 := this
      _ ≤ |(-1) ^ n * -(run (12 * g) n).1| := le_abs_self _
      _ = _ := by rw [abs_mul, e, one_mul, abs_neg]

/-- **The links of space do not do.** On the slice of D₄ each price that lets fields persist makes light slower than matter along an axis. `2 h` is the phase for each hop. -/
theorem slice_falls_behind {g h ω ω' : ℝ} (g1 : g < 1 / 2) (h0 : 0 < h) (h1 : h < Real.pi / 3) (w1 : ω ≤ Real.pi) (link : 1 - Real.cos ω = 2 * g * (1 - Real.cos h)) (w0' : 0 ≤ ω')
    (fermion : Real.cos ω' = mean (Pi.single 0 (2 * h))) : ω < ω' := by
  have a : ω < h := LinkRate.slow g1 h0 (by linarith [Real.pi_pos]) w1 link
  refine a.trans ?_
  by_contra c
  have b : Real.cos h ≤ Real.cos ω' := Real.cos_le_cos_of_nonneg_of_le_pi w0' (by linarith [Real.pi_pos]) (not_lt.1 c)
  have p : 1 / 2 < Real.cos h := by
    rw [← Real.cos_pi_div_three]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h1
  have q : Real.cos h < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0
  rw [fermion] at b
  simp [mean, Real.cos_two_mul] at b
  nlinarith

/-- **The field at rest.** If no square has a phase around it, the sizes lie along the momentum, and their divergence fixes them. `s j` is `sin (Kⱼ/2)`. -/
theorem rest {s ε : Fin 3 → ℂ} (hs : ∑ j, s j * s j ≠ 0) (flat : ∀ i j, s i * ε j = s j * ε i) (j : Fin 3) : ε j = s j * (∑ i, s i * ε i) / ∑ i, s i * s i := by
  rw [eq_div_iff hs, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by linear_combination s i * flat i j

end E8Action.TickLight
