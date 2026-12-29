import E8Transitions.RestAndInertia

/-!
# Does E8 allow the way out, and what is weight?

**1. The mirrors of E8 do not allow the fifth matrix next to `beta`.** `RestAndInertia` has a way out for rest and inertia: rest at `beta` and the even part of a hop at `fifth`. A root acts by a reflection, and on the spin a reflection of space has two lifts.
* `first`: the lift `beta gamma alpha(n)` of `PinAction.reflection` keeps `beta` and turns `fifth`.
* `second`: the lift `beta alpha(n)` turns `beta` and keeps `fifth`.
* `one_line`: let `X = x beta + y fifth` be the rest term, and `X' = x' beta + y' fifth` the even part of a hop. **If one mirror keeps both, by either lift, they stand at one line.** Then the cross term is there in full (`RestAndInertia.between` at `±1`), and records of different mass do not fall alike.
* So the way out is open only if the step is not kept by mirrors, but only by pairs of them, the turns. `ParticleSubstrate.WilsonRoots.link_covariant` asks for the pairs only (`PositiveCover`). A step that is told by the twelve silent reflections with one lift has no way out.
* The step with two walls (`WilsonRoots.squaredSpeed`) has the same cross term, with the slope of the gap in front. It is smaller for light records and not zero.

**2. What is left is the size of a hop.** The cross term is `m/4`, with `m` the rest rate in prices of a hop. It is small if a record turns by very little in the time of a hop. `E8Substrate.ClockScale` reads one root update as `1/43` of the time of the electron. If this update is the hop of space, `m` is about `0.1` or more. Two things measured are against this:
* Free fall, by the cross term: `m` below about `10⁻⁹` (`RestAndInertia`).
* Light: a wave that turns by `π` for each tick at most has `43 π = 135` electron masses at most (`E8Action.Execution.ModeRecord.single_line_iff`), which is `69` MeV. Light with `10¹⁵` eV is seen. A heavy record can take more lines. A single wave of light can not.
* Light of high energy is not late by a measured amount. For a shift of the speed that goes as the square of the energy the limit is some `7 · 10¹¹` GeV (LHAASO, GRB 221009A). A lattice has a shift of this kind, so `m` is below about `10⁻¹⁵`, up to a factor that depends on the bill of the links.
**So the update that is counted `43` times is not the hop of space, or the hop is not as `RootHop` has it.** The first is a change of a reading and not of a number: `43` stays the count of updates in a refresh of a record, and one of these updates has room for many hops. Nothing here changes `Δ` or `α`. This is open.

**3. What is weight?** A record is spread out, and its slow side falls behind.
* `falls_behind`: left alone, two sides get out of step by the difference of their rates in each tick. This is a tilt of the wave, and a tilt is motion. So it falls, and in names that fall with it the two sides are in step again.
* `in_step_iff`: **to stay in place all parts have to turn at one rate. So something has to pay each part the difference, and this is the weight.** What holds a record in place pulls the slow side up. Free fall is what happens if nobody pays.
* `whole`: if the bonds of a system slow as its parts do, the whole has the factor of its parts. Then nothing inside shows the load, and a reading compares one slowed system with another.

**Premises.** Those of `LoadedHop` and `RestAndInertia`. In 1 a mirror acts on the spin by one of the two lifts, the same for the rest term and for the hop.
-/

noncomputable section
namespace E8Transitions.MirrorAndRest
open Matrix E8Action.ConcreteFermion E8Action.PinAction RestAndInertia

/-! ## 1. The two lifts of a mirror -/

/-- **The lift of `PinAction` keeps `beta` and turns `fifth`.** -/
theorem first (n : Fin 3 → ℝ) : reflection n * beta = beta * reflection n ∧ reflection n * fifth = -(fifth * reflection n) := by
  refine ⟨fixes_beta n, ?_⟩
  have c : spatial n * fifth = -(fifth * spatial n) := eq_neg_of_add_eq_zero_left (fifth_cross n)
  have f : beta * gamma * fifth = fifth * (beta * gamma) := by rw [fifth_is]; simp
  rw [reflection, mul_assoc, c, mul_neg, ← mul_assoc, f, mul_assoc]

/-- **The other lift turns `beta` and keeps `fifth`.** -/
theorem second (n : Fin 3 → ℝ) : beta * spatial n * beta = -(beta * (beta * spatial n)) ∧ beta * spatial n * fifth = fifth * (beta * spatial n) := by
  have c : spatial n * fifth = -(fifth * spatial n) := eq_neg_of_add_eq_zero_left (fifth_cross n)
  have d : spatial n * beta = -(beta * spatial n) := eq_neg_of_add_eq_zero_left (RootHop.cross n)
  have e : beta * fifth = -(fifth * beta) := eq_neg_of_add_eq_zero_right fifth_apart.2.2
  constructor
  · rw [mul_assoc, d, mul_neg]
  · rw [mul_assoc, c, mul_neg, ← mul_assoc, e, neg_mul, neg_neg, mul_assoc]

/-- It is a lift: it turns the direction `n` and keeps what is at a right angle. -/
theorem second_lifts {n v : Fin 3 → ℝ} (right : spatial n * spatial v + spatial v * spatial n = 0) :
    beta * spatial n * spatial n = -(spatial n * (beta * spatial n)) ∧ beta * spatial n * spatial v = spatial v * (beta * spatial n) := by
  have d (w : Fin 3 → ℝ) : spatial w * beta = -(beta * spatial w) := eq_neg_of_add_eq_zero_left (RootHop.cross w)
  constructor
  · rw [← mul_assoc, d, neg_mul, neg_neg]
  · rw [mul_assoc, eq_neg_of_add_eq_zero_left right, mul_neg, ← mul_assoc (spatial v), d, neg_mul, mul_assoc]

/-- A term that is as independent of the three directions as `beta`. -/
def term (x y : ℝ) : Spin := (x : ℂ) • beta + (y : ℂ) • fifth

theorem fifth_beta_apart {x : ℂ} {M : Spin} (hM : M * M = 1) (h : x • M = 0) : x = 0 := by
  have : (x • M) * M = 0 := by rw [h, zero_mul]
  rw [smul_mul_assoc, hM] at this
  simpa using congrFun (congrFun this 0) 0

/-- **A mirror that keeps both puts them on one line.** -/
theorem one_line {n : Fin 3 → ℝ} (unit : ∑ j, n j ^ 2 = 1) {x y x' y' : ℝ}
    (kept : (reflection n * term x y = term x y * reflection n ∧ reflection n * term x' y' = term x' y' * reflection n) ∨
      (beta * spatial n * term x y = term x y * (beta * spatial n) ∧ beta * spatial n * term x' y' = term x' y' * (beta * spatial n))) : x * y' = y * x' := by
  have r2 : reflection n * reflection n = 1 := by rw [reflection_square, unit]; simp
  have s2 : spatial n * spatial n = 1 := by rw [spatial_square, unit]; simp
  have a {x y : ℝ} (h : reflection n * term x y = term x y * reflection n) : y = 0 := by
    have e : (2 * y : ℂ) • (fifth * reflection n) = 0 := by
      have := sub_eq_zero.2 h.symm
      simp only [term, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, (first n).1, (first n).2, smul_neg] at this
      rw [← this]; module
    have m : (fifth * reflection n) * (reflection n * fifth) = 1 := by rw [mul_assoc, ← mul_assoc (reflection n), r2, one_mul, fifth_apart.1]
    have z : (2 * y : ℂ) • (1 : Spin) = 0 := by rw [← m, ← smul_mul_assoc, e, zero_mul]
    have := congrFun (congrFun z 0) 0
    simpa using this
  have b {x y : ℝ} (h : beta * spatial n * term x y = term x y * (beta * spatial n)) : x = 0 := by
    have e : (2 * x : ℂ) • (beta * (beta * spatial n)) = 0 := by
      have := sub_eq_zero.2 h.symm
      simp only [term, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, (second n).1, (second n).2, smul_neg] at this
      rw [← this]; module
    rw [← mul_assoc, beta_square, one_mul] at e
    have z : (2 * x : ℂ) • (1 : Spin) = 0 := by rw [← s2, ← smul_mul_assoc, e, zero_mul]
    have := congrFun (congrFun z 0) 0
    simpa using this
  rcases kept with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [a h, a h']; ring
  · rw [b h, b h']; ring

/-! ## 3. Weight -/

/-- How far two parts of a record of mass `m` are out of step after `t` ticks, at the shares `f` and `f'`. -/
theorem falls_behind (m f f' t : ℝ) : m * f * t - m * f' * t = m * (f - f') * t := by ring

/-- **To stay in step each part has to be paid the difference.** `pay x` is what the part at `x` gets in each tick. -/
theorem in_step_iff {X : Type*} (m : ℝ) (f pay : X → ℝ) (o : X) : (∀ x, m * f x + pay x = m * f o + pay o) ↔ ∀ x, pay x - pay o = m * (f o - f x) := by
  constructor <;> intro h x <;> linarith [h x]

/-- **The whole slows as its parts**, if the bond does too. -/
theorem whole {ι : Type*} (S : Finset ι) (m : ι → ℝ) (bond f : ℝ) : ∑ i ∈ S, f * m i - f * bond = f * (∑ i ∈ S, m i - bond) := by
  rw [← Finset.mul_sum]; ring

end E8Transitions.MirrorAndRest
