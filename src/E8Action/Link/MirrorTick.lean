import E8Action.Link.AnyTick
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Two ticks that are mirrors have one bill

E8 had two ticks and nothing that joins them. **The triangles** of the D₄ action weigh a history, and they take all four directions alike (`D4Gauge.area_isotropic`), but they are no rule of motion (`TriangleTime.no_weight`). **The pulse** `exp(−i H)` keeps a bill (`OnePulse`, `AnyTick`), but its total was put in by hand. Here the total comes from the weights.

**The tick as three systems.**

| Pillar | A. The room: the histories over a tick | B. The record: what goes on, with its bill | C. The interface: from a tick to the next |
| --- | --- | --- | --- |
| Protocol | A triangle is in one tick or at one time, and never in two ticks (`next_only`) | Two ticks are one act (`two`) | **The next tick is the mirror of this one** (`next_is_back`) |
| Map | A weight reads triangles only (`weigh`) | **There is exactly one bill** (`one_bill`) | What the act keeps, the bill keeps (`keeps`) |
| Margin | No weight of the act is below zero (`never_below`) | No whole turn can slip in, for a weight has none | No root goes further than one tick (`one_step`) |
| Toll | The weight of a triangle | The bill: hops and prices together, for any order in the tick (`with_hops`) | Only ratios are read (`AnyTick.unit`) |
| Governor | All four directions alike (`D4Gauge.area_isotropic`) | The bill is kept (`tick`) | The mirror keeps the lattice (`back_dot`, `back_sub`) |
| Capacity | Finitely many values of a link | Large numbers are rare (`AnyTick.rare`) | Matter takes the twelve silent hops, each at `√2/8` for a tick (`E8Transitions.HopPrice`). One carrier for each wave (`E8Transitions.Filling`) |

* `next_only`: the corners of a triangle are at two times that follow each other, or at one time. So the weight of a history is a product of ticks, with nothing that goes over two of them.
* `mirrored`: the mirror of a set of triangles weighs the mirror of the links alike. `next_is_back`: so the step of the next tick is the one of this tick the other way round, with all links in time summed.
* `never_below`: **so two ticks are `L Lᴴ`.** No small price and no single cell is asked for, as it was in `TickTransfer`.
* `one_bill`: **if the act loses nothing, there is exactly one `H` with `H = Hᴴ` and `exp(−H) = L Lᴴ`.** It does not matter what is in `L`: hops, prices, triangles, and in which order. For a step with phases a bill is fixed up to whole turns only (`TickReading`). For weights it is fixed.
* `with_hops`: put any hop that can be undone before the links, and its mirror after them. The bill has both in it.
* `keeps`: what does not change the act goes together with the bill. So the law of Gauss and the rest of the symmetry go over.

**So the question which tick keeps a bill with hops and prices in it has an answer: each one that is followed by its mirror.** The parts may go one after the other. `ClockStep.only_idle` says that no order of the reflections is fair for one tick. An order and its mirror have a bill all the same, and what is not fair in it is a part of `L`.

**Premises.** Histories have weights, as in `Reconstruction`, and the state then goes on by `exp(−i H t)`. Nothing is lost: `L` takes no two states to one.

**Limits.** Finitely many states. The time of the bill is two ticks. **Matter is not in the triangles.** By hand: take the hops on all 24 roots alike, with an even part as large as the odd one (`E8Transitions.RootHop.even_forced`). At rest and with no mass the waves are at `72 (1 − c)(3 − c) = 0` with `c = cosh E` (`two_waves`). So there is a second one at `c = 3`, and by number it counts as much as the first and with the other sign. **So such matter is no act of this form.** `always_second`: **no even part takes the second wave away for all momenta.** At rest it takes `1/√2`, and then a wave that moves has it. By number, for 900 momenta and three even parts, the two waves always count with opposite signs or have no real rate. Matter on the silent roots is (`with_hops`). With links that are alike in four directions and matter that is not, the two have one speed only if the price of a hop is the right one. For long waves and weak links it is `√2/8` (`E8Transitions.HopPrice`).
-/

noncomputable section
namespace E8Action.MirrorTick
open Finset Matrix OnePulse AnyTick
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section triangles
open D4Gauge

/-- The mirror of time. -/
def back (a : Fin 4 → ℤ) : Fin 4 → ℤ := Function.update a 0 (-a 0)

/-- The mirror keeps all products. So it takes roots to roots and triangles to triangles. -/
theorem back_dot (a b : Fin 4 → ℤ) : dot (back a) (back b) = dot a b := by simp [dot, back, Fin.sum_univ_four]

theorem back_sub (a b : Fin 4 → ℤ) : back (a - b) = back a - back b := by
  ext i; fin_cases i <;> simp [back, Function.update]; ring

/-- **A root goes one tick on, or back, or none.** -/
theorem one_step {a : Fin 4 → ℤ} (root : dot a a = 2) : -1 ≤ a 0 ∧ a 0 ≤ 1 := by
  simp only [dot, Fin.sum_univ_four] at root
  constructor <;> nlinarith [mul_self_nonneg (a 1), mul_self_nonneg (a 2), mul_self_nonneg (a 3)]

/-- **A triangle `0, a, b` lies between two times that follow each other.** -/
theorem next_only {a b : Fin 4 → ℤ} (ha : dot a a = 2) (hb : dot b b = 2) (hab : dot (a - b) (a - b) = 2) :
    (0 ≤ a 0 ∧ a 0 ≤ 1 ∧ 0 ≤ b 0 ∧ b 0 ≤ 1) ∨ (-1 ≤ a 0 ∧ a 0 ≤ 0 ∧ -1 ≤ b 0 ∧ b 0 ≤ 0) := by
  have x := one_step ha; have y := one_step hb; have z := one_step hab
  simp only [Pi.sub_apply] at z; omega

end triangles

section gap
variable {A U B : Type} [Fintype U]

/-- What a set of triangles weighs. `l x y` is the value of the link from `x` to `y`, and `f` weighs what is read around a triangle. -/
def weigh {Q G : Type} [Mul G] (f : G → ℝ) (T : Finset (Q × Q × Q)) (l : Q → Q → G) : ℝ := ∏ t ∈ T, f (l t.1 t.2.1 * l t.2.1 t.2.2 * l t.2.2 t.1)

/-- **The mirror of the triangles weighs as the triangles do in the mirror of the links.** -/
theorem mirrored {Q G : Type} [Mul G] (f : G → ℝ) (T : Finset (Q × Q × Q)) (l : Q → Q → G) (m : Q ≃ Q) :
    weigh f (T.map (m.prodCongr (m.prodCongr m)).toEmbedding) l = weigh f T fun x y => l (m x) (m y) := by simp [weigh]

/-- The step from the links at one time to those at the next one: all links `u` in between are summed. -/
def cross (w : A → U → B → ℝ) : Matrix A B ℝ := of fun a b => ∑ u, w a u b

/-- **The next tick is this one the other way round.** `ρ` is the mirror of the links in between. -/
theorem next_is_back {w : A → U → B → ℝ} {w' : B → U → A → ℝ} (ρ : U ≃ U) (same : ∀ b u a, w' b u a = w a (ρ u) b) : cross w' = (cross w)ᵀ := by
  ext b a; simp only [cross, of_apply, transpose_apply, same]; exact Equiv.sum_comp ρ fun u => w a u b
end gap

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A tick and its mirror. -/
def two (L : Matrix ι κ ℂ) : Matrix ι ι ℂ := L * Lᴴ

omit [DecidableEq ι] in
/-- **No weight of two ticks is below zero.** -/
theorem never_below (L : Matrix ι κ ℂ) : (two L).PosSemidef := posSemidef_self_mul_conjTranspose L

omit [DecidableEq ι] in
/-- If a tick takes no two states to one, no state has the weight zero. -/
theorem two_pos {L : Matrix ι κ ℂ} (keeps : Function.Injective L.vecMul) : (two L).PosDef := PosDef.mul_conjTranspose_self L keeps

/-- **Exactly one bill.** -/
theorem one_bill {L : Matrix ι κ ℂ} (keeps : Function.Injective L.vecMul) : ∃! H : Matrix ι ι ℂ, Hᴴ = H ∧ NormedSpace.exp (-H) = two L := by
  have p : IsStrictlyPositive (two L) := (two_pos keeps).isStrictlyPositive
  refine ⟨-CFC.log (two L), ⟨?_, ?_⟩, ?_⟩
  · have : IsSelfAdjoint (CFC.log (two L)) := IsSelfAdjoint.log
    rw [conjTranspose_neg]; exact congrArg _ this
  · rw [neg_neg]; exact CFC.exp_log _ p
  · rintro H ⟨h, e⟩
    have s : IsSelfAdjoint (-H) := by change (-H)ᴴ = -H; rw [conjTranspose_neg, h]
    rw [← e, CFC.log_exp _ s, neg_neg]

/-- **With hops, or with anything else that can be undone.** -/
theorem with_hops {L : Matrix ι κ ℂ} (keeps : Function.Injective L.vecMul) {B B' : Matrix ι ι ℂ} (undone : B * B' = 1) :
    two (B * L) = B * two L * Bᴴ ∧ ∃! H : Matrix ι ι ℂ, Hᴴ = H ∧ NormedSpace.exp (-H) = two (B * L) := by
  refine ⟨by simp only [two, conjTranspose_mul, Matrix.mul_assoc], one_bill fun x y h => ?_⟩
  simp only [← vecMul_vecMul] at h
  have := congrArg (· ᵥ* B') (keeps h)
  simpa [vecMul_vecMul, undone] using this

/-- **What does not change the act goes together with its bill.** -/
theorem keeps {L : Matrix ι κ ℂ} (whole : Function.Injective L.vecMul) {H V : Matrix ι ι ℂ} (h : Hᴴ = H) (e : NormedSpace.exp (-H) = two L)
    (one : Vᴴ * V = 1) (same : V * two L * Vᴴ = two L) : V * H = H * V := by
  have one' : V * Vᴴ = 1 := mul_eq_one_comm.1 one
  have u : IsUnit V := ⟨⟨V, Vᴴ, one', one⟩, rfl⟩
  have inv : V⁻¹ = Vᴴ := inv_eq_left_inv one
  have t : V * H * Vᴴ = H := by
    refine (one_bill whole).unique ⟨?_, ?_⟩ ⟨h, e⟩
    · simp only [conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]
    · rw [show -(V * H * Vᴴ) = V * (-H) * V⁻¹ by rw [inv]; noncomm_ring, Matrix.exp_conj _ _ u, e, inv, same]
  calc V * H = V * H * (Vᴴ * V) := by rw [one, mul_one]
    _ = V * H * Vᴴ * V := by noncomm_ring
    _ = H * V := by rw [t]

/-- **So there is a tick that keeps it.** -/
theorem tick {L : Matrix ι κ ℂ} (whole : Function.Injective L.vecMul) : ∃ H : Matrix ι ι ℂ, NormedSpace.exp (-H) = two L ∧ Tick H (pulse H) := by
  obtain ⟨H, ⟨h, e⟩, _⟩ := one_bill whole
  exact ⟨H, e, pulse_is h⟩

/-- Hops on all 24 roots alike, at rest: the six forward pairs give `6√2 sin` for the motion and `12 (1 − cos)` for the even part. There are two waves. -/
theorem two_waves (c : ℝ) : 72 * (1 - c ^ 2) + (12 * (1 - c)) ^ 2 = 0 ↔ c = 1 ∨ c = 3 := by
  constructor
  · intro h
    have : (1 - c) * (3 - c) = 0 := by linear_combination h / 72
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- What the six forward hops give two times over, at the momentum `k`, if the even part of a hop is `w` of the odd one. The time part of the odd one is `2 ∑ cos`, and the part along an axis is `2 i sin`.
The condition for a wave has the square of `cosh E` in it exactly if this is not zero. -/
def ahead (w : ℝ) (k : Fin 3 → ℝ) : ℂ := (w * (2 * ∑ j, (Real.cos (k j) : ℂ))) ^ 2 - ((2 * ∑ j, (Real.cos (k j) : ℂ)) ^ 2 + ∑ j, (2 * Complex.I * Real.sin (k j)) ^ 2) / 2

theorem ahead_is (w : ℝ) (k : Fin 3 → ℝ) : ahead w k = (((4 * w ^ 2 - 2) * (∑ j, Real.cos (k j)) ^ 2 + 2 * ∑ j, Real.sin (k j) ^ 2 : ℝ) : ℂ) := by
  simp only [ahead, Fin.sum_univ_three, mul_pow, Complex.I_sq]; push_cast; ring

/-- **Hops on all 24 roots alike always have a second wave.** -/
theorem always_second (w : ℝ) : ∃ k, ahead w k ≠ 0 := by
  by_contra! h
  have a := h 0
  have b := h ![Real.pi / 2, 0, 0]
  rw [ahead_is, Complex.ofReal_eq_zero] at a b
  simp [Fin.sum_univ_three] at a b
  nlinarith

end E8Action.MirrorTick
