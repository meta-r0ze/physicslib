import E8Transitions.WidePair
import E8Action.Link.LinkWorld

/-!
# The couplings of the links: one number is left

The total of charges and light on the silent links (`E8Action.LinkWorld`) has four prices: `c` for a hop of matter, `m` for its rest, `e` for the number on a link (`e n²/2`), and `b` for the flux of a triangle (`b (1 − cos)`). How many are free?

**Light has the speed of matter** (`LightSpeed`). Its rate squared is `e b` times the cost of the triangles (`SilentPair.light_mode`), and for matter of the price `c` it has to be `64 c²` times that. So `e b = 64 c²` (`same_speed`), and `b` is no free price.

**The field of a charge at rest.** Of all numbers on the links that Gauss allows, the slope of one depth costs least (`least_field`). Two opposite charges with the field `G` of a unit cost `e (G 0 − G r)` (`pair_field`), so they save `e G r` against two that are far apart. On the twelve links `G` goes as `1/(8π r)`, by number (`tools/link_couplings.py`). That there is such a field on open E8, and that it holds a pair, is `FieldOfOne`.

**So one number is left**: how strong the pull is against the speed. This is `α = e/(8π · 4√2 c)`. `prices`: with the pace `c` as the unit, `α` gives `e` and `b`. The saving of the bound pair is then `4√2 c α` over the distance (`saving_is`).

**What follows for the bound pair** (`pair_level`). `BoundPair` has the level `s²/(128/m + 32)` below two free records, by hand. With this saving it is `α² m/(4 + m)`, so `α² m/4` for a light record. **This is the usual level of a particle and its opposite one**, and nothing of it was put in.

**How strong is one unit of light?** `one_unit`: a wave with the rate `ω` has its least bill where the phase has the mean square `e/(2ω)`. On `N` places this is shared by the links of the wave, `4 N` in all (`sharing`), so the `g` of `LightMatter` is `√(e/(8 ω N))`. The more places, the weaker each link.

**What is not said.** The size of `α` is not derived here and not changed. `E8Constants` has its value as an impedance. How the two go together is in `TwoStrengths`: the price on the links is a little stronger than the pull far away, and only one of the two can be that value.
-/

noncomputable section
namespace E8Transitions.OneNumber
open Real

/-- **The price of the flux follows.** `x` is the cost of a wave on the triangles. -/
theorem same_speed {e b c x : ℝ} (hx : x ≠ 0) : e * b * x = 64 * c ^ 2 * x ↔ e * b = 64 * c ^ 2 := mul_left_inj' hx

/-- The strength of the pull against the speed. -/
def alpha (e c : ℝ) : ℝ := e / (8 * π * (4 * √2 * c))

/-- **All prices from one number and the pace of a hop.** -/
theorem prices {e b c : ℝ} (hc : 0 < c) (he : 0 < e) (fast : e * b = 64 * c ^ 2) : e = 32 * √2 * π * c * alpha e c ∧ b = √2 * c / (π * alpha e c) := by
  have s : 0 < √2 := Real.sqrt_pos.2 two_pos
  have ss : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p := Real.pi_pos
  have b0 : b = 64 * c ^ 2 / e := by rw [eq_div_iff he.ne']; linarith
  constructor
  · unfold alpha; field_simp; norm_num
  · rw [b0]; unfold alpha; field_simp; rw [ss]; norm_num

/-- **The saving of two opposite charges**, over one part of the distance. -/
theorem saving_is {e c : ℝ} (hc : 0 < c) : e / (8 * π) = 4 * √2 * c * alpha e c := by
  have s : 0 < √2 := Real.sqrt_pos.2 two_pos
  have p := Real.pi_pos
  unfold alpha; field_simp

/-- **The level of the pair**, with the formula of `BoundPair` and the pace `1`. -/
theorem pair_level {e m : ℝ} (hm : 0 < m) : (e / (8 * π)) ^ 2 / (128 / m + 32) = alpha e 1 ^ 2 * m / (4 + m) := by
  have ss : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [saving_is one_pos, mul_one, mul_pow, mul_pow, ss]
  field_simp; ring

/-- **The strength of one unit.** `y` is the mean square of the phase of a wave with the rate `ω`. The number has the mean square `1/(4 y)` at least, and `one_unit` is the least of the two bills together. -/
theorem one_unit {e ω y : ℝ} (he : 0 < e) (hω : 0 < ω) (hy : 0 < y) : ω / 2 ≤ e / 2 * (1 / (4 * y)) + ω ^ 2 / (2 * e) * y ∧ (e / 2 * (1 / (4 * y)) + ω ^ 2 / (2 * e) * y = ω / 2 ↔ y = e / (2 * ω)) := by
  have k : e / 2 * (1 / (4 * y)) + ω ^ 2 / (2 * e) * y - ω / 2 = (2 * ω * y - e) ^ 2 / (8 * e * y) := by field_simp; ring
  have p : 0 < 8 * e * y := by positivity
  constructor
  · have : 0 ≤ (2 * ω * y - e) ^ 2 / (8 * e * y) := by positivity
    linarith
  · rw [← sub_eq_zero, k, div_eq_zero_iff, or_iff_left p.ne', sq_eq_zero_iff, sub_eq_zero, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith

/-- A wave across has the weight four on the six links of a place. -/
theorem sharing : ∀ p : Fin 3, ∑ a, (SilentLight.six a p) ^ 2 = 4 := by decide

/-! ## The field at rest -/

section Rest
open Finset
variable {X A : Type*} [AddCommGroup X] [Fintype X] [Fintype A] (r : A → X)

/-- The slope of a depth on each link. -/
def slope (φ : X → ℝ) (l : A × X) : ℝ := φ l.2 - φ (l.2 + r l.1)

/-- What goes out of a place by its links. -/
def goes (n : A × X → ℝ) (x : X) : ℝ := ∑ a, (n (a, x) - n (a, x - r a))

/-- The depth times what goes out is the slope times the number. -/
theorem by_parts (φ : X → ℝ) (n : A × X → ℝ) : ∑ x, φ x * goes r n x = ∑ l, slope r φ l * n l := by
  rw [Fintype.sum_prod_type]
  simp only [goes, slope, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have s : ∑ x, φ x * n (a, x - r a) = ∑ x, φ (x + r a) * n (a, x) := by
    refine (Equiv.sum_comp (Equiv.addRight (r a)) fun x => φ x * n (a, x - r a)).symm.trans ?_
    simp
  simp only [mul_sub, sub_mul, sum_sub_distrib, s]

/-- **The slope of a depth costs least** of all numbers that go out in the same way. -/
theorem least_field (φ : X → ℝ) {n : A × X → ℝ} (same : ∀ x, goes r n x = goes r (slope r φ) x) : ∑ l, slope r φ l ^ 2 ≤ ∑ l, n l ^ 2 := by
  have z : ∑ l, slope r φ l * n l = ∑ l, slope r φ l ^ 2 := by
    rw [← by_parts, sum_congr rfl fun x _ => by rw [same x], by_parts]
    exact sum_congr rfl fun l _ => (pow_two _).symm
  have q : 0 ≤ ∑ l, (n l - slope r φ l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ l, (n l - slope r φ l) ^ 2 = ∑ l, n l ^ 2 - 2 * ∑ l, slope r φ l * n l + ∑ l, slope r φ l ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [e, z] at q; linarith

variable [DecidableEq X]

/-- **What two opposite charges cost.** `G` is the depth around one unit, up to an even background, and alike both ways. -/
theorem pair_field {G : X → ℝ} {even : ℝ} (unit : ∀ x, goes r (slope r G) x = (if x = 0 then 1 else 0) - even) (alike : ∀ x, G (-x) = G x) (e : ℝ) (y : X) :
    let φ : X → ℝ := fun x => G x - G (x - y)
    (∀ x, goes r (slope r φ) x = (if x = 0 then 1 else 0) - if x = y then 1 else 0) ∧ e / 2 * ∑ l, slope r φ l ^ 2 = e * (G 0 - G y) := by
  intro φ
  have g : ∀ x, goes r (slope r φ) x = (if x = 0 then 1 else 0) - if x = y then 1 else 0 := fun x => by
    have s : goes r (slope r φ) x = goes r (slope r G) x - goes r (slope r G) (x - y) := by
      simp only [goes, slope, φ, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [show x - y + r a = x + r a - y by abel, show x - y - r a = x - r a - y by abel, show x - r a - y + r a = x - r a + r a - y by abel]; ring
    rw [s, unit, unit]; simp only [sub_eq_zero]; ring
  refine ⟨g, ?_⟩
  have b := by_parts r φ (slope r φ)
  have c : ∑ l, slope r φ l ^ 2 = φ 0 - φ y := by
    rw [sum_congr rfl fun l _ => pow_two (slope r φ l), ← b]
    simp only [g, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [c]; simp only [φ, sub_self, zero_sub, alike]; ring
end Rest

end E8Transitions.OneNumber
