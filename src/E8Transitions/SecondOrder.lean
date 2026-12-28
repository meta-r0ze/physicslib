import E8Transitions.OutForGood
import E8Transitions.LightMatter
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# From one unit on a link to light that makes a pair

A hop takes or gives one unit of light at a time (`E8Action.LinkWorld`). So two waves of light go over to a pair by a state between, with one wave left. `OutForGood` and `MovingLights` use a direct amplitude `h` from the light to the pair. Where does it come from, also where the bills of the two do not agree?

**Give the states new names.** `D` is the bill of each state by itself, and `g V` what one unit does. `rename` mixes a state with those that one unit reaches, each by `V` over the difference of the bills.
* `first_gone`: this is chosen so that the change takes `V` away.
* `renamed`: **in the new names the first power of `g` is gone, and the second is `second`.** What is left over has the third power and the fourth. The sum is exact, for each `g`.
* `names_keep`: the new names keep the norm, for each `g`. So nothing is lost, and the pulse stays a pulse. `second_both`: what is left goes both ways alike.
* `amplitude_is`: from the light to the pair `second` is the sum over the states between, `V V` times the mean of one over the two gaps, and what two units do at once. **This is `h`, at each pair of momenta.** `on_bill`: where the bills agree the two gaps are the same.
* `onLinks`: **the same on the silent links, for each momentum of the light and of the pair.** `side_inverse` and `between_is` are the sum over the states between, `as_before` says that it is `LightMatter.transition` where the bills agree, and `stays_off` that it has no gap near there.

With one unit of light for each of the two waves, `h` goes as the product of the two units, so as `α`. `LinkPair` puts it into the world of light and pairs that move.

**What it says of light and matter.** The new names are what one would call a charge with the light around it. A bare pair is no free path of the full total, since a bare charge gives off light and takes it back at each tick. So the results of `OutForGood` are for the renamed states, up to `g³`.

**Limits.** The general part has finitely many states. `onLinks` is its sum for the matter of the twelve roots, written down and not taken as a limit from there. No state between has the bill of the state it is joined to. For light of long waves this fails: the light around a charge has no least bill. How far the leftover of order `g³` adds up over many ticks is not bounded here.
-/

noncomputable section
namespace E8Transitions.SecondOrder
open Matrix Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mixing: what one unit does, over the difference of the bills. -/
def rename (E : ι → ℂ) (V : Matrix ι ι ℂ) : Matrix ι ι ℂ := of fun f m => V f m / (E f - E m)

/-- **The first order goes away**, if one unit always changes the bill. -/
theorem first_gone {E : ι → ℂ} {V : Matrix ι ι ℂ} (changes : ∀ f m, V f m ≠ 0 → E f ≠ E m) : V + rename E V * diagonal E = diagonal E * rename E V := by
  ext f m
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, rename, of_apply]
  by_cases h : V f m = 0
  · simp [h]
  · have := sub_ne_zero.2 (changes f m h)
    field_simp; ring

/-- **The coupling that is left**: half of each order of the one-unit steps, and what two units do at once. -/
def second (E : ι → ℂ) (V W : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (rename E V * V - V * rename E V) + W

/-- **The total in the new names.** The names are `(1 − g S/2)⁻¹ (1 + g S/2)`. The first power is gone, the second is `second`, and the rest has the third power and the fourth. -/
theorem renamed {E : ι → ℂ} {V : Matrix ι ι ℂ} (W : Matrix ι ι ℂ) (changes : ∀ f m, V f m ≠ 0 → E f ≠ E m) (g : ℂ) :
    let S := rename E V; let M := second E V W
    (1 + (g / 2) • S) * (diagonal E + g • V + g ^ 2 • W) * (1 - (g / 2) • S) = (1 - (g / 2) • S) * (diagonal E + g ^ 2 • M) * (1 + (g / 2) • S) +
      (g ^ 3 • ((1 / 2 : ℂ) • (S * W - W * S) - (1 / 4 : ℂ) • (S * V * S) - (1 / 2 : ℂ) • (M * S - S * M)) + (g ^ 4 / 4) • (S * M * S - S * W * S)) := by
  intro S M
  have h : S * diagonal E = diagonal E * S - V := eq_sub_of_add_eq' (first_gone changes)
  have hM : M = (1 / 2 : ℂ) • (S * V - V * S) + W := rfl
  clear_value S M
  subst hM
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_assoc, h]
  match_scalars <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- The mixing turns its sign if it is read from the other side. -/
theorem turns {E : ι → ℝ} {V : Matrix ι ι ℂ} (both : Vᴴ = V) : (rename (fun i => (E i : ℂ)) V)ᴴ = -rename (fun i => (E i : ℂ)) V := by
  ext f m
  have h : star (V m f) = V f m := congrFun (congrFun both f) m
  rw [conjTranspose_apply, Matrix.neg_apply, rename, of_apply, of_apply, star_div₀, h, star_sub]
  have c : ∀ x : ℝ, star (x : ℂ) = x := Complex.conj_ofReal
  rw [c, c, ← neg_sub, div_neg]

omit [DecidableEq ι] in
/-- **The coupling that is left goes both ways alike**, also where the bills do not agree. -/
theorem second_both {E : ι → ℝ} {V W : Matrix ι ι ℂ} (both : Vᴴ = V) (bothW : Wᴴ = W) : (second (fun i => (E i : ℂ)) V W)ᴴ = second (fun i => (E i : ℂ)) V W := by
  rw [second, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, turns both, both, bothW]
  congr 1
  simp only [mul_neg, neg_mul, one_div, star_inv₀, star_ofNat]
  congr 1; abel

/-- **Nothing is lost in the names**, for each size of the unit: they keep the norm. -/
theorem names_keep {S : Matrix ι ι ℂ} (turn : Sᴴ = -S) (g : ℝ) :
    let a := ((g : ℂ) / 2) • S
    IsUnit (1 - a) ∧ IsUnit (1 + a) ∧ ((1 - a)⁻¹ * (1 + a))ᴴ * ((1 - a)⁻¹ * (1 + a)) = 1 := by
  intro a
  have t : aᴴ = -a := by
    rw [conjTranspose_smul, turn, smul_neg, star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal]
  have sq : (1 + a) * (1 - a) = 1 + aᴴ * a := by rw [t]; noncomm_ring
  have sq' : (1 - a) * (1 + a) = 1 + aᴴ * a := by rw [t]; noncomm_ring
  have pos : IsUnit (1 + aᴴ * a) := (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self a)).isUnit
  have u1 : IsUnit (1 - a).det := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 (sq ▸ pos); rw [det_mul] at this; exact isUnit_of_mul_isUnit_right this
  have u2 : IsUnit (1 + a).det := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 (sq ▸ pos); rw [det_mul] at this; exact isUnit_of_mul_isUnit_left this
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 u1, (Matrix.isUnit_iff_isUnit_det _).2 u2, ?_⟩
  have e1 : (1 - a)ᴴ = 1 + a := by rw [conjTranspose_sub, t, conjTranspose_one, sub_neg_eq_add]
  have e2 : (1 + a)ᴴ = 1 - a := by rw [conjTranspose_add, t, conjTranspose_one, sub_eq_add_neg]
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, e1, e2, mul_assoc, ← mul_assoc (1 + a)⁻¹, ← Matrix.mul_inv_rev, sq', ← sq, Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul _ u2, mul_one, mul_nonsing_inv _ u1]

omit [DecidableEq ι] in
/-- **The amplitude from light to pair**, by all states between. Each counts with the mean of one over its two gaps, to the light and to the pair. -/
theorem amplitude_is (E : ι → ℂ) (V W : Matrix ι ι ℂ) (f i : ι) : second E V W f i = ∑ m, V f m * V m i * (((E f - E m)⁻¹ + (E i - E m)⁻¹) / 2) + W f i := by
  rw [second, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib, smul_eq_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [rename, of_apply, of_apply, ← neg_sub (E i) (E m), div_neg]; ring

omit [DecidableEq ι] in
/-- **Where the bills agree** it is the usual one. -/
theorem on_bill {E : ι → ℂ} (V W : Matrix ι ι ℂ) {f i : ι} (agree : E f = E i) : second E V W f i = ∑ m, V f m * V m i / (E i - E m) + W f i := by
  rw [amplitude_is, agree]; congr 1; exact sum_congr rfl fun m _ => by ring

/-! ## On the links, at all momenta -/

section Links
open E8Action ConcreteFermion PinAction RootHop SilentPair LightMatter

/-- What a state between does, seen from one side: one over the gap `z − H`. -/
def side (m z p : ℝ) : Spin := (((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ))⁻¹ • ((z : ℂ) • 1 + H m p)

/-- **It is the inverse**, as long as the matter between is off its bill. -/
theorem side_inverse {m z p : ℝ} (off : z ^ 2 ≠ omega m p ^ 2) : ((z : ℂ) • 1 - H m p) * side m z p = 1 := by
  have sq : H m p * H m p = ((omega m p ^ 2 : ℝ) : ℂ) • 1 := rate_square _ _
  have n : ((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 off
  have e : ((z : ℂ) • (1 : Spin) - H m p) * ((z : ℂ) • 1 + H m p) = ((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq]
    push_cast; module
  rw [side, mul_smul_comm, e, smul_smul, inv_mul_cancel₀ n, one_smul]

/-- What a state between does: the mean of the two sides. The gap to the pair is `z = ω − r`, and that to the light is `−z`. -/
def between (m z p : ℝ) : Spin := (((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ))⁻¹ • H m p

theorem between_is (m z p : ℝ) : between m z p = (1 / 2 : ℂ) • (side m z p + side m (-z) p) := by
  rw [between, side, side, neg_sq, ← smul_add, smul_smul, mul_comm, ← smul_smul]
  congr 1; push_cast; module

/-- **The coupling of two waves of light to a pair on the links.** The light has the momenta `k` and `−k` and the rate `r` each. The pair is a record of the momentum `q` and an empty place of `−q`. The bills of the two need not agree. -/
def onLinks (m q k r : ℝ) : Spin :=
  contact 1 2 + vertex 2 (2 * q + k) * between m (omega m q - r) (q + k) * vertex 1 (2 * q + k) + vertex 1 (2 * q - k) * between m (omega m q - r) (q - k) * vertex 2 (2 * q - k)

/-- **Where the bills agree it is the one we had.** Then each wave of light has the rate of one record. -/
theorem as_before {m q k r : ℝ} (agree : r = omega m q) : onLinks m q k r = transition m q k 0 0 := by
  have b : ∀ p, between m 0 p = middle m p := fun p => by
    have c : ((((0 : ℝ) ^ 2 - omega m p ^ 2 : ℝ) : ℂ))⁻¹ = -((omega m p ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [← inv_neg]; congr 1; push_cast; ring
    rw [between, c]
    simp [middle]
  rw [onLinks, agree, sub_self, b, b]
  simp [transition, absorb]

/-- **It has no gap near the bill**: as long as the two bills differ by less than the mass for each wave, the state between is off its own bill. -/
theorem stays_off {m q p r : ℝ} (hm : 0 < m) (near : |omega m q - r| < m) : (omega m q - r) ^ 2 ≠ omega m p ^ 2 := by
  have l : m ≤ omega m p := by simpa [omega] using least (c := 1) zero_le_one hm.le (K p)
  have := sq_lt_sq' (abs_lt.1 (near.trans_le l)).1 (abs_lt.1 (near.trans_le l)).2
  exact this.ne
end Links

end E8Transitions.SecondOrder
