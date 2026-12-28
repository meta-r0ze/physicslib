import E8Transitions.OutForGood
import E8Transitions.LightMatter
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# From one unit on a link to light that makes a pair

A hop takes or gives one unit of light at a time (`E8Action.LinkWorld`). So two waves of light go over to a pair by a state between, with one wave left. `OutForGood` and `MovingLights` use a direct amplitude `h` from the light to the pair. Where does it come from, also where the bills of the two do not agree?

**Give the states new names.** `D` is the bill of each state by itself, and `g V` what one unit does. `rename` mixes a state with those that one unit reaches, each by `V` over the difference of the bills.
* `first_gone`: this is chosen so that the change takes `V` away.
* `renamed`: **in the new names the total is `D + g² (S V + W)`, and what is left over is of the order `g³`.** `W` is what two units do at once. The sum is exact, for each `g`.
* `amplitude_is`: and `S V` from the light to the pair is the sum over the states between, `V V` over the bill of the pair less that of the state between. **With `W` this is `h`, at each pair of momenta.**
* `on_bill`: where the bills agree, one may take the bill of the light.
* `can_go_back`: for a small unit nothing is lost in the names.
* `onLinks`: **the same on the silent links, for each momentum of the light and of the pair.** `between_inverse` is the sum over the states between, `as_before` says that it is `LightMatter.transition` where the bills agree, and `stays_off` that it has no gap near there.
* `strength`: with one unit of light for each of the two waves, `h` goes as the product of the two units, so as `α`.

**What it says of light and matter.** The new names are what one would call a charge with the light around it. A bare pair is no free path of the full total, since a bare charge gives off light and takes it back at each tick. So the results of `OutForGood` are for the renamed states, up to `g³`.

**Limits.** The general part has finitely many states. `onLinks` is its sum for the matter of the twelve roots, written down and not taken as a limit from there. That two waves leave as a pair is proved in `OutForGood` and `MovingLights` for each smooth coupling that the packet sees; that `onLinks` on the vectors of light and pair is one of these is checked only where the bills agree (`SilentPair.formula`). No state between has the bill of the state it is joined to. For light of long waves this fails: the light around a charge has no least bill. How far the leftover of order `g³` adds up over many ticks is not bounded here.
-/

noncomputable section
namespace E8Transitions.SecondOrder
open Matrix Finset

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

/-- **The total in the new names.** `W` is what two units do at once. The names `1 + g S` take the total over to `D + g² (S V + W)`, up to the third power. -/
theorem renamed {E : ι → ℂ} {V : Matrix ι ι ℂ} (W : Matrix ι ι ℂ) (changes : ∀ f m, V f m ≠ 0 → E f ≠ E m) (g : ℂ) :
    (1 + g • rename E V) * (diagonal E + g • V + g ^ 2 • W) = (diagonal E + g ^ 2 • (rename E V * V + W)) * (1 + g • rename E V) + g ^ 3 • (rename E V * W - W * rename E V - rename E V * V * rename E V) := by
  have h' : g • V + g • (rename E V * diagonal E) = g • (diagonal E * rename E V) := by rw [← smul_add, first_gone changes]
  rw [show g ^ 2 = g * g by ring, show g ^ 3 = g * (g * g) by ring]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  rw [← h', show g * g * g = g * (g * g) by ring]; abel

omit [DecidableEq ι] in
/-- **The amplitude from light to pair**, by all states between. -/
theorem amplitude_is (E : ι → ℂ) (V : Matrix ι ι ℂ) (f i : ι) : (rename E V * V) f i = ∑ m, V f m * V m i / (E f - E m) := by
  rw [Matrix.mul_apply]; exact sum_congr rfl fun m _ => by rw [rename, of_apply]; ring

omit [DecidableEq ι] in
/-- **Where the bills agree** it is the usual one, with the bill of the light. -/
theorem on_bill {E : ι → ℂ} (V : Matrix ι ι ℂ) {f i : ι} (agree : E f = E i) : (rename E V * V) f i = ∑ m, V f m * V m i / (E i - E m) := by
  rw [amplitude_is, agree]

omit [DecidableEq ι] in
/-- The amplitude goes as the square of what one unit does. -/
theorem strength (E : ι → ℂ) (V : Matrix ι ι ℂ) (g : ℂ) : rename E (g • V) * (g • V) = g ^ 2 • (rename E V * V) := by
  have : rename E (g • V) = g • rename E V := by ext f m; simp only [rename, of_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [this, smul_mul_smul_comm, pow_two]

/-- **Nothing is lost in the names**: they can be taken back, if `g` is small against the mixing. -/
theorem can_go_back {E : ι → ℂ} {V : Matrix ι ι ℂ} {g : ℂ} (small : ∀ f, ∑ m, ‖g * rename E V f m‖ < 1) : IsUnit (1 + g • rename E V) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine det_ne_zero_of_sum_row_lt_diag fun f => ?_
  have s := small f
  rw [← sum_erase_add _ _ (mem_univ f)] at s
  have a : ∑ m ∈ univ.erase f, ‖(1 + g • rename E V) f m‖ = ∑ m ∈ univ.erase f, ‖g * rename E V f m‖ := sum_congr rfl fun m hm => by
    simp [Matrix.add_apply, Matrix.one_apply_ne (ne_of_mem_erase hm).symm]
  rw [a]
  have b : 1 - ‖g * rename E V f f‖ ≤ ‖(1 + g • rename E V) f f‖ := by
    simpa [Matrix.add_apply] using norm_sub_le_norm_add (1 : ℂ) (g * rename E V f f)
  linarith

/-! ## On the links, at all momenta -/

section Links
open E8Action ConcreteFermion PinAction RootHop SilentPair LightMatter

/-- What a state between does: the bill `z` that is left for matter, less its total. -/
def between (m z p : ℝ) : Spin := (((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ))⁻¹ • ((z : ℂ) • 1 + H m p)

/-- **It is the inverse**, as long as the matter between is off its bill. -/
theorem between_inverse {m z p : ℝ} (off : z ^ 2 ≠ omega m p ^ 2) : ((z : ℂ) • 1 - H m p) * between m z p = 1 := by
  have sq : H m p * H m p = ((omega m p ^ 2 : ℝ) : ℂ) • 1 := rate_square _ _
  have n : ((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 off
  have e : ((z : ℂ) • (1 : Spin) - H m p) * ((z : ℂ) • 1 + H m p) = ((z ^ 2 - omega m p ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq]
    push_cast; module
  rw [between, mul_smul_comm, e, smul_smul, inv_mul_cancel₀ n, one_smul]

/-- **The coupling of two waves of light to a pair on the links.** The light has the momenta `k` and `−k` and the rate `r` each. The pair is a record of the momentum `q` and an empty place of `−q`. The bills of the two need not agree. -/
def onLinks (m q k r : ℝ) : Spin :=
  contact 1 2 + vertex 2 (2 * q + k) * between m (omega m q - r) (q + k) * vertex 1 (2 * q + k) + vertex 1 (2 * q - k) * between m (omega m q - r) (q - k) * vertex 2 (2 * q - k)

/-- **Where the bills agree it is the one we had.** Then each wave of light has the rate of one record. -/
theorem as_before {m q k r : ℝ} (agree : r = omega m q) : onLinks m q k r = transition m q k 0 0 := by
  have b : ∀ p, between m 0 p = middle m p := fun p => by

    have c : ((((0 : ℝ) ^ 2 - omega m p ^ 2 : ℝ) : ℂ))⁻¹ = -((omega m p ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [← inv_neg]; congr 1; push_cast; ring
    rw [between, c, Complex.ofReal_zero, zero_smul, zero_add]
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
