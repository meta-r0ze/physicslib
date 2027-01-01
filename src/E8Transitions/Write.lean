import E8Transitions.OneNumber
import Mathlib.Tactic

/-!
# What does a hop write on its link?

A charge that hops writes one whole unit on its link (`E8Action.LinkWorld.must_write`). This module splits the unit in two. No wave and no oscillator is put in.

* **The slope part** is the change of the least field that Gauss asks for (`OneNumber.least_field`). **The other part** has no charge at any place.
* `split`: the two are at a right angle, so their squares add up. `probe`: a reading that goes round sees the second part alone.
* `direction`: **one sixth of the square is slope and five sixths are not**, on an endless lattice with six kinds of link that are alike. `trace`: for all six hops together this asks for no likeness.

**The five sixths are not all light.**
* `uniform`: an even flow along one kind of link reads a part of it, and such a flow does not travel.
* The field that goes with a moving charge has a part that goes round. A hop adds to what the hops before it wrote, so what goes off is not a fixed amount for each hop.
* `stationary`: a charge that is held together with its field gives off nothing.

**Long waves.** `soft_count`: with the inputs that are named there, the count of light of a charge that starts to move is `SuddenLight.oneWay`, with the same number in front. Two of the inputs are proved: the current is the group speed (`Current.velocity`), and the shift of the rate comes from the field that goes with the charge (`Following.after`). The others are premises: the weight of one unit of an oscillator, the sum over the two polarizations, a sudden start, and the density of the waves on one half of space (`WhichHop.parity`).

`integral_floor`: the least field is one of real numbers, and the links hold whole ones. At the strength that is read this makes no difference that can be seen (`tools/whole_numbers.py`): the number on a link is spread over many units in the vacuum.

**Not shown here:** that a charge and its field are held together in the whole pulse. For a source that is given, and weak waves, the field is in `Following`.
-/
noncomputable section
namespace E8Transitions.Write
open OneNumber Finset

variable {X A : Type*} [AddCommGroup X] [Fintype X] [Fintype A] (r : A → X)

/-! ## What Gauss fixes -/

/-- **A reading that goes round does not see the slope.** -/
theorem probe (φ : X → ℝ) (u w : A × X → ℝ) (hu : ∀ x, goes r u x = 0) :
    ∑ l, u l * (w l - OneNumber.slope r φ l) = ∑ l, u l * w l := by
  have h := by_parts r φ u
  simp [hu] at h
  simp only [mul_sub, sum_sub_distrib, mul_comm (u _) (OneNumber.slope _ _ _)]
  rw [← h, sub_zero]

/-- **The two parts are at a right angle**, for each state of the links. -/
theorem split (φ : X → ℝ) (w : A × X → ℝ)
    (same : ∀ x, goes r w x = goes r (OneNumber.slope r φ) x) :
    (∀ x, goes r (w - OneNumber.slope r φ) x = 0) ∧
    ∑ l, (w l - OneNumber.slope r φ l)^2 = (∑ l, w l^2) - ∑ l, OneNumber.slope r φ l^2 := by
  have z (x) : goes r (w - OneNumber.slope r φ) x = 0 := by
    rw [← sub_eq_zero.mpr (same x)]
    simp only [goes, Pi.sub_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  refine ⟨z, ?_⟩
  have h := probe r φ (w - OneNumber.slope r φ) w z
  simp only [Pi.sub_apply, ← sq] at h
  have b := by_parts r φ w
  simp_rw [same] at b
  rw [by_parts] at b
  rw [h]
  simp only [sub_mul, sum_sub_distrib, ← sq] at b ⊢
  rw [← b]

variable [DecidableEq X] [DecidableEq A]

omit [Fintype X] in
/-- **What a hop writes** has the start and the end of the hop as its two charges. -/
theorem write (a : A) (x : X) :
    goes r (Pi.single (a,x) 1) = fun y =>
      (if y = x then 1 else 0) - if y = x + r a then 1 else 0 := by
  funext y
  rw [goes, sum_eq_single a]
  · simp [Pi.single_apply, sub_eq_iff_eq_add]
  · intro b _ h
    simp [h]
  · simp

/-- **What is left is not all light**: an even flow along one kind of link reads it, and that does not travel. -/
theorem uniform (φ : X → ℝ) (a : A) (x : X) (v : A → ℝ) :
    ∑ l : A × X, v l.1 * ((Pi.single (a,x) 1 : A × X → ℝ) l - OneNumber.slope r φ l) = v a := by
  have h := probe r φ (fun l => v l.1) (Pi.single (a,x) 1) (by simp [goes])
  rw [h]
  simp [Pi.single_apply]

/-- The slope parts of the six hops add up to one, less the background. The directions do not have to be alike. -/
theorem trace (s : Fin 6 → X) (G : X → ℝ) (b : ℝ)
    (unit : ∀ x, goes s (OneNumber.slope s G) x = (if x = 0 then 1 else 0) - b)
    (even : ∀ x, G (-x) = G x) :
    ∑ a, ∑ l, OneNumber.slope s (fun x => G x - G (x - s a)) l ^ 2 = 1 - b := by
  have z := unit 0
  simp only [goes, OneNumber.slope, zero_add, zero_sub, even, neg_add_cancel, ite_true] at z
  rw [← z]
  apply sum_congr rfl
  intro a _
  have h := (pair_field s unit even 2 (s a)).2
  linarith

omit [DecidableEq X] [DecidableEq A] in
/-- Whole numbers on the links do not reach the least of real numbers. -/
theorem integral_floor (u : A × X → ℤ) (x : X)
    (h : goes r (fun l => u l) x ≠ 0) :
    1 ≤ ∑ l, (u l : ℝ)^2 := by
  have t : ∃ l, u l ≠ 0 := by
    by_contra! hz
    exact h (by simp [goes, hz])
  obtain ⟨l,hl⟩ := t
  have z : 1 ≤ (u l : ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (u l)^2 by nlinarith [Int.one_le_abs hl, sq_abs (u l)])
  exact z.trans (single_le_sum (f := fun j => (u j : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ l))
/-- **One sixth of a write is slope, and five sixths are not**, if the six kinds of link are alike. `b` is the background of a closed world. -/
theorem direction (s : Fin 6 → X) (G : X → ℝ) (b : ℝ)
    (unit : ∀ x, goes s (OneNumber.slope s G) x = (if x = 0 then 1 else 0) - b)
    (even : ∀ x, G (-x) = G x) (a : Fin 6) (alike : ∀ j, G (s j) = G (s a)) :
    let φ := fun x => G x - G (x - s a)
    let w : Fin 6 × X → ℝ := Pi.single (a,0) 1
    (∀ x, goes s (w - OneNumber.slope s φ) x = 0) ∧
    (∑ l, OneNumber.slope s φ l ^ 2) = (1-b)/6 ∧
    (∑ l, (w l - OneNumber.slope s φ l)^2) = (5+b)/6 := by
  intro φ w
  have z := unit 0
  simp only [goes, OneNumber.slope, zero_add, zero_sub, even, neg_add_cancel, ite_true, alike,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at z
  have p := pair_field s unit even 2 (s a)
  change (∀ x, goes s (OneNumber.slope s φ) x = _) ∧ _ at p
  have h : ∀ x, goes s w x = goes s (OneNumber.slope s φ) x := by
    intro x
    rw [p.1]
    simp only [w, write, zero_add]
  have wt : ∑ l, w l ^ 2 = 1 := by simp [w, Pi.single_apply]
  have e : (∑ l, OneNumber.slope s φ l ^ 2) = (1-b)/6 := by
    have t : 2 / 2 * (∑ l, OneNumber.slope s φ l ^ 2) = 2 * (G 0 - G (s a)) := p.2
    norm_num at z
    linarith
  obtain ⟨d, t⟩ := split s φ w h
  exact ⟨d,e,by rw [t,wt,e]; ring⟩

/-! ## What a held state shows -/

open Matrix in
/-- **A state that only turns its phase shows each fixed reading the same weight at each tick.** So a charge that is held with its field does not give off light. -/
theorem stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (z : ℂ) (unit : ‖z‖ = 1)
    (held : U *ᵥ ψ = z • ψ) (readout : (ι → ℂ) →ₗ[ℂ] ℂ) (n : ℕ) :
    ‖readout ((U^n) *ᵥ ψ)‖ = ‖readout ψ‖ := by
  have h : (U^n) *ᵥ ψ = z^n • ψ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, held, smul_smul, pow_succ]
  rw [h, map_smul, smul_eq_mul, norm_mul, norm_pow, unit, one_pow, one_mul]

section
open Real

/-! ## Long waves -/

/-- Conditional soft count per d log k and d cos θ. Inputs in order:
mode density on one parity component, harmonic overlap, transverse current,
and squared inverse detuning for a sudden change to uniform motion. -/
theorem soft_count (e N c k β x : ℝ) (hn : 0 < N) (hc : 0 < c) (hk : 0 < k)
    (hx : 0 < 1-β*x) :
    (2*N * (2*π) * k^3 / (2*π)^3) *
    (e / (8*(c*k)*N)) * ((c*β)^2 * (1-x^2)) / (c*k*(1-β*x))^2 =
    (e/(8*π*c)) / (2*π) * (β^2 * (1-x^2) / (1-β*x)^2) := by
  have hp := Real.pi_pos
  field_simp

end

end E8Transitions.Write
