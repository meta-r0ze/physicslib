import E8Action.LocalUnitary
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Carrier statistics: exchange is a relative full turn, and a full turn is `−1`

**The chain.**

1. On the substrate a state is an occupation of slots (site × label); "which carrier" is not a
   substrate fact. Exchanging two identical carriers maps a two-carrier amplitude `Ψ(a, b)` to
   `Ψ(b, a)` (`swap`). Doing it twice is the identity (`swap_swap`), so on any state it acts as a
   number, that number is `±1` (`exchange_sign`), and a phase is invisible to the readout
   (`ReadoutRule.born`).
2. **Premise (geometry).** Carriers move by the substrate's own hops, so an exchange is a pair of
   transports. With three spatial axes (the D₄ coordinate sector split 3 + 1, `E8Constants.AxisSplit`
   and Paper III's row assignment), such an exchange deforms into one carrier making a full `2π`
   turn relative to the other: the exchange phase is the full-turn phase.
3. **A full turn of a carrier is `−1`.** The carrier's spin `Σ` squares to one
   (`RunningResponse.spin_square`), so a rotation by `θ` acts as `cos(θ/2) − i sin(θ/2) Σ`
   (`spinRotation`). At `θ = 2π` this is `−1` (`two_pi_rotation`); at `4π` it is `1`
   (`four_pi_rotation`). The orbital part contributes `1` at `2π`. The single-carrier antipode also has sign −1 on the embedded image.
   This does not identify it with the two-carrier swap.
4. Hence the exchange phase is `−1` (`exchange_is_minus_one`), two-carrier states are
   antisymmetric, and two carriers never share a slot (`exclusion`).

**The other way round, with no turn of space.** Start from what a slot is.

1. **A slot holds one content** (`E8Action.NativeCarrierState.Config` is a function of the slot). So a state of two carriers has no part with both at one slot.
2. This has to stay so at each tick. Let two carriers with no coupling move, each by the same update (`together`).
3. `one_per_slot`: **let there be, for each two slots, a motion that brings a part of both to one slot. If one content for each slot survives it, then the exchange is `−1`.** The parts that would meet have to cancel, and only the minus sign does it.
* `slots_not_enough`: one content for each slot at one tick alone does not give the sign. The motion is needed.
* `one_state_iff`: the minus sign is the same as this: no two are in one state, for each state and not for slots only. `stays`: each motion with no coupling keeps it.

So the premise "an exchange is a full turn" can be replaced by three: a slot holds one content, two carriers with no coupling move each as if alone, and any two slots can be brought together. **The second one does the work.** Two carriers that push each other off a slot need no sign. The folder `Statistics/` has what the registers say to this: the root turns reach all pairs of a bank (`RootMeet.bank_sign`), and the second one follows if an operation is fixed by what it does to one carrier (`SameOperation.minus`).

**This is for single carriers.** A whole of two carriers gets the sign twice when it is exchanged, so two such wholes may be in one state. It is no rule for all records.

**The sign of a loop.** `loop_sign`: summed over all states of two carriers, going around once through both comes with a minus sign, against the two that go around each by itself. This is the sign for two carriers. For the filled lower waves in a field it is not proved here.

A coordinate count does not select occupied fermion modes or their statistics.
KA TypedModes keeps spacetime spin separate from internal carrier coordinates.
-/

noncomputable section
namespace E8Action.CarrierStatistics
open Matrix

section Turn
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spin-½ rotation by `θ`: `cos(θ/2) − i sin(θ/2) Σ`. -/
def spinRotation (S : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ := LocalUnitary.rotation S (-(θ / 2))

/-- **A full turn is `−1`.** -/
theorem two_pi_rotation (S : Matrix n n ℂ) : spinRotation S (2 * Real.pi) = -1 := by
  unfold spinRotation LocalUnitary.rotation
  rw [show -(2 * Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi,
    Real.sin_pi]
  simp

/-- **Two full turns are `1`.** -/
theorem four_pi_rotation (S : Matrix n n ℂ) : spinRotation S (4 * Real.pi) = 1 := by
  unfold spinRotation LocalUnitary.rotation
  rw [show -(4 * Real.pi / 2) = -(2 * Real.pi) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_two_pi, Real.sin_two_pi]
  simp

/-- The rotation is unitary when `Σ` is a Hermitian involution (`LocalUnitary.rotation_unitary`),
so `spinRotation` is a genuine rotation of the carrier's amplitude. -/
theorem spinRotation_unitary (S : Matrix n n ℂ) (hh : S.IsHermitian) (h2 : S * S = 1)
    (θ : ℝ) : spinRotation S θ ∈ unitary (Matrix n n ℂ) :=
  LocalUnitary.rotation_unitary S _ hh h2

end Turn

section Exchange
variable {X : Type*}

/-- Exchanging two carriers. -/
def swap (Ψ : X → X → ℂ) : X → X → ℂ := fun a b => Ψ b a

theorem swap_swap (Ψ : X → X → ℂ) : swap (swap Ψ) = Ψ := rfl

theorem swap_smul (c : ℂ) (Ψ : X → X → ℂ) : swap (c • Ψ) = c • swap Ψ := rfl

/-- Odd one-body amplitudes alone do not force odd exchange. The unrestricted
product is nonzero and symmetric. No admissibility of this product is assumed. -/
theorem odd_product_swap (a : X → X) (ψ : X → ℂ) (hne : ψ ≠ 0)
    (odd : ∀ x, ψ (a x) = -ψ x) :
    let t := fun x y => ψ x * ψ y
    t ≠ 0 ∧ (∀ x y, t (a x) y = -t x y) ∧ swap t = t := by
  intro t
  refine ⟨?_, fun x y => by simp [t, odd], ?_⟩
  · intro h
    apply hne
    funext x
    have e : ψ x * ψ x = 0 := congrFun (congrFun h x) x
    exact mul_self_eq_zero.mp e
  · funext x y
    exact mul_comm _ _

/-- **The exchange sign is `±1`.** -/
theorem exchange_sign (Ψ : X → X → ℂ) (hΨ : Ψ ≠ 0) (c : ℂ) (h : swap Ψ = c • Ψ) :
    c = 1 ∨ c = -1 := by
  have h2 : Ψ = (c * c) • Ψ := by
    calc Ψ = swap (swap Ψ) := rfl
      _ = swap (c • Ψ) := by rw [h]
      _ = c • swap Ψ := swap_smul c Ψ
      _ = c • (c • Ψ) := by rw [h]
      _ = (c * c) • Ψ := smul_smul c c Ψ
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hΨ
  obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
  have hab := congrFun (congrFun h2 a) b
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hab hb
  have hcc : c * c = 1 := by
    have : (c * c - 1) * Ψ a b = 0 := by linear_combination -hab
    rcases mul_eq_zero.mp this with h0 | h0
    · linear_combination h0
    · exact absurd h0 hb
  exact mul_self_eq_one_iff.mp hcc

/-- **The exchange phase is the full-turn phase, `−1`.** With the geometric premise that the
exchange phase `c` acts as the relative full turn `spinRotation Σ (2π)` (on a nonempty index
set), `c = −1`. -/
theorem exchange_is_minus_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (S : Matrix n n ℂ) (c : ℂ) (hturn : spinRotation S (2 * Real.pi) = c • 1) : c = -1 := by
  rw [two_pi_rotation] at hturn
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congrFun (congrFun hturn i) i
  simpa using this.symm

/-- **Exclusion.** An antisymmetric two-carrier amplitude vanishes on a shared slot. -/
theorem exclusion (Ψ : X → X → ℂ) (h : swap Ψ = (-1 : ℂ) • Ψ) (a : X) : Ψ a a = 0 := by
  have h1 := congrFun (congrFun h a) a
  simp only [swap, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (2 : ℂ) * Ψ a a = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h0 | h0
  · norm_num at h0
  · exact h0

/-! ### The sign from one content for each slot -/

/-- Two carriers with no coupling, each moved by `V`. -/
def together [Fintype X] (V : Matrix X X ℂ) (Ψ : X → X → ℂ) : X → X → ℂ := fun a b => ∑ i, ∑ j, V a i * V b j * Ψ i j

/-- **One content for each slot, before and after two slots are brought together, forces the minus sign.** -/
theorem one_per_slot [Fintype X] [DecidableEq X] {Ψ : X → X → ℂ} (one : ∀ a, Ψ a a = 0)
    (meet : ∀ a b, a ≠ b → ∃ (V : Matrix X X ℂ) (p : X) (x y : ℂ), x ≠ 0 ∧ y ≠ 0 ∧ V p = Pi.single a x + Pi.single b y ∧ together V Ψ p p = 0) :
    swap Ψ = (-1 : ℂ) • Ψ := by
  funext a b
  change Ψ b a = -1 * Ψ a b
  by_cases h : a = b
  · subst h; rw [one]; ring
  obtain ⟨V, p, x, y, hx, hy, row, stay⟩ := meet a b h
  have e : together V Ψ p p = x * y * (Ψ a b + Ψ b a) := by
    simp only [together, row, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one]
    ring
  rw [e] at stay
  have := (mul_eq_zero.1 stay).resolve_left (mul_ne_zero hx hy)
  linear_combination this

/-- **One content for each slot at one tick is not enough**: a state of two slots that is the same after the exchange. -/
theorem slots_not_enough : ∃ Ψ : Bool → Bool → ℂ, Ψ ≠ 0 ∧ (∀ a, Ψ a a = 0) ∧ swap Ψ = Ψ := by
  refine ⟨fun a b => if a = b then 0 else 1, fun h => ?_, fun a => by simp, ?_⟩
  · simpa using congrFun (congrFun h true) false
  · funext a b; simp [swap, eq_comm]

/-- **The minus sign says that no two are in one state**, for each state `φ`. -/
theorem one_state_iff [Fintype X] [DecidableEq X] (Ψ : X → X → ℂ) :
    (∀ φ : X → ℂ, ∑ a, ∑ b, φ a * φ b * Ψ a b = 0) ↔ swap Ψ = (-1 : ℂ) • Ψ := by
  constructor
  · intro h
    have one : ∀ a, Ψ a a = 0 := fun a => by simpa [Pi.single_apply] using h (Pi.single a 1)
    funext a b
    change Ψ b a = -1 * Ψ a b
    by_cases c : a = b
    · subst c; rw [one]; ring
    have e := h (Pi.single a 1 + Pi.single b 1)
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one] at e
    linear_combination e
  · intro h φ
    have s : ∑ a, ∑ b, φ a * φ b * Ψ a b = -∑ a, ∑ b, φ a * φ b * Ψ a b := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : Ψ b a = -1 * Ψ a b := congrFun (congrFun h a) b
      rw [this]; ring
    exact self_eq_neg.1 s

/-- **Each motion with no coupling keeps the sign.** -/
theorem stays [Fintype X] (V : Matrix X X ℂ) {Ψ : X → X → ℂ} (h : swap Ψ = (-1 : ℂ) • Ψ) : swap (together V Ψ) = (-1 : ℂ) • together V Ψ := by
  funext a b
  change ∑ i, ∑ j, V b i * V a j * Ψ i j = -1 * ∑ i, ∑ j, V a i * V b j * Ψ i j
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Ψ j i = -1 * Ψ i j := congrFun (congrFun h i) j
  rw [this]; ring

/-- The part of a state of two that changes its sign. -/
def odd (Ψ : X → X → ℂ) : X → X → ℂ := fun a b => (Ψ a b - Ψ b a) / 2

/-- **The sign of a loop.** The sum over all states of two carriers, with `V` for each. One loop through both has the minus sign. -/
theorem loop_sign [Fintype X] [DecidableEq X] (V : Matrix X X ℂ) :
    ∑ a, ∑ b, together V (odd fun i j => if i = a ∧ j = b then 1 else 0) a b = (V.trace ^ 2 - (V * V).trace) / 2 := by
  have e : ∀ a b, together V (odd fun i j => if i = a ∧ j = b then 1 else 0) a b = (V a a * V b b - V a b * V b a) / 2 := by
    intro a b
    have : ∀ i j, V a i * V b j * odd (fun i j => if i = a ∧ j = b then (1 : ℂ) else 0) i j
        = (if i = a then (if j = b then V a i * V b j / 2 else 0) else 0) - (if j = a then (if i = b then V a i * V b j / 2 else 0) else 0) := by
      intro i j
      unfold odd
      simp only [ite_and]
      split_ifs <;> ring
    simp only [together, this, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => if j = a then (if i = b then V a i * V b j / 2 else 0) else 0)]
    simp [Finset.sum_ite_eq']
    ring
  simp only [e, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq, Finset.sum_mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]

end Exchange

end E8Action.CarrierStatistics
