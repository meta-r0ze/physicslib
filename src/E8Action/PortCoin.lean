import E8Action.JointStep
import E8Action.InvolutionSpectral

/-!
# Which unitary acts on the six ways?

`PortRegister`: a charge that hops holds one of six ways. At the place a unitary acts on them. Norm, Gauss and the symmetry of the axes leave several (`JointStep.three_ways`). This module gives all of them.

**1. The symmetry.** The twelve slice roots act on the six ways as the six reflections `mir` (`E8Transitions.PortWorld.port_reflections`). They keep the clock, the opposite pairs and all internal labels. They make a group of `24`. The inversion of space would make it `48`. It is a symmetry of E8 only if it moves internal labels (`PortWorld.inversion_moves_labels`, `inversion_is`).

**2. The family** (`by_symmetry`, `by_cube`). What commutes with the reflections is `coin u e o`: one number for the sum of all six ways (`u`), one for what is even under the opposite and has no sum (`e`), one for what is odd (`o`). The inversion takes nothing away. `unitary_iff`: for a unitary these are three phases. One is common to all, so **two angles are free.** `by_all`: only if any two ways could be exchanged would `e = o` hold. **E8 has no such exchange:** opposite roots have the pairing zero, others have one (`PortWorld.port_gram`).

**3. Involutions** (`involution_iff`, `two_mixers`). They are eight, four up to the sign:

| `(u, e, o)` | Coin | What it does |
| --- | --- | --- |
| `(1, 1, 1)` | `1` | There and back |
| `(1, 1, −1)` | `onward` | Straight on |
| `(1, −1, −1)` | `grover` | Mixes the axes. The waves of the free walk |
| `(1, −1, 1)` | `onward · grover` | Mixes the axes. Other waves |

* `grover_only`: with **full** exchange, an involution that mixes is `grover` up to the sign. `two_mixers`: **with the symmetry that E8 has there are two.** So `grover` is not selected.
* No rule here asks for an involution. That a step can be undone does not (`JointStep.joint_back`), and `angles` gives a family that can be undone and is none.

**4. What the roots supply.**
* `words_do_not_mix`: reflections one after the other take each way to one way. If the result treats the axes alike, it is `1` or the opposite. So the root machinery that runs single reflections at half pulses does not mix.
* `gram_is_reflections`, `pulse`: the table of the pairings of the six roots is also the sum of the six reflections. All at one price for a time `t` give `(e^{−6it}, 1, e^{−2it})`. This mixes at almost all times. **`pulse_never_grover`: it is never `grover`.** `pulse_quarter`: at `t = π/2` it is the other mixer. That such an exchange runs, and its time, are not derived.

**5. Does PM ask for mixing?** Nothing here does. `axis_kept`: without mixing the amount on each axis is kept for ever. The two coins without mixing keep norm and Gauss, can be undone, and one of them moves. PM's Protocol asks for an exchange between two parts with **different** drives that have to stay in step (`PersistenceMechanics.UnitaryPillars.uncoupled_not_locked`). The six ways have equal drives by symmetry. In a field they get different phases, but two axes that never meet are never compared. **So mixing follows if the six ways are one record whose parts have to stay in step, and this is the premise that is missing.**

**6. The waves.**
* `phase_is_mass`, `carries_mass_slim`: let `e = o` and let the coin have the angle `μ` between the sum and the rest. Then the waves are `cos ω = cos μ · mean k`. **So the mass of the walk is a phase of this coin**, and the second side of `JointStep.carries_mass` is not needed: `48` dimensions and not `96`. For an involution with full exchange `μ = 0`: **an involution has no mass of this kind.** By number the other waves of this coin do not move and have the rest phase `μ` itself (`tools/port_coin.py`), so a charge at rest is in step with them.
* `other_waves`, `not_round`: `onward · grover` has `cos ω = −x` with `x` a zero of the derivative of `(X − cos k₀)(X − cos k₁)(X − cos k₂)`. Its cone is not round: along an axis one wave stands still and the other has the speed `√(2/3)`, along the diagonal both have `1/√3`.

**7. The spin.** A coin on the ways alone lets the spin only look on. `spin_turns`: if the hop also turns a spin of two about its own axis by `2θ`, it is still its own inverse and keeps the norm with any phases on the links. What comes back to the uniform state is `cos θ · mean k − (sin θ/3) Σ sin kⱼ σⱼ`, so by `sector_wave` and `spin_square` the waves with `grover` are `cos ω = cos θ · mean k ± (sin θ/3) √(Σ sin² kⱼ)`. **So twelve dimensions carry a walk that reads the spin.** `θ` is free, and `θ = 0` is allowed. Nothing here derives it.

**What is left free, and by what.** The angles `(e/u, o/u)` by norm, Gauss, one hop, symmetry of the slice and the way back. The angle `θ` by the same. No value is chosen.

**Premises.** Those of `PortRegister`. That the coin is the same at each place and tick and does not read the field.
-/

noncomputable section
open Finset Matrix
open scoped Kronecker
namespace E8Action.PortCoin
open JointStep

/-! ## The family -/

/-- The unitary with the value `u` on the even sum of all six ways, `e` on what is even under the opposite and has no sum, and `o` on what is odd. -/
def coin (u e o : ℂ) : Matrix Way Way ℂ := fun a b => (u - e) / 6 + (if a = b then (e + o) / 2 else 0) + if a = JointStep.flip b then (e - o) / 2 else 0

theorem coin_mul (u e o u' e' o' : ℂ) : coin u e o * coin u' e' o' = coin (u * u') (e * e') (o * o') := by
  ext ⟨i, b⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_bool, coin, JointStep.flip]
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> simp <;> ring

theorem coin_one : coin 1 1 1 = 1 := by
  ext a b
  simp only [coin, Matrix.one_apply]; split_ifs <;> norm_num

theorem coin_star (u e o : ℂ) : (coin u e o)ᴴ = coin (star u) (star e) (star o) := by
  ext a b
  have fl : b = JointStep.flip a ↔ a = JointStep.flip b := by constructor <;> rintro rfl <;> rw [JointStep.flip_flip]
  simp only [conjTranspose_apply, coin, fl, eq_comm (a := b), star_add, apply_ite star, star_zero, star_div₀, star_sub]
  norm_num

theorem coin_smul (z u e o : ℂ) : z • coin u e o = coin (z * u) (z * e) (z * o) := by
  ext a b
  simp only [Matrix.smul_apply, coin, smul_eq_mul]
  split_ifs <;> ring

/-- The three numbers are read from three entries. -/
theorem coin_inj {u e o u' e' o' : ℂ} (h : coin u e o = coin u' e' o') : u = u' ∧ e = e' ∧ o = o' := by
  have h1 := congrFun (congrFun h (0, true)) (0, true)
  have h2 := congrFun (congrFun h (0, true)) (0, false)
  have h3 := congrFun (congrFun h (0, true)) (1, true)
  simp [coin, JointStep.flip] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1 + h2 + 2 / 3 * h3
  · linear_combination h1 + h2 - 1 / 3 * h3
  · linear_combination h1 - h2

theorem grover_is : grover = coin 1 (-1) (-1) := by
  ext a b; simp only [grover, coin]; split_ifs <;> norm_num

theorem onward_is : onward = coin 1 1 (-1) := by
  ext a b; simp only [onward, coin]; split_ifs <;> norm_num

/-! ## The symmetry of the slice reflections -/

/-- The two axes that are not `k`. -/
def others (k j : Fin 3) : Fin 3 := if j = k then k else 3 - k - j

/-- The six reflections in the slice. `some (k, false)` exchanges the two axes that are not `k`, and `some (k, true)` does it with both signs changed. -/
def mir : Option (Fin 3 × Bool) → Way → Way
  | none, a => a
  | some (k, b), a => (others k a.1, if a.1 = k then a.2 else xor a.2 b)

theorem mir_mir (r a) : mir r (mir r a) = a := by revert r a; decide +kernel
theorem mir_flip (r a) : mir r (JointStep.flip a) = JointStep.flip (mir r a) := by revert r a; decide +kernel

/-- **Each pair of ways goes to one of three pairs**: the same way, opposite ways, two axes. -/
theorem three_pairs : ∀ x y : Way, ∃ r s t, (mir r (mir s (mir t x)) = (0, true) ∧ mir r (mir s (mir t y)) = (0, true) ∧ x = y) ∨
    (mir r (mir s (mir t x)) = (0, true) ∧ mir r (mir s (mir t y)) = (0, false) ∧ x = JointStep.flip y ∧ x ≠ y) ∨
    (mir r (mir s (mir t x)) = (0, true) ∧ mir r (mir s (mir t y)) = (1, true) ∧ x ≠ y ∧ x ≠ JointStep.flip y) := by decide +kernel

/-- **What commutes with the reflections has three free numbers.** -/
theorem by_symmetry (G : Matrix Way Way ℂ) : (∀ r a b, G (mir r a) (mir r b) = G a b) ↔ ∃ u e o, G = coin u e o := by
  constructor
  · intro h
    refine ⟨G (0, true) (0, true) + G (0, true) (0, false) + 4 * G (0, true) (1, true), G (0, true) (0, true) + G (0, true) (0, false) - 2 * G (0, true) (1, true), G (0, true) (0, true) - G (0, true) (0, false), ?_⟩
    ext x y
    obtain ⟨r, s, t, c⟩ := three_pairs x y
    have w : G x y = G (mir r (mir s (mir t x))) (mir r (mir s (mir t y))) := by rw [h, h, h]
    rw [w]
    rcases c with ⟨p, q, e⟩ | ⟨p, q, e, n⟩ | ⟨p, q, n, m⟩
    · subst e
      have : x ≠ JointStep.flip x := (by decide : ∀ x : Way, x ≠ JointStep.flip x) x
      rw [p]; simp only [coin, this, ite_true, ite_false]; ring
    · rw [p, q]; simp only [coin, n, ite_false]; rw [ite_eq_left e]; ring
    · rw [p, q]; simp only [coin, n, m, ite_false]; ring
  · rintro ⟨u, e, o, rfl⟩ r a b
    have i : mir r a = mir r b ↔ a = b := ⟨fun h => by rw [← mir_mir r a, h, mir_mir], fun h => by rw [h]⟩
    simp only [coin, ← mir_flip, i]
    have i' : mir r a = mir r (JointStep.flip b) ↔ a = JointStep.flip b := ⟨fun h => by rw [← mir_mir r a, h, mir_mir], fun h => by rw [h]⟩
    simp only [i']

/-- **All that keeps opposite pairs changes nothing more**: the family is the same for the whole group of the cube, also with the inversion. -/
theorem by_cube (u e o : ℂ) (σ : Equiv.Perm Way) (h : ∀ a, σ (JointStep.flip a) = JointStep.flip (σ a)) (a b : Way) : coin u e o (σ a) (σ b) = coin u e o a b := by
  simp only [coin, ← h, σ.injective.eq_iff]

/-- **If any two ways could be exchanged, two numbers would be left.** -/
theorem by_all (G : Matrix Way Way ℂ) : (∀ σ : Equiv.Perm Way, ∀ a b, G (σ a) (σ b) = G a b) ↔ ∃ u e, G = coin u e e := by
  constructor
  · intro h
    have inv (r) : Function.Bijective (mir r) := Function.Involutive.bijective (mir_mir r)
    obtain ⟨u, e, o, rfl⟩ := (by_symmetry G).1 fun r a b => h (Equiv.ofBijective _ (inv r)) a b
    have k := h (Equiv.swap (0, false) (1, true)) (0, true) (0, false)
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left] at k
    simp [coin, JointStep.flip] at k
    exact ⟨u, e, by rw [show o = e by linear_combination -k]⟩
  · rintro ⟨u, e, rfl⟩ σ a b
    simp only [coin, σ.injective.eq_iff, sub_self, zero_div, ite_self]

/-! ## Norm, involution, mixing -/

theorem unitary_iff (u e o : ℂ) : (coin u e o)ᴴ * coin u e o = 1 ↔ star u * u = 1 ∧ star e * e = 1 ∧ star o * o = 1 := by
  rw [coin_star, coin_mul, ← coin_one]
  exact ⟨coin_inj, fun ⟨a, b, c⟩ => by rw [a, b, c]⟩

theorem involution_iff (u e o : ℂ) : coin u e o * coin u e o = 1 ↔ (u = 1 ∨ u = -1) ∧ (e = 1 ∨ e = -1) ∧ (o = 1 ∨ o = -1) := by
  rw [coin_mul, ← coin_one]
  exact ⟨fun h => by obtain ⟨a, b, c⟩ := coin_inj h; exact ⟨mul_self_eq_one_iff.1 a, mul_self_eq_one_iff.1 b, mul_self_eq_one_iff.1 c⟩,
    fun ⟨a, b, c⟩ => by rw [mul_self_eq_one_iff.2 a, mul_self_eq_one_iff.2 b, mul_self_eq_one_iff.2 c]⟩

/-- Two axes talk to each other. -/
def Mixes (G : Matrix Way Way ℂ) : Prop := ∃ a b : Way, a.1 ≠ b.1 ∧ G a b ≠ 0

theorem mixes_iff (u e o : ℂ) : Mixes (coin u e o) ↔ u ≠ e := by
  have z (a b : Way) (h : a.1 ≠ b.1) : coin u e o a b = (u - e) / 6 := by
    have h1 : a ≠ b := fun k => h (by rw [k])
    have h2 : a ≠ JointStep.flip b := fun k => h (by rw [k]; rfl)
    simp only [coin, h1, h2, ite_false, add_zero]
  constructor
  · rintro ⟨a, b, h, k⟩ rfl
    exact k (by rw [z a b h, sub_self, zero_div])
  · intro h
    exact ⟨(0, true), (1, true), by decide, by rw [z _ _ (by decide)]; exact div_ne_zero (sub_ne_zero.2 h) (by norm_num)⟩

/-- **With full exchange, an involution that mixes is `grover` or its negative.** -/
theorem grover_only (G : Matrix Way Way ℂ) (all : ∀ σ : Equiv.Perm Way, ∀ a b, G (σ a) (σ b) = G a b) (inv : G * G = 1) (mix : Mixes G) : G = grover ∨ G = -grover := by
  obtain ⟨u, e, rfl⟩ := (by_all G).1 all
  obtain ⟨hu, he, -⟩ := (involution_iff u e e).1 inv
  have ne := (mixes_iff u e e).1 mix
  rw [← neg_one_smul ℂ grover, grover_is, coin_smul]
  rcases hu with rfl | rfl <;> rcases he with rfl | rfl <;> first | exact absurd rfl ne | (left; rfl) | (right; norm_num)

/-- **With the symmetry that E8 has there is a second one**, `onward · grover`. -/
theorem two_mixers (G : Matrix Way Way ℂ) : ((∀ r a b, G (mir r a) (mir r b) = G a b) ∧ G * G = 1 ∧ Mixes G) ↔ G = grover ∨ G = -grover ∨ G = onward * grover ∨ G = -(onward * grover) := by
  rw [← neg_one_smul ℂ grover, ← neg_one_smul ℂ (onward * grover), onward_is, grover_is, coin_mul, coin_smul, coin_smul]
  constructor
  · rintro ⟨sym, inv, mix⟩
    obtain ⟨u, e, o, rfl⟩ := (by_symmetry G).1 sym
    obtain ⟨hu, he, ho⟩ := (involution_iff u e o).1 inv
    have ne := (mixes_iff u e o).1 mix
    rcases hu with rfl | rfl <;> rcases he with rfl | rfl <;> rcases ho with rfl | rfl <;> first | exact absurd rfl ne | norm_num
  · have g (u e o : ℂ) (hu : u = 1 ∨ u = -1) (he : e = 1 ∨ e = -1) (ho : o = 1 ∨ o = -1) (ne : u ≠ e) : (∀ r a b, coin u e o (mir r a) (mir r b) = coin u e o a b) ∧ coin u e o * coin u e o = 1 ∧ Mixes (coin u e o) :=
      ⟨(by_symmetry _).2 ⟨u, e, o, rfl⟩, (involution_iff u e o).2 ⟨hu, he, ho⟩, (mixes_iff u e o).2 ne⟩
    rintro (rfl | rfl | rfl | rfl) <;> apply g <;> norm_num

/-- **Not all symmetric unitaries are involutions**, and they mix for each angle but one. -/
theorem angles (s t : ℝ) : (coin (Complex.exp (Complex.I * s)) 1 (Complex.exp (Complex.I * t)))ᴴ * coin (Complex.exp (Complex.I * s)) 1 (Complex.exp (Complex.I * t)) = 1 ∧ ∀ r a b, coin (Complex.exp (Complex.I * s)) 1 (Complex.exp (Complex.I * t)) (mir r a) (mir r b) = coin (Complex.exp (Complex.I * s)) 1 (Complex.exp (Complex.I * t)) a b := by
  have u (x : ℝ) : star (Complex.exp (Complex.I * x)) * Complex.exp (Complex.I * x) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  exact ⟨(unitary_iff _ _ _).2 ⟨u s, by simp, u t⟩, (by_symmetry _).2 ⟨_, _, _, rfl⟩⟩

/-! ## What the roots supply -/

/-- The table of the pairings of the six forward roots: two with itself, zero with the opposite, one with the other four. -/
def gram : Matrix Way Way ℂ := fun a b => if a = b then 2 else if a = JointStep.flip b then 0 else 1

theorem gram_is : gram = coin 6 0 2 := by
  ext a b
  have : ∀ a b : Way, a = b → a ≠ JointStep.flip b := by decide
  simp only [gram, coin]
  split_ifs with h1 h2 <;> first | exact absurd h2 (this a b h1) | norm_num

/-- **It is also the sum of the six reflections.** -/
theorem gram_is_reflections (a b : Way) : gram a b = ∑ r : Fin 3 × Bool, if a = mir (some r) b then 1 else 0 := by
  have h : ∀ a b : Way, (if a = b then 2 else if a = JointStep.flip b then 0 else 1 : ℕ) = ∑ r : Fin 3 × Bool, if a = mir (some r) b then 1 else 0 := by decide +kernel
  have := congrArg (Nat.cast : ℕ → ℂ) (h a b)
  push_cast at this
  exact this

theorem exp_even (z : ℂ) : NormedSpace.exp (coin z 0 0) = coin (Complex.exp z) 1 1 := by
  have h := InvolutionSpectral.exp_sectors grover grover_square.1 z 0
  have e (x y : ℂ) : x • InvolutionSpectral.plus grover + y • InvolutionSpectral.minus grover = coin x y y := by
    ext a b
    simp only [InvolutionSpectral.plus, InvolutionSpectral.minus, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, grover, coin, smul_eq_mul]
    split_ifs <;> ring
  rw [e, e, Complex.exp_zero] at h
  exact h

theorem exp_odd (z : ℂ) : NormedSpace.exp (coin 0 0 z) = coin 1 1 (Complex.exp z) := by
  have sq : onward * onward = 1 := by rw [onward_is, coin_mul, ← coin_one]; norm_num
  have h := InvolutionSpectral.exp_sectors onward sq 0 z
  have e (x y : ℂ) : x • InvolutionSpectral.plus onward + y • InvolutionSpectral.minus onward = coin x x y := by
    ext a b
    simp only [InvolutionSpectral.plus, InvolutionSpectral.minus, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, onward, coin, smul_eq_mul]
    split_ifs <;> ring
  rw [e, e, Complex.exp_zero] at h
  exact h

/-- **All six reflections at one price for the time `t`.** -/
theorem pulse (t : ℝ) : NormedSpace.exp ((-(Complex.I * t)) • gram) = coin (Complex.exp (-(6 * Complex.I * t))) 1 (Complex.exp (-(2 * Complex.I * t))) := by
  have s : (-(Complex.I * t)) • gram = coin (-(6 * Complex.I * t)) 0 0 + coin 0 0 (-(2 * Complex.I * t)) := by
    rw [gram_is, coin_smul]
    ext a b; simp only [coin, Matrix.add_apply]; split_ifs <;> ring
  rw [s, Matrix.exp_add_of_commute _ _ (by unfold Commute SemiconjBy; rw [coin_mul, coin_mul]; norm_num), exp_even, exp_odd, coin_mul, one_mul, one_mul, mul_one]

/-- **It is never `grover`**, at no time and with no phase in front. -/
theorem pulse_never_grover (t : ℝ) (z : ℂ) : NormedSpace.exp ((-(Complex.I * t)) • gram) ≠ z • grover := by
  rw [pulse, grover_is, coin_smul]
  intro h
  obtain ⟨a, b, c⟩ := coin_inj h
  have z1 : z = -1 := by linear_combination b
  have c1 : Complex.exp (-(2 * Complex.I * t)) = 1 := by rw [c, z1]; norm_num
  have : Complex.exp (-(6 * Complex.I * t)) = Complex.exp (-(2 * Complex.I * t)) ^ 3 := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, c1, z1] at a
  norm_num at a

/-- **At a quarter turn it is the other mixer.** -/
theorem pulse_quarter : NormedSpace.exp ((-(Complex.I * (Real.pi / 2 : ℝ))) • gram) = -(onward * grover) := by
  rw [pulse, ← neg_one_smul ℂ (onward * grover), onward_is, grover_is, coin_mul, coin_smul]
  have a : Complex.exp (-(2 * Complex.I * (Real.pi / 2 : ℝ))) = -1 := by
    rw [show -(2 * Complex.I * (Real.pi / 2 : ℝ)) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have b : Complex.exp (-(6 * Complex.I * (Real.pi / 2 : ℝ))) = -1 := by
    rw [show -(6 * Complex.I * (Real.pi / 2 : ℝ)) = ((3 : ℕ) : ℂ) * -(2 * Complex.I * (Real.pi / 2 : ℝ)) by push_cast; ring, Complex.exp_nat_mul, a]; norm_num
  rw [a, b]; norm_num

/-- **Reflections one after the other** move each way to one way. If the result has the symmetry, it is `1` or the opposite. So it does not mix. -/
theorem words_do_not_mix (σ : Way → Way) (h : ∀ r a, σ (mir r a) = mir r (σ a)) : σ = id ∨ σ = JointStep.flip := by
  have k : ∀ x : Way, (∀ r, mir r (0, true) = (0, true) → mir r x = x) → x = (0, true) ∨ x = (0, false) := by decide +kernel
  have t : ∀ y : Way, ∃ r s, mir r (mir s (0, true)) = y := by decide +kernel
  rcases k (σ (0, true)) (fun r e => by rw [← h, e]) with e | e
  · left; funext y; obtain ⟨r, s, rfl⟩ := t y; rw [h, h, e]; rfl
  · right; funext y; obtain ⟨r, s, rfl⟩ := t y; rw [h, h, e, ← mir_flip, ← mir_flip]; rfl

/-! ## The waves -/

section sector
variable {R N : Type*} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N] {S : Matrix R R ℂ} {T : Matrix R N ℂ}

/-- The hop after a unitary with the phase `z` on the sector `T` and `-z̄` on the rest. -/
def turnBy (z : ℂ) (S : Matrix R R ℂ) (T : Matrix R N ℂ) : Matrix R R ℂ := S * (z • (T * Tᴴ) - star z • (1 - T * Tᴴ))

/-- **The phase of the coin is the mass.** With `z = e^{−iμ}` the sector has the waves `w` with `w + wᴴ = 2 cos μ · c`. For `μ = 0` this is `JointStep.carries_of`. No second side is used. -/
theorem phase_is_mass (s : S * S = 1) (sh : Sᴴ = S) (t : Tᴴ * T = 1) {c μ : ℝ} (m : Tᴴ * S * T = (c : ℂ) • 1) {w : Matrix N N ℂ} (hw : wᴴ * w = 1) (dw : w + wᴴ = ((2 * (Real.cos μ * c) : ℝ) : ℂ) • 1) :
    let z := Complex.exp (-(Complex.I * μ))
    let J := T - z • (S * T * w)
    turnBy z S T * J = J * w ∧ Jᴴ * J = (2 : ℂ) • 1 - (c : ℂ) • (z • w + star z • wᴴ) := by
  intro z J
  have zz : star z * z = 1 := by
    simp only [z, RCLike.star_def]; rw [← Complex.exp_conj, ← Complex.exp_add]; simp
  have zp : z + star z = 2 * Real.cos μ := by
    simp only [z, RCLike.star_def]; rw [← Complex.exp_conj, Complex.ofReal_cos, Complex.cos]
    simp; ring_nf
  have ww : w * w = ((2 * (Real.cos μ * c) : ℝ) : ℂ) • w - 1 := by
    have := congrArg (· * w) dw
    simp only [add_mul, hw, smul_mul_assoc, one_mul] at this
    exact eq_sub_of_add_eq this
  have u1 : turnBy z S T * T = z • (S * T) := by
    unfold turnBy
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, t, Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero, sub_zero, Matrix.mul_smul]
  have u2 : turnBy z S T * (S * T) = ((z + star z) * c) • (S * T) - star z • T := by
    unfold turnBy
    have e : T * Tᴴ * (S * T) = (c : ℂ) • T := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, m, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, e, Matrix.one_mul, smul_sub, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc S S T, s, Matrix.one_mul]
    module
  constructor
  · simp only [J]
    rw [Matrix.mul_sub, u1, Matrix.mul_smul, ← Matrix.mul_assoc, u2, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (S * T) w w, ww, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, zp]
    push_cast
    linear_combination (norm := module) zz • (T * w)
  · have c1 : (S * T * w)ᴴ * T = (c : ℂ) • wᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, sh, Matrix.mul_assoc, m, Matrix.mul_smul, Matrix.mul_one]
    have c2 : Tᴴ * (S * T * w) = (c : ℂ) • w := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, m, Matrix.smul_mul, Matrix.one_mul]
    have c3 : (S * T * w)ᴴ * (S * T * w) = 1 := by
      rw [conjTranspose_mul, conjTranspose_mul, sh, Matrix.mul_assoc, ← Matrix.mul_assoc (Tᴴ * S), Matrix.mul_assoc Tᴴ S, ← Matrix.mul_assoc S S T, s, Matrix.one_mul, t, Matrix.one_mul, hw]
    simp only [J, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, t, c1, c2, c3]
    linear_combination (norm := module) zz • (1 : Matrix N N ℂ)

/-- **Each wave of the sector**, for any `N(k) = Tᴴ S T`: if a state `v` has `N v = c v` and `λ² − 2cλ + 1 = 0`, there is a wave with the factor `λ`. -/
theorem sector_wave (s : S * S = 1) (t : Tᴴ * T = 1) {v : N → ℂ} {c l : ℂ} (hv : (Tᴴ * S * T) *ᵥ v = c • v) (hl : l * l = 2 * c * l - 1) :
    turn S T *ᵥ (T *ᵥ v - l • ((S * T) *ᵥ v)) = l • (T *ᵥ v - l • ((S * T) *ᵥ v)) := by
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, sector_first t, sector_second s, sub_mulVec, smul_mulVec, ← mulVec_mulVec v (S * T) (Tᴴ * S * T), hv, mulVec_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, hl]
  module
end sector

/-! ### A mass with no second side -/

/-- All ways alike. -/
def alike (m : Type*) [DecidableEq m] : Matrix (Way × m) m ℂ := fun s j => if s.2 = j then (((√6)⁻¹ : ℝ) : ℂ) else 0

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A hop that turns the way round and acts with `g b` on the rest. -/
def hopBy (k : Fin 3 → ℝ) (g : Way → Matrix m m ℂ) : Matrix (Way × m) (Way × m) ℂ := fun p q => if p.1 = JointStep.flip q.1 then ph k q.1 * g q.1 p.2 q.2 else 0

theorem hopBy_self (k : Fin 3 → ℝ) (g : Way → Matrix m m ℂ) (back : ∀ a, g (JointStep.flip a) * g a = 1) (st : ∀ a, (g a)ᴴ = g (JointStep.flip a)) : hopBy k g * hopBy k g = 1 ∧ (hopBy k g)ᴴ = hopBy k g := by
  have fl (a b : Way) : a = JointStep.flip b ↔ b = JointStep.flip a := by constructor <;> rintro rfl <;> rw [JointStep.flip_flip]
  constructor
  · ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single (JointStep.flip b) (fun c _ h => sum_eq_zero fun l _ => by simp [hopBy, h]) (by simp)]
    by_cases h : a = b
    · subst h
      have e := congrFun (congrFun (back a) i) j
      rw [Matrix.mul_apply] at e
      simp only [hopBy, JointStep.flip_flip, ite_true]
      rw [sum_congr rfl fun l _ => show ph k (JointStep.flip a) * g (JointStep.flip a) i l * (ph k a * g a l j) = (ph k (JointStep.flip a) * ph k a) * (g (JointStep.flip a) i l * g a l j) by ring, ← mul_sum, e, (ph_flip k a).2, one_mul]
      simp [Matrix.one_apply]
    · simp [hopBy, JointStep.flip_flip, h]
  · ext ⟨a, i⟩ ⟨b, j⟩
    by_cases h : a = JointStep.flip b
    · subst h
      have e := congrFun (congrFun (st (JointStep.flip b)) i) j
      rw [conjTranspose_apply, JointStep.flip_flip] at e
      simp only [conjTranspose_apply, hopBy, JointStep.flip_flip, ite_true, star_mul', e]
      rw [← (ph_flip k (JointStep.flip b)).1, JointStep.flip_flip]
    · have h' : ¬b = JointStep.flip a := fun g => h ((fl b a).1 g)
      simp [conjTranspose_apply, hopBy, h, h']

theorem alike_iso : (alike m)ᴴ * alike m = 1 := by
  have sr : (starRingEnd ℂ) (((√6)⁻¹ : ℝ) : ℂ) = (((√6)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, alike, Fintype.sum_prod_type, Matrix.one_apply]
  have one (a : Way) : ∑ l : m, star (if l = i then (((√6)⁻¹ : ℝ) : ℂ) else 0) * (if l = j then (((√6)⁻¹ : ℝ) : ℂ) else 0) = if i = j then 1 / 6 else 0 := by
    rw [sum_eq_single i (fun l _ h => by simp [h]) (by simp)]
    by_cases h : i = j
    · simp only [ite_true, h, RCLike.star_def, sr, six_share]
    · simp [h]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => one (a, b)]
  simp only [Fin.sum_univ_three, Fintype.sum_bool]
  split_ifs <;> norm_num

/-- What the hop does to a state that is alike in all ways. -/
theorem alike_mean (k : Fin 3 → ℝ) (g : Way → Matrix m m ℂ) : (alike m)ᴴ * hopBy k g * alike m = (1 / 6 : ℂ) • ∑ a, ph k a • g a := by
  have sr : (starRingEnd ℂ) (((√6)⁻¹ : ℝ) : ℂ) = (((√6)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have r1 (s : Way × m) (j : m) : (hopBy k g * alike m) s j = (((√6)⁻¹ : ℝ) : ℂ) * (ph k (JointStep.flip s.1) * g (JointStep.flip s.1) s.2 j) := by
    obtain ⟨a, i⟩ := s
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single (JointStep.flip a)]
    · rw [sum_eq_single j (fun l _ h => by simp [alike, h]) (by simp)]
      simp only [hopBy, alike, JointStep.flip_flip, ite_true]; ring
    · intro c _ h
      have : ¬a = JointStep.flip c := fun e => h (by rw [e, JointStep.flip_flip])
      exact sum_eq_zero fun l _ => by simp [hopBy, this]
    · simp
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum]
  let f : Way ≃ Way := ⟨JointStep.flip, JointStep.flip, JointStep.flip_flip, JointStep.flip_flip⟩
  rw [← Equiv.sum_comp f]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single i (fun l _ h => by simp [alike, conjTranspose_apply, h]) (by simp), r1]
  simp only [alike, conjTranspose_apply, ite_true, RCLike.star_def, sr, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, six_share, show JointStep.flip (f a) = a from JointStep.flip_flip a]

theorem sum_ph (k : Fin 3 → ℝ) (j : Fin 3) : ph k (j, true) + ph k (j, false) = 2 * (Real.cos (k j) : ℂ) ∧ ph k (j, true) - ph k (j, false) = 2 * Complex.I * (Real.sin (k j) : ℂ) := by
  have e1 : ph k (j, true) = Real.cos (k j) + Complex.I * Real.sin (k j) := by
    simp only [ph, ite_true]; rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
  have e2 : ph k (j, false) = Real.cos (k j) - Complex.I * Real.sin (k j) := by
    simp only [ph, Bool.false_eq_true, ite_false]; rw [mul_comm, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [e1, e2]; constructor <;> ring

open ForwardStep ConcreteFermion in
/-- **The walk with mass in 48 dimensions**: six ways and the two walls. The coin is one of the family. -/
theorem carries_mass_slim (μ : ℝ) (k : Fin 3 → ℝ) : let z := Complex.exp (-(Complex.I * μ)); let S := hopBy (m := Sites) k fun _ => 1
    let J := alike Sites - z • (S * alike Sites * pair μ k)
    turnBy z S (alike Sites) * J = J * pair μ k ∧ Jᴴ * J = (2 : ℂ) • 1 - ((mean k : ℝ) : ℂ) • (z • pair μ k + star z • (pair μ k)ᴴ) := by
  obtain ⟨s, sh⟩ := hopBy_self (m := Sites) k (fun _ => 1) (fun _ => by simp) fun _ => by simp
  refine phase_is_mass s sh alike_iso ?_ (pair_unitary μ k) (pair_double μ k)
  rw [alike_mean, ← sum_smul, smul_smul, Fintype.sum_prod_type]
  congr 1
  rw [Fin.sum_univ_three]
  simp only [Fintype.sum_bool, (sum_ph k _).1, mean]
  push_cast; ring

/-- The unitary at the node of `turnBy` is `coin z (−z̄) (−z̄)`, with nothing on the rest. -/
theorem turnBy_coin (z : ℂ) : z • (alike m * (alike m)ᴴ) - star z • (1 - alike m * (alike m)ᴴ) = coin z (-star z) (-star z) ⊗ₖ (1 : Matrix m m ℂ) := by
  have sr : (starRingEnd ℂ) (((√6)⁻¹ : ℝ) : ℂ) = (((√6)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have p (a b : Way) (i j : m) : (alike m * (alike m)ᴴ) (a, i) (b, j) = if i = j then 1 / 6 else 0 := by
    rw [Matrix.mul_apply, sum_eq_single i (fun l _ h => by simp [alike, Ne.symm h]) (by simp)]
    by_cases h : i = j
    · simp only [alike, conjTranspose_apply, h, ite_true, RCLike.star_def, sr, six_share]
    · simp [alike, conjTranspose_apply, h, Ne.symm h]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, p, Matrix.kroneckerMap_apply, coin, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h : i = j <;> by_cases g : a = b <;> simp [h, g] <;> ring

/-! ### A hop that turns the spin -/

/-- The three matrices of a spin of two. -/
def sigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

theorem sigma_facts : (∀ j, (sigma j)ᴴ = sigma j ∧ sigma j * sigma j = 1) ∧ ∀ i j, i ≠ j → sigma i * sigma j = -(sigma j * sigma i) := by
  constructor
  · intro j; constructor <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [sigma, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (ext a b; fin_cases a <;> fin_cases b <;> simp [sigma, Matrix.mul_apply, Fin.sum_univ_two])

/-- A turn of the spin about the axis of the hop, by the angle `2θ`, in the sense of the hop. -/
def spinTurn (θ : ℝ) (a : Way) : Matrix (Fin 2) (Fin 2) ℂ := (Real.cos θ : ℂ) • 1 + (Complex.I * (if a.2 then (Real.sin θ : ℂ) else -Real.sin θ)) • sigma a.1

theorem spinTurn_back (θ : ℝ) (a : Way) : spinTurn θ (JointStep.flip a) * spinTurn θ a = 1 ∧ (spinTurn θ a)ᴴ = spinTurn θ (JointStep.flip a) := by
  obtain ⟨j, b⟩ := a
  obtain ⟨h, q⟩ := sigma_facts.1 j
  have sc : (Real.cos θ : ℂ) * Real.cos θ + (Real.sin θ : ℂ) * Real.sin θ = 1 := by exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq θ] : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  have key (x y : ℂ) (hx : x * x = -1) (e : (Real.cos θ : ℂ) * Real.cos θ + y * y = 1) : ((Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (x * -y) • sigma j) * ((Real.cos θ : ℂ) • 1 + (x * y) • sigma j) = 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, q, smul_smul]
    linear_combination (norm := module) e • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (y * y * hx) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  constructor
  · cases b
    · have := key Complex.I (-Real.sin θ) Complex.I_mul_I (by rw [neg_mul_neg]; exact sc)
      simpa [spinTurn, JointStep.flip] using this
    · simpa [spinTurn, JointStep.flip] using key Complex.I (Real.sin θ) Complex.I_mul_I sc
  · cases b <;> simp only [spinTurn, JointStep.flip, conjTranspose_add, conjTranspose_smul, conjTranspose_one, h, star_mul', RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, map_neg, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;> congr 2 <;> ring

/-- **What comes back to the uniform state reads the spin**, if `sin θ` and `sin k` are not zero. -/
theorem spin_turns (θ : ℝ) (k : Fin 3 → ℝ) : hopBy k (spinTurn θ) * hopBy k (spinTurn θ) = 1 ∧ (hopBy k (spinTurn θ))ᴴ = hopBy k (spinTurn θ) ∧
    (alike (Fin 2))ᴴ * hopBy k (spinTurn θ) * alike (Fin 2) = ((Real.cos θ * ForwardStep.mean k : ℝ) : ℂ) • 1 - (Real.sin θ / 3 : ℂ) • ∑ j, (Real.sin (k j) : ℂ) • sigma j := by
  obtain ⟨s, sh⟩ := hopBy_self k (spinTurn θ) (fun a => (spinTurn_back θ a).1) fun a => (spinTurn_back θ a).2
  refine ⟨s, sh, ?_⟩
  rw [alike_mean, Fintype.sum_prod_type]
  have g (j : Fin 3) : ∑ b, ph k (j, b) • spinTurn θ (j, b) = (2 * (Real.cos (k j) : ℂ) * Real.cos θ) • 1 - (2 * (Real.sin (k j) : ℂ) * Real.sin θ) • sigma j := by
    rw [Fintype.sum_bool]
    have a := (sum_ph k j).1
    have b := (sum_ph k j).2
    have e : ph k (j, true) • spinTurn θ (j, true) + ph k (j, false) • spinTurn θ (j, false) = ((ph k (j, true) + ph k (j, false)) * Real.cos θ) • 1 + ((ph k (j, true) - ph k (j, false)) * (Complex.I * Real.sin θ)) • sigma j := by
      simp only [spinTurn, ite_true, ite_false, Bool.false_eq_true]; module
    rw [e, a, b, show 2 * Complex.I * (Real.sin (k j) : ℂ) * (Complex.I * Real.sin θ) = -(2 * (Real.sin (k j) : ℂ) * Real.sin θ) by linear_combination (2 * (Real.sin (k j) : ℂ) * Real.sin θ) * Complex.I_mul_I]
    module
  rw [sum_congr rfl fun j _ => g j, Fin.sum_univ_three, Fin.sum_univ_three, ForwardStep.mean]
  push_cast; module

/-- Its two values: `cos ω = cos θ · mean k ± sin θ · |sin k| / 3`. -/
theorem spin_square (k : Fin 3 → ℝ) : (∑ j, (Real.sin (k j) : ℂ) • sigma j) * (∑ j, (Real.sin (k j) : ℂ) • sigma j) = ((∑ j, Real.sin (k j) ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨h, c⟩ := sigma_facts
  have c01 := c 1 0 (by decide)
  have c02 := c 2 0 (by decide)
  have c12 := c 2 1 (by decide)
  simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (h _).2, c01, c02, c12, smul_smul]
  push_cast; module

/-! ### The waves of the second mixer -/

/-- **`onward · grover` has other waves.** If `x` is a zero of the derivative of `(X − cos k₀)(X − cos k₁)(X − cos k₂)`, there is a wave with `cos ω = −x`. -/
theorem other_waves (k : Fin 3 → ℝ) {x l : ℂ} (hx : 3 * x ^ 2 - 2 * (Real.cos (k 0) + Real.cos (k 1) + Real.cos (k 2)) * x + (Real.cos (k 0) * Real.cos (k 1) + Real.cos (k 0) * Real.cos (k 2) + Real.cos (k 1) * Real.cos (k 2)) = 0)
    (ne : ∀ j, (Real.cos (k j) : ℂ) ≠ x) (hl : l * l + 2 * x * l + 1 = 0) : ∃ v : Way → ℂ, v ≠ 0 ∧ (hopDir k * (onward * grover)) *ᵥ v = l • v := by
  have l0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have p (a : Way) : ph k (JointStep.flip a) * ph k a = 1 := (ph_flip k a).2
  have den (j : Fin 3) : (l + ph k (j, true)) * (l + ph k (j, false)) = 2 * l * (Real.cos (k j) - x) := by
    have := (sum_ph k j).1
    have q : ph k (j, true) * ph k (j, false) = 1 := p (j, false)
    linear_combination l * this + q + hl
  have nz (j : Fin 3) : (l + ph k (j, true)) * (l + ph k (j, false)) ≠ 0 := by
    rw [den]; exact mul_ne_zero (mul_ne_zero two_ne_zero l0) (sub_ne_zero.2 (ne j))
  have nza (a : Way) : l + ph k a ≠ 0 := by
    obtain ⟨j, b⟩ := a
    cases b
    · exact right_ne_zero_of_mul (nz j)
    · exact left_ne_zero_of_mul (nz j)
  let v : Way → ℂ := fun a => ph k (JointStep.flip a) / (l + ph k (JointStep.flip a))
  have pair (j : Fin 3) : ∑ b, v (j, b) = 1 + (x + 1 / l) / (Real.cos (k j) - x) := by
    rw [Fintype.sum_bool]
    simp only [v, JointStep.flip, Bool.not_true, Bool.not_false]
    have d' : (l + ph k (j, false)) * (l + ph k (j, true)) = 2 * l * (Real.cos (k j) - x) := by rw [mul_comm, den]
    rw [div_add_div _ _ (nza _) (nza _), d']
    have := (sum_ph k j).1
    have q : ph k (j, true) * ph k (j, false) = 1 := p (j, false)
    have n := sub_ne_zero.2 (ne j)
    field_simp
    linear_combination l * this + 2 * q
  have n0 := sub_ne_zero.2 (ne 0)
  have n1 := sub_ne_zero.2 (ne 1)
  have n2 := sub_ne_zero.2 (ne 2)
  have z : 1 / ((Real.cos (k 0) : ℂ) - x) + 1 / ((Real.cos (k 1) : ℂ) - x) + 1 / ((Real.cos (k 2) : ℂ) - x) = 0 := by
    field_simp
    linear_combination hx
  have sum : ∑ a, v a = 3 := by
    rw [Fintype.sum_prod_type, sum_congr rfl fun j _ => pair j, Fin.sum_univ_three]
    linear_combination (x + 1 / l) * z
  refine ⟨v, fun h => ?_, ?_⟩
  · rw [h] at sum; norm_num at sum
  · have dg : hopDir k * onward = diagonal fun a => ph k (JointStep.flip a) := by
      ext a c
      rw [Matrix.mul_apply, sum_eq_single (JointStep.flip c) (fun b _ h => by simp [onward, h]) (by simp)]
      by_cases h : a = c <;> simp [hopDir, onward, JointStep.flip_flip, h, diagonal]
    funext a
    rw [← Matrix.mul_assoc, dg, ← mulVec_mulVec, mulVec_diagonal]
    have g : (grover *ᵥ v) a = 1 / 3 * ∑ b, v b - v a := by
      simp only [Matrix.mulVec, dotProduct, grover, sub_mul, sum_sub_distrib, mul_sum]; simp
    rw [g, sum, Pi.smul_apply, smul_eq_mul]
    simp only [v]
    have := nza (JointStep.flip a)
    field_simp; ring

/-- **Its cone is not round.** Along an axis the waves are `x = 1`, which does not move, and `x = (1 + 2 cos t)/3`. Along the diagonal of space both are `x = cos t`. -/
theorem not_round (t : ℝ) : (∀ x : ℝ, 3 * x ^ 2 - 2 * (Real.cos t + 1 + 1) * x + (Real.cos t * 1 + Real.cos t * 1 + 1 * 1) = 0 ↔ x = 1 ∨ x = (1 + 2 * Real.cos t) / 3) ∧
    ∀ x : ℝ, 3 * x ^ 2 - 2 * (Real.cos t + Real.cos t + Real.cos t) * x + (Real.cos t * Real.cos t + Real.cos t * Real.cos t + Real.cos t * Real.cos t) = 0 ↔ x = Real.cos t := by
  constructor <;> intro x
  · rw [show 3 * x ^ 2 - 2 * (Real.cos t + 1 + 1) * x + (Real.cos t * 1 + Real.cos t * 1 + 1 * 1) = 3 * ((x - 1) * (x - (1 + 2 * Real.cos t) / 3)) by ring]
    simp [sub_eq_zero]
  · rw [show 3 * x ^ 2 - 2 * (Real.cos t + Real.cos t + Real.cos t) * x + (Real.cos t * Real.cos t + Real.cos t * Real.cos t + Real.cos t * Real.cos t) = 3 * (x - Real.cos t) ^ 2 by ring]
    simp [sub_eq_zero]

/-! ## Without mixing -/

/-- **A coin that does not mix keeps the axis for ever**, with any phases on the links: no amplitude goes from one axis to another, and the hop keeps the axis too. -/
theorem axis_kept {u e o : ℂ} (h : ¬Mixes (coin u e o)) {a b : Way} (ab : a.1 ≠ b.1) : coin u e o a b = 0 ∧ (JointStep.flip a).1 = a.1 := by
  refine ⟨?_, rfl⟩
  by_contra n
  exact h ⟨a, b, ab, n⟩

end E8Action.PortCoin
