import E8Transitions.MixedStep
import E8Action.ForwardStep

/-!
# Which hops does E8 take?

Three candidates: a hop by a forward root at each tick, the twelve silent roots beside one common tick, and forward and backward hops beside that tick (`MixedStep`).

**1. The forced hop keeps no bill** (`no_bill`). The matter is the step `ForwardStep.pair`. The links are anything at all with finitely many states: a phase on each axis that depends on their state, any rule `V` of their own that can be undone, and any bill `L` of their own. The bill of matter is the phase of its free wave. **Let the sum of the two bills be kept. Then no state of the links moves matter at all** (`mean² = 1`).
* Why: a wave at rest and the wave at the corner, half a turn away on each axis (`mirror`, `corner_wave`), are moved by the links alike, but for the sign. Their bills differ by a half turn, and by the opposite half turn for the empty place. So the links would have to pay two prices for one event.
* This takes no number, no weak price and no special light.

**So if E8 keeps a bill and light can act on matter, then the hop is not forced.**

**2. Which roots are left beside the common tick?** (`neutral`) Twenty-two roots do not move the clock:

| Roots | Move in space | Inner address |
| --- | --- | --- |
| 12, the slice roots | `√2` hops | Kept |
| 8 | `√3/2` of a hop | Changed |
| 2 | None | Changed |

* `only_twelve`: **a root that does not move the clock and keeps the inner address is one of the twelve.** The inner address is what a root does along the `24` roots at a right angle to spacetime (`inner`).
* `not_one_act`: a forward hop beside the tick is no single act of E8. The reflection in it does not take the lattice to itself. So the reading of `RootHop.even_forced` is not open to it.
* `no_word`: and it is no word of silent roots, however long. So it needs a forward or a backward root.

**3. What the twelve alone can not do.** `parity`: they keep the parity of the place. So the places come apart into two halves that never meet. A forward hop beside the tick joins them (`joins`).

**4. What speaks against the twelve alone**, by number (`tools/which_hop.py`). Matter on them is round at long waves. At the next order it is not: the rate depends on the direction. With forward and backward hops at the price `1/12` and silent hops at `√2/12`, the rates of `ParticleSubstrate.FixedWalk`, the next order is round too. At these rates each of the 24 roots has the same weight for each length.

**5. What is left** (`all_roots`, `spacetime_step`). All of these keep a bill beside the common tick.

| | Clock exact in each part of the state | One root for each act | Round to the next order, by number |
| --- | --- | --- | --- |
| The twelve | Yes | Yes | No |
| The twelve, and forward and backward hops beside the tick | Yes | No | Yes |
| All 24 roots of spacetime, one act each | No. A forward root goes one ahead and a backward one back | Yes | Yes |

**So:** the forced hop is out, if a bill is kept and light can act on matter. **If the clock is exact, and each act is one root that keeps the inner address, then E8 takes the twelve and nothing else.** The matter of the constants gives up one of the first two. `OwnCount` says what this costs: a fourth direction to go.
-/

noncomputable section
namespace E8Transitions.WhichHop
open Matrix E8Action E8Action.ForwardStep E8Action.ConcreteFermion
open E8Action.ClockAlignment (sliceRoots clockAxisRoots)
open E8Action.ClockRing (V clockReading)
open E8Substrate.Lattices (pairing)
open E8Action.ClockRing (rootList)

/-! ## 1. A forced hop keeps no bill -/

theorem pair_blocks (μ : ℝ) (k : Fin 3 → ℝ) : pair μ k = fromBlocks ((Real.cos μ : ℂ) • walk k) ((-Complex.I * Real.sin μ) • walk k) ((-Complex.I * Real.sin μ) • (walk k)ᴴ) ((Real.cos μ : ℂ) • (walk k)ᴴ) := by
  simp [pair, both, bridge, fromBlocks_multiply]

theorem turn_rest : turn 0 = 0 := by simp [turn, tilt, tilt', five]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The upper waves at rest. -/
def upper : Matrix Sites Sites ℂ := (2 : ℂ)⁻¹ • fromBlocks 1 1 1 1

/-- The lower waves at rest. -/
def lowerPart : Matrix Sites Sites ℂ := (2 : ℂ)⁻¹ • fromBlocks 1 (-1) (-1) 1

/-- These are the two parts of the step at rest, with the phases `∓μ`. -/
theorem rest_parts (μ : ℝ) : pair μ 0 * upper = Complex.exp (-(Complex.I * μ)) • upper ∧ pair μ 0 * lowerPart = Complex.exp (Complex.I * μ) • lowerPart ∧ upper + lowerPart = 1 ∧ upper * lowerPart = 0 := by
  have w0 : walk 0 = 1 := by rw [walk, turn_rest]; simp [mean]; norm_num
  have a : Complex.exp (Complex.I * μ) = Real.cos μ + Complex.I * Real.sin μ := by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have b : Complex.exp (-(Complex.I * μ)) = Real.cos μ - Complex.I * Real.sin μ := by
    rw [show -(Complex.I * (μ : ℂ)) = (-(μ : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pair_blocks, w0, b, upper, Matrix.mul_smul, fromBlocks_multiply, smul_comm, fromBlocks_smul (Real.cos μ - Complex.I * Real.sin μ : ℂ)]
    congr 2 <;> simp <;> module
  · rw [pair_blocks, w0, a, lowerPart, Matrix.mul_smul, fromBlocks_multiply, smul_comm, fromBlocks_smul (Real.cos μ + Complex.I * Real.sin μ : ℂ)]
    congr 2 <;> simp <;> module
  · rw [upper, lowerPart, ← smul_add, fromBlocks_add]
    rw [← fromBlocks_one, fromBlocks_smul]; congr 1 <;> simp <;> module
  · rw [upper, lowerPart, smul_mul_smul_comm, fromBlocks_multiply]; simp

/-- What one tick with the phases `θ` on the links takes from the lower waves at rest to the upper ones. -/
theorem moved (μ : ℝ) (θ : Fin 3 → ℝ) : upper * pair μ θ * lowerPart = (Complex.I * Complex.exp (Complex.I * μ) / 2) • fromBlocks (turn θ) (-turn θ) (turn θ) (-turn θ) := by
  have a : Complex.exp (Complex.I * μ) = Real.cos μ + Complex.I * Real.sin μ := by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have w' : (walk θ)ᴴ = walk θ - (2 * Complex.I) • turn θ := by rw [walk_adjoint, walk]; module
  rw [pair_blocks, w', a, upper, lowerPart, smul_mul, smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul, fromBlocks_smul]
  congr 1 <;> simp <;> module

/-- **One tick takes the share `1 − (mean θ)²` of each lower wave at rest up**, for each mass. -/
theorem goes_up (μ : ℝ) (θ : Fin 3 → ℝ) : (upper * pair μ θ * lowerPart)ᴴ * (upper * pair μ θ * lowerPart) = ((1 - mean θ ^ 2 : ℝ) : ℂ) • lowerPart := by
  have t : (turn θ)ᴴ = turn θ := five_hermitian _ _ _
  have e : star (Complex.I * Complex.exp (Complex.I * μ) / 2) * (Complex.I * Complex.exp (Complex.I * μ) / 2) = 1 / 4 := by
    have : star (Complex.exp (Complex.I * μ)) * Complex.exp (Complex.I * μ) = 1 := by rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
    simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat] at this ⊢
    linear_combination (-(Complex.I ^ 2) / 4) * this - Complex.I_sq / 4
  rw [moved, conjTranspose_smul, fromBlocks_conjTranspose, smul_mul_smul_comm, e, fromBlocks_multiply, lowerPart]
  simp only [conjTranspose_neg, t, turn_square, Matrix.neg_mul, Matrix.mul_neg, neg_neg, fromBlocks_smul]
  congr 1 <;> module

/-- Half a turn of the momentum on each axis. -/
def half : Fin 3 → ℝ := fun _ => Real.pi

theorem mean_mirror (k : Fin 3 → ℝ) : mean (k + half) = -mean k := by
  simp only [mean, half, Pi.add_apply, Real.cos_add_pi]; ring

/-- **The step at the partner is minus the step.** -/
theorem mirror (μ : ℝ) (k : Fin 3 → ℝ) : pair μ (k + half) = -pair μ k := by
  have t : turn (k + half) = -turn k := by
    have a : (fun j => Real.sin ((k + half) j) / √3) = -fun j => Real.sin (k j) / √3 := by
      funext j; simp only [half, Pi.add_apply, Pi.neg_apply, Real.sin_add_pi]; ring
    have b : tilt (k + half) = -tilt k := by simp only [tilt, half, Pi.add_apply, Real.cos_add_pi]; ring
    have c : tilt' (k + half) = -tilt' k := by simp only [tilt', half, Pi.add_apply, Real.cos_add_pi]; ring
    rw [turn, turn, a, b, c, five_eq, five_eq]
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]; abel
  have w : walk (k + half) = -walk k := by
    rw [walk, walk, mean_mirror, t, Complex.ofReal_neg, neg_smul, smul_neg]; abel
  have b : both (k + half) = -both k := by
    rw [both, both, w, conjTranspose_neg, fromBlocks_neg, neg_zero]
  rw [ForwardStep.pair, ForwardStep.pair, b, Matrix.neg_mul]

/-- Upper less lower. -/
def side : Matrix Sites Sites ℂ := upper - lowerPart

/-- **The waves at the corner**: what was the upper wave at rest has the phase `μ − π`, and the lower one `π − μ`. -/
theorem corner_wave (μ : ℝ) : pair μ half * upper = Complex.exp (-(Complex.I * (μ - Real.pi))) • upper ∧ pair μ half * lowerPart = Complex.exp (-(Complex.I * (Real.pi - μ))) • lowerPart := by
  have s : pair μ half = -pair μ 0 := by simpa using mirror μ 0
  obtain ⟨a, b, _⟩ := rest_parts μ
  have p : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm]; exact Complex.exp_pi_mul_I
  have p' : Complex.exp (-(Complex.I * Real.pi)) = -1 := by rw [Complex.exp_neg, p]; norm_num
  constructor
  · rw [s, Matrix.neg_mul, a, show -(Complex.I * ((μ : ℂ) - Real.pi)) = -(Complex.I * μ) + Complex.I * Real.pi by ring, Complex.exp_add, p]; module
  · rw [s, Matrix.neg_mul, b, show -(Complex.I * ((Real.pi : ℂ) - μ)) = Complex.I * μ + -(Complex.I * Real.pi) by ring, Complex.exp_add, p']; module

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Something on matter alone. -/
def onMatter (A : Matrix Sites Sites ℂ) : Matrix (Sites × Λ) (Sites × Λ) ℂ := fun x y => if x.2 = y.2 then A x.1 y.1 else 0

/-- Something on the links alone. -/
def onLinks (B : Matrix Λ Λ ℂ) : Matrix (Sites × Λ) (Sites × Λ) ℂ := fun x y => if x.1 = y.1 then B x.2 y.2 else 0

/-- Matter hops at each tick, with the phases `θ` that the links have. -/
def driven (μ : ℝ) (θ : Λ → Fin 3 → ℝ) : Matrix (Sites × Λ) (Sites × Λ) ℂ := fun x y => if x.2 = y.2 then pair μ (θ y.2) x.1 y.1 else 0

theorem swap (A : Matrix Sites Sites ℂ) (B : Matrix Λ Λ ℂ) : onMatter A * onLinks B = onLinks B * onMatter A := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [onMatter, onLinks, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]

/-- **A forced hop keeps no bill.** `V` is the rule of the links and `L` their bill. `rest` and `there`: matter with its phase, and the links with theirs, are kept, for the waves at rest and at the corner. Then no state of the links moves matter. -/
theorem no_bill (μ : ℝ) (θ : Λ → Fin 3 → ℝ) (V L : Matrix Λ Λ ℂ) (undo : IsUnit V)
    (rest : Commute (onMatter ((μ : ℂ) • side) + onLinks L) (onLinks V * driven μ θ))
    (there : Commute (onMatter (((μ - Real.pi : ℝ) : ℂ) • side) + onLinks L) (onLinks V * driven μ fun x => θ x + half)) (x : Λ) : mean (θ x) ^ 2 = 1 := by
  have neg : driven μ (fun x => θ x + half) = -driven μ θ := by
    ext a b; simp only [driven, mirror, Matrix.neg_apply]; split_ifs <;> simp
  rw [neg, Matrix.mul_neg] at there
  have there := (Commute.neg_right_iff).1 there
  have diff := rest.sub_left there
  have e : onMatter ((μ : ℂ) • side) + onLinks L - (onMatter (((μ - Real.pi : ℝ) : ℂ) • side) + onLinks L) = (Real.pi : ℂ) • onMatter (Λ := Λ) side := by
    ext a b; simp only [onMatter, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
  rw [e] at diff
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have c : onMatter side * (onLinks V * driven μ θ) = onLinks V * driven μ θ * onMatter side := by
    have := diff.eq
    rw [Matrix.smul_mul, Matrix.mul_smul] at this
    exact smul_right_injective _ pi0 this
  obtain ⟨u, hu⟩ := undo
  have back : onLinks (↑u⁻¹ : Matrix Λ Λ ℂ) * onLinks V = 1 := by
    have h : (↑u⁻¹ : Matrix Λ Λ ℂ) * V = 1 := by rw [← hu]; exact u.inv_mul
    ext ⟨a, y⟩ ⟨b, z⟩
    have := congrFun (congrFun h y) z
    by_cases ab : a = b
    · subst ab; simpa [onLinks, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
    · simp [onLinks, Matrix.mul_apply, Fintype.sum_prod_type, ab]
  have d : onMatter side * driven μ θ = driven μ θ * onMatter side := by
    have := congrArg (onLinks (↑u⁻¹ : Matrix Λ Λ ℂ) * ·) c
    simp only [← Matrix.mul_assoc] at this
    rwa [← swap, Matrix.mul_assoc (onMatter side), back, Matrix.mul_one, Matrix.one_mul] at this
  have p : side * pair μ (θ x) = pair μ (θ x) * side := by
    ext a b
    have := congrFun (congrFun d (a, x)) (b, x)
    simpa [onMatter, driven, Matrix.mul_apply, Fintype.sum_prod_type] using this
  obtain ⟨_, _, one, ul⟩ := rest_parts μ
  have lu : lowerPart * upper = 0 := by
    have : upper = 1 - lowerPart := eq_sub_of_add_eq one
    have sq : lowerPart * lowerPart = lowerPart := by
      have := ul; rw [‹upper = 1 - lowerPart›, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this; exact this.symm
    rw [this, Matrix.mul_sub, Matrix.mul_one, sq, sub_self]
  have uu : upper * upper = upper := by
    have : lowerPart = 1 - upper := eq_sub_of_add_eq' one
    rw [this, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at ul; exact ul.symm
  have ll : lowerPart * lowerPart = lowerPart := by
    have : upper = 1 - lowerPart := eq_sub_of_add_eq one
    rw [this, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at ul; exact ul.symm
  have z : upper * pair μ (θ x) * lowerPart = 0 := by
    have l : upper * (side * pair μ (θ x)) * lowerPart = upper * pair μ (θ x) * lowerPart := by
      rw [← Matrix.mul_assoc, side, Matrix.mul_sub, uu, ul, sub_zero]
    have r : upper * (pair μ (θ x) * side) * lowerPart = -(upper * pair μ (θ x) * lowerPart) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (pair μ (θ x)), side, Matrix.sub_mul, ul, ll, zero_sub, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_assoc]
    rw [p, r] at l
    have : (2 : ℂ) • (upper * pair μ (θ x) * lowerPart) = 0 := by rw [two_smul]; nth_rw 1 [← l]; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have g := goes_up μ (θ x)
  rw [z, conjTranspose_zero, Matrix.zero_mul] at g
  have ne : lowerPart ≠ 0 := by
    intro h
    have := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    simp [lowerPart] at this
  have := (smul_eq_zero.1 g.symm).resolve_right ne
  have : 1 - mean (θ x) ^ 2 = 0 := by exact_mod_cast this
  linarith
end

/-- **It says something**: a quarter turn on each axis moves matter, so with one such state of the links there is no bill. -/
theorem quarter : mean (fun _ => Real.pi / 2) ^ 2 ≠ 1 := by simp [mean]

/-! ## 2. The roots beside the common tick -/

/-- The roots that do not move the clock. -/
def neutral : List V := rootList.filter fun r => clockReading r = 0

/-- The inner directions: the roots at a right angle to all roots of spacetime that move the clock. -/
def inner : List V := rootList.filter fun r => clockAxisRoots.all fun s => pairing r s = 0

theorem inner_count : inner.length = 24 := by decide +kernel

/-- A root keeps the inner address if it has no part along the inner directions. -/
def keepsInner (r : V) : Bool := inner.all fun d => pairing r d = 0

/-- **Twenty-two roots do not move the clock**: twelve go `√2` hops, eight go `√3/2` of a hop, and two stay. -/
theorem neutral_counts : neutral.length = 22 ∧
    (neutral.filter fun r => (∑ i, Space.place r i ^ 2) = 8).length = 12 ∧
    (neutral.filter fun r => (∑ i, Space.place r i ^ 2) = 3).length = 8 ∧
    (neutral.filter fun r => (∑ i, Space.place r i ^ 2) = 0).length = 2 := by decide +kernel

/-- **Only the twelve keep the inner address.** -/
theorem only_twelve : ∀ r ∈ neutral, keepsInner r = true ↔ r ∈ sliceRoots := by decide +kernel

/-- The reflection in a vector of cost 4 takes the root `x` to `x − (x · d)/2 · d`. This is in the lattice only if `x · d` is even or `d/2` is in the lattice. -/
theorem not_one_act : ∀ d ∈ MixedStep.besides, (∃ x ∈ rootList, pairing x d % 2 = 1) ∧ ∃ i, d i % 2 = 1 := by decide +kernel

/-- A root at a right angle to each root that does not move the clock. -/
def apart : V := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- **No word of silent roots is a forward hop beside the tick**, however long it is. A linear count is zero on each silent root, and one or minus one on each such hop. -/
theorem no_word : apart ∈ rootList ∧ (∀ r ∈ neutral, pairing r apart = 0) ∧ ∀ d ∈ MixedStep.besides, pairing d apart = 1 ∨ pairing d apart = -1 := by decide +kernel

/-! ## 3. Two halves of space -/

/-- **The twelve keep the parity of the place.** A place counts half hops. -/
theorem parity : ∀ r ∈ sliceRoots, (∑ i, Space.place r i) % 4 = 0 := by decide +kernel

/-- A forward hop beside the tick does not. -/
theorem joins : ∀ d ∈ MixedStep.besides, (∑ i, Space.place d i) % 4 = 2 := by decide +kernel

/-! ## 4. All of spacetime, one root for each act -/

open ClockStep in
/-- The roots of spacetime: twelve silent ones, six forward and six backward, and what is at a place. -/
def spacetime : Finset Address := insert 0 ((sliceRoots ++ clockAxisRoots).map cut).toFinset

/-- **The twenty-four are roots, each with its opposite.** Six go forward and six back. -/
theorem all_roots : (sliceRoots ++ clockAxisRoots).length = 24 ∧ (∀ r ∈ sliceRoots ++ clockAxisRoots, r ∈ rootList ∧ -r ∈ sliceRoots ++ clockAxisRoots) ∧
    (clockAxisRoots.filter fun r => clockReading r = 1).length = 6 ∧ (clockAxisRoots.filter fun r => clockReading r = -1).length = 6 := by decide +kernel

open ClockStep in
/-- **They keep a bill too**, beside the common tick. The clock is not claimed: a forward root moves it by one more, and a backward one takes it back. -/
theorem spacetime_step {W : Type} [Fintype W] [DecidableEq W] {S : Address → Matrix W W ℂ} (same : ∀ d ∈ spacetime, (S d)ᴴ = S (-d)) :
    let H := ∑ d ∈ spacetime, move d (S d); let U := ticked (move (cut RestTicks.stillTick) 1) H
    H * U = U * H ∧ Uᴴ * U = 1 := by
  have r := on_addresses (c := fun _ : Address => (1 : ℂ)) (w := 1) (f := cut RestTicks.stillTick) (fun _ => by simp) (D := spacetime) (fun _ _ _ => rfl) (fun d hd => ?_) same
  · exact ⟨r.1, r.2.1⟩
  · rcases Finset.mem_insert.1 hd with rfl | h
    · simp [spacetime]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨-r, (all_roots.2.1 r hr).2, RootHop.cut_neg r⟩))

end E8Transitions.WhichHop
