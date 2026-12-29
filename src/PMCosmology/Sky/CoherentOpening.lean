import E8Transitions.OwnRoute
import PersistenceMechanics.ReversibleEncoding

/-!
# Can the cheapest seed open with all six frames at once?

The seed of cost `12` has six labelled frames, and no rule without a preference picks one (`Opening.cheap_cannot`). Here all six are there at once, each with the same amplitude.

**The state is there, and space is definite.**
* `all`: the amplitude `1/√6` on each. `normal`: its weights add up to one. `kept`: no exchange of corners changes it, and no exchange of the two labels.
* `one_each`: in each of the six, each corner has exactly one tick. So the number at a corner is one and not one on average. `right_sum`: and each has the seed as its sum.
* So the state is one definite tetrahedron in space, times a state of the labels.

**What holds the six apart?** The ticks themselves do.
* `six_levels`: with one picture in space, what is kept beside it needs at least six levels. `three_labels`: the labels of three corners are enough, which are three bits. Each label is the spinor class of a carrier (`Opening.channel`). So no register has to be added. Each corner needs the cells of both spinor classes.
* `entangled`: the labels of the four corners are entangled. No amplitude for one corner times an amplitude for the others gives them.

**Can the known events make it?**
* The step in space is the same as for the seed of cost `20`: `OwnRoute.opens`, once for each class. It is a permutation of the cells, so it acts on all six at once.
* The state of the labels is another matter. `share` adds up the six amplitudes. A coherent gate made from any event that permutes the six frames (slice roots, the exchange of labels, their quarter gates in `CoherentPreparation`) changes it by a phase only (`gate_share`). A single frame has the share `1`, and the state needs `√6`.
* `cannot_reach`: **so no word of such gates takes one frame to the state.** This is about gates that stay in the six. Two other kinds are not excluded. A gate can treat the six in different ways, and that is a preference. Or a gate can go through states outside the six. The quarter gate of `cu` at one corner does, and there the sum is not the seed (`leaves_sum`).
* `Split.even_split` has the same kind of state for messages of cost `4`. It is a state there too, and no event that makes it.
* So there is one more thing to supply: a coherent opening of the seed, or a start that already is this state.

**What can be seen.**
* `space_blind`: nothing that is read from places can tell the six apart, now or after any number of ticks in which the ticks are kept.
* `cost_sees`: the cost of a difference in E8 can. It is `2` for one label and `4` for two labels. So a relation that reads E8 and not space tells them apart.
* `read_one`: if the label of one corner is read, three of the six are left. Then the symmetry is gone.

| | Seed of cost `12`, all at once | Seed of cost `20` |
| --- | --- | --- |
| Measurement | None. One would break it | None |
| Reference | None | None for the corners. The seed has one label, which is one bit |
| Kept coherence | Yes, over four corners, for as long as no label is read | No |
| Start with four channels at one site | An entangled state of six frames | One state |
| Registers at the start | Both spinor classes | One |
| Step in space | `own_step` on both classes | `own_step` on one |
| Extra operation | A coherent opening, or this state at the start | None beyond the start |
| Symmetry | All of it, with the exchange of labels | The corners. The label is not symmetric |

**Neither is chosen by the cost of its seed.** The first needs coherence and no bit. The second needs one bit and no coherence.
-/

noncomputable section
open Matrix Finset
namespace PMCosmology.CoherentOpening
open E8Transitions
open E8Substrate E8Substrate.Lattices E8Action.ClockRing TickCount TickSpeeds Space Seed Opening OwnRoute PersistenceMechanics

/-- The ticks of a labelled frame. -/
def frame (f : Half) (k : Fin 4) : V := if f.1 k then own k else own k - ClockPlane.cu

/-- **One tick at each corner**, in each of the six. -/
theorem one_each : ∀ (f : Half) (k : Fin 4), frame f k ∈ ticks ∧ place (frame f k) = corner k ∧ (univ.filter fun j => place (frame f j) = corner k).card = 1 := by decide +kernel

theorem right_sum : ∀ f : Half, ∑ k, frame f k = Release.seed := by decide +kernel

/-! ## The state -/

/-- The same amplitude on all six. -/
def all : Half → ℂ := fun _ => ((√6 : ℝ) : ℂ)⁻¹

theorem normal : ∑ f, ‖all f‖ ^ 2 = 1 := by
  simp only [all, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, sum_const, card_univ, six_halves, nsmul_eq_mul]
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Exchange the two labels at all corners. -/
def turn (f : Half) : Half := ⟨fun k => !f.1 k, by revert f; decide +kernel⟩

theorem kept : (∀ i j f, all (exchange i j f) = all f) ∧ ∀ f, all (turn f) = all f := ⟨fun _ _ _ => rfl, fun _ => rfl⟩

/-! ## The register -/

/-- **At least six levels.** -/
theorem six_levels {M : Type*} [Fintype M] (m : Half → M) (h : Function.Injective (ReversibleEncoding.encode (fun f k => place (frame f k)) m)) : 6 ≤ Fintype.card M := by
  classical
  have := ReversibleEncoding.levels_needed (fun f k => place (frame f k)) m corner (fun f => funext fun k => (one_each f k).2.1) h
  rwa [six_halves] at this

/-- **The labels of three corners hold it.** -/
theorem three_labels : ∀ f g : Half, (∀ k : Fin 3, f.1 k.castSucc = g.1 k.castSucc) → f = g := by decide +kernel

open Classical in
/-- **The labels are entangled.** -/
theorem entangled : ¬ ∃ (a : Bool → ℂ) (b : (Fin 3 → Bool) → ℂ), ∀ f : Fin 4 → Bool, (if h : (univ.filter fun k => f k = true).card = 2 then all ⟨f, h⟩ else 0) = a (f 0) * b fun k => f k.succ := by
  rintro ⟨a, b, h⟩
  have n : (((√6 : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)).ne')
  have p := h ![true, true, false, false]
  have q := h ![false, true, true, false]
  have r := h ![true, true, true, false]
  have e1 : (fun k : Fin 3 => (![true, true, true, false] : Fin 4 → Bool) k.succ) = fun k => (![false, true, true, false] : Fin 4 → Bool) k.succ := by decide
  rw [dite_eq_left (by decide)] at p q
  rw [dite_eq_right (by decide), e1] at r
  simp only [all, cons_val_zero] at p q r
  rcases mul_eq_zero.1 r.symm with z | z
  · rw [z, zero_mul] at p; exact n p
  · rw [z, mul_zero] at q; exact n q

/-! ## The gates -/

/-- The sum of the six amplitudes. -/
def share (φ : Half → ℂ) : ℂ := ∑ f, φ f

/-- A coherent gate from an event that permutes the six frames. The quarter gate has `θ = π/4`. -/
def gate (θ : ℝ) (π : Equiv.Perm Half) (φ : Half → ℂ) : Half → ℂ := fun f => Real.cos θ * φ f + Complex.I * Real.sin θ * φ (π f)

/-- **A gate changes the share by a phase.** -/
theorem gate_share (θ : ℝ) (π : Equiv.Perm Half) (φ : Half → ℂ) : share (gate θ π φ) = Complex.exp (θ * Complex.I) * share φ := by
  simp only [share, gate, sum_add_distrib, ← mul_sum, Equiv.sum_comp π φ, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

def play (w : List (ℝ × Equiv.Perm Half)) (φ : Half → ℂ) : Half → ℂ := w.foldl (fun φ g => gate g.1 g.2 φ) φ

theorem play_share (w : List (ℝ × Equiv.Perm Half)) (φ : Half → ℂ) : ‖share (play w φ)‖ = ‖share φ‖ := by
  induction w generalizing φ with
  | nil => rfl
  | cons g w ih =>
    change ‖share (play w (gate g.1 g.2 φ))‖ = _
    rw [ih, gate_share, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **No word of such gates takes one frame to all six alike**, up to a phase. -/
theorem cannot_reach (w : List (ℝ × Equiv.Perm Half)) (f : Half) {z : ℂ} (hz : ‖z‖ = 1) : play w (Pi.single f 1) ≠ fun g => z * all g := by
  intro e
  have a := play_share w (Pi.single f 1)
  rw [e] at a
  have b : share (Pi.single f 1) = 1 := by simp [share]
  have c : ‖share fun g => z * all g‖ ^ 2 = 6 := by
    rw [share, ← mul_sum, norm_mul, hz, one_mul]
    simp only [all, sum_const, card_univ, six_halves, nsmul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [a, b] at c
  norm_num at c

/-- The events that are meant: exchanges of corners and the exchange of labels. -/
theorem events_permute : (∀ i j, Function.Involutive (exchange i j)) ∧ Function.Involutive turn := ⟨fun i j f => exchange_back i j f, by unfold Function.Involutive; decide +kernel⟩

/-- **To turn the label of one corner changes the sum.** -/
theorem leaves_sum : ∀ (f : Half) (k : Fin 4), ∑ j, Function.update (frame f) k (Volume.mirror ClockPlane.cu (frame f k)) j ≠ Release.seed := by decide +kernel

/-! ## What can be seen -/

/-- **Places tell nothing**, after any number of ticks from one site. -/
theorem space_blind {A : Type*} (see : (Fin 4 → Fin 3 → ℤ) → A) (x : V) (n : ℕ) (f g : Half) : see (fun k => place (x + n • frame f k)) = see fun k => place (x + n • frame g k) := by
  congr 1; funext k
  rw [place_add, place_add, place_nsmul, place_nsmul, (one_each f k).2.1, (one_each g k).2.1]

/-- **The cost of a difference tells.** -/
theorem cost_sees : ∀ (f : Half) (i j : Fin 4), i ≠ j → pairing (frame f i - frame f j) (frame f i - frame f j) = if f.1 i = f.1 j then 2 else 4 := by decide +kernel

/-- **One label read leaves three.** -/
theorem read_one : ∀ k, ∀ b : Bool, (univ.filter fun f : Half => f.1 k = b).card = 3 := by decide +kernel

end PMCosmology.CoherentOpening
