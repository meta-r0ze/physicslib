import E8Transitions.Split
import E8Transitions.Division
import E8Action.Execution.JointRest

/-!
# Can the two ends of a split be two nodes?

**The label of an end is no node by itself.** `ends_alike`: each half has the same cost. So the label gives no two unequal drives, and Protocol has nothing to hold together. The label just stays, in all of its ways at once.

**With two walls of its own an end is a node.** (That it stays at its site is a premise: `E8Action.Execution.JointRest`.) `dressed`: put each end in a rest mode of its site and let the labels be entangled as in the split. Then each end is held by its own hop, for each amplitude of the labels. `dressed_entangled`: and the whole is still entangled.
* So the reference need not be shared, sent or kept in common. Each site has its second wall, and the update there has the hop.
* What the two ends keep in common is the sum of the labels. `one_end_breaks`: a change of one end alone breaks it. It costs nothing while no update reads the label (`E8Action.Execution.JointRest.joint_bill`).
* This is about two occupied ends. That one occupied node becomes two is not shown (`E8Action.Execution.JointRest.no_free_division`).

**The separation on the ring is another thing** (`E8Action.SiteSeparation.ring_separates`).
* `round_trip`: on a ring of three the live cell goes through all six cells, live and record, and is back after six ticks.
* `mode_everywhere`: so a state that only turns its phase and is at one of these cells is at all six.
* `apart_no_mode`: **so the two cells that have just parted, taken alone, are in no such state.** Nothing acts on both while they are apart. They come back since the ring is closed, and not since something holds them.
* `background_is_one`: what does last there is one record on all sites.

| The two parts | Verdict |
| --- | --- |
| Live and record channel, just parted | A motion that comes back. It is no node, and no two |
| The background on all sites | One record that is spread |
| Two ends with labels only | One relation. The ends have no Protocol |
| Two ends, each on two walls of its own | Two held records, entangled or not. Two places only if something keeps each at its place |
-/

noncomputable section
namespace E8Transitions.JointEnds
open Matrix Function E8Substrate E8Substrate.E8Unique E8Substrate.Splitting E8Transitions.Split E8Action E8Action.SiteSeparation E8Action.NativeCarrierState E8Action.Execution.JointRest E8Action.Execution.RestProtocol

variable {A : Matrix (Fin 8) (Fin 8) ℤ} {x : Fin 8 → ℤ}

/-! ## The ends of a split -/

/-- **All halves cost the same**, so a label gives no unequal drives. -/
theorem ends_alike {a b : Fin 8 → ℤ} (ha : Half A x a) (hb : Half A x b) : B A a a = B A b b ∧ B A (x - a) (x - a) = B A b b :=
  ⟨ha.1.trans hb.1.symm, ha.2.trans hb.1.symm⟩

/-- **A change of one end alone breaks what the two have in common.** -/
theorem one_end_breaks {a a' b : Fin 8 → ℤ} (sum : a + b = x) (ne : a' ≠ a) : a' + b ≠ x := fun e => ne (add_right_cancel (e.trans sum.symm))

/-- Two ends, each at rest on the walls of its site, with the labels of the split. -/
def ends (d : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) (q : (Fin 8 → ℤ) → (Fin 8 → ℤ) → ℂ) (p r : ConcreteFermion.Sites × (Fin 8 → ℤ)) : ℂ := joint d c p.1 r.1 * q p.2 r.2

/-- **Each end is held by the hop of its own site**, for each amplitude `q` of the labels. -/
theorem dressed (d : ℝ) (c : Matrix (Fin 2) (Fin 2) ℂ) (q : (Fin 8 → ℤ) → (Fin 8 → ℤ) → ℂ) (p r : ConcreteFermion.Sites × (Fin 8 → ℤ)) :
    ∑ s, ReferenceDetuning.Hw d 0 p.1 s * ends d c q (s, p.2) r = restEnergy d * ends d c q p r ∧
    ∑ s, ReferenceDetuning.Hw d 0 r.1 s * ends d c q p (s, r.2) = restEnergy d * ends d c q p r := by
  constructor
  · have := congrFun (congrFun (both_held d c).1 p.1) r.1
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [ends, ← mul_assoc, ← Finset.sum_mul, this]
  · have := congrFun (congrFun (both_held d c).2 r.1) p.1
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [transpose_apply] at this
    simp only [ends, ← mul_assoc, ← Finset.sum_mul, this]

/-- **And the two are entangled**, if the split is free and all its ways are alike. -/
theorem dressed_entangled (h : E8Unique.Hyp A) (hx : B A x x = 4) {ψ : (Fin 8 → ℤ) → ℂ} (fair : Fair A x ψ) (some_ : ∃ a, Half A x a ∧ ψ a ≠ 0)
    (d : ℝ) {c : Matrix (Fin 2) (Fin 2) ℂ} (hc : joint d c ≠ 0) :
    ¬∃ u v : ConcreteFermion.Sites × (Fin 8 → ℤ) → ℂ, ∀ p r, ends d c (Split.pair A x ψ) p r = u p * v r := by
  rintro ⟨u, v, e⟩
  obtain ⟨s, t, hst⟩ : ∃ s t, joint d c s t ≠ 0 := by
    by_contra no; push Not at no
    exact hc (by ext s t; exact no s t)
  refine split_entangled h hx fair some_ ⟨fun a => u (s, a) / joint d c s t, fun b => v (t, b), fun a b => ?_⟩
  have := e (s, a) (t, b)
  simp only [ends] at this
  rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ hst]

/-! ## The ring -/

/-- The live cell of the first line at `y`. -/
def live (y : Fin 3) : Fin 3 × C := (y, ActualRootRepair.label (.inl 0))

/-- The record cell of the first line at `y`. -/
def rec_ (y : Fin 3) : Fin 3 × C := (y, ActualRootRepair.label (.inr 0))

/-- **Six cells in turn.** The coupling site is `o`. -/
theorem round_trip (o : Fin 3) : (∀ y, goes o (finRotate 3) (live y) = if y = o + 2 then rec_ o else live (y + 1)) ∧ ∀ y, goes o (finRotate 3) (rec_ y) = if y = o + 1 then live o else rec_ (y + 2) := by
  have a : ∀ o y : Fin 3, finRotate 3 y = y + 1 ∧ (finRotate 3)⁻¹ y = y + 2 ∧ (y + 1 = o ↔ y = o + 2) ∧ (y + 2 = o ↔ y = o + 1) := by decide +kernel
  constructor <;> intro y
  · rw [live, live_goes, (a o y).1]
    by_cases k : y + 1 = o
    · rw [ite_eq_left k, ite_eq_left ((a o y).2.2.1.1 k), k]; rfl
    · rw [ite_eq_right k, ite_eq_right fun z => k ((a o y).2.2.1.2 z)]; rfl
  · rw [rec_, record_goes, (a o y).2.1]
    by_cases k : y + 2 = o
    · rw [ite_eq_left k, ite_eq_left ((a o y).2.2.2.1 k), k]; rfl
    · rw [ite_eq_right k, ite_eq_right fun z => k ((a o y).2.2.2.2 z)]; rfl

/-- **A state that only turns its phase is at all six cells or at none.** -/
theorem mode_everywhere {o : Fin 3} {z : ℂ} {ψ : Fin 3 × C → ℂ} (h : Division.Mode o (finRotate 3) z ψ) {y : Fin 3} (at_ : ψ (live y) ≠ 0 ∨ ψ (rec_ y) ≠ 0) :
    ∀ w, ψ (live w) ≠ 0 ∧ ψ (rec_ w) ≠ 0 := by
  have next (p) (hp : ψ p ≠ 0) : ψ (goes o (finRotate 3) p) ≠ 0 := fun e => hp (by rw [Division.mode_step h, e, mul_zero])
  have L (y) (hy : ψ (live y) ≠ 0) : if y = o + 2 then ψ (rec_ o) ≠ 0 else ψ (live (y + 1)) ≠ 0 := by
    have := next _ hy; rw [(round_trip o).1] at this; split_ifs with k <;> simpa [k] using this
  have R (y) (hy : ψ (rec_ y) ≠ 0) : if y = o + 1 then ψ (live o) ≠ 0 else ψ (rec_ (y + 2)) ≠ 0 := by
    have := next _ hy; rw [(round_trip o).2] at this; split_ifs with k <;> simpa [k] using this
  generalize hf : (fun w => ψ (live w) ≠ 0) = f at *
  generalize hg : (fun w => ψ (rec_ w) ≠ 0) = g at *
  have f' (w) : (ψ (live w) ≠ 0) = f w := congrFun hf w
  have g' (w) : (ψ (rec_ w) ≠ 0) = g w := congrFun hg w
  simp only [f', g'] at *
  fin_cases o <;> fin_cases y <;> intro w <;> fin_cases w <;>
    (have l0 := L 0; have l1 := L 1; have l2 := L 2; have r0 := R 0; have r1 := R 1; have r2 := R 2
     simp at l0 l1 l2 r0 r1 r2 at_ ⊢
     tauto)

/-- **The two cells that have just parted are in no such state**, taken alone. -/
theorem apart_no_mode {o : Fin 3} {z : ℂ} {ψ : Fin 3 × C → ℂ} (h : Division.Mode o (finRotate 3) z ψ) (y w : Fin 3) (only : ∀ p, p ≠ live y → p ≠ rec_ w → ψ p = 0) :
    ψ (live y) = 0 ∧ ψ (rec_ w) = 0 := by
  have k : ActualRootRepair.label (.inl 0) ≠ ActualRootRepair.label (.inr 0) := by decide +kernel
  have ne : ∀ y : Fin 3, y + 1 ≠ y := by decide +kernel
  have away : ψ (live (y + 1)) = 0 := only _ (fun e => ne y (congrArg Prod.fst e)) fun e => k (congrArg Prod.snd e)
  by_contra no
  have : ψ (live y) ≠ 0 ∨ ψ (rec_ w) ≠ 0 := by tauto
  rcases this with s | s
  · exact (mode_everywhere h (.inl s) (y + 1)).1 away
  · exact (mode_everywhere h (.inr s) (y + 1)).1 away

/-- **What lasts on the ring is one state on all sites**, with the rate zero. -/
theorem background_is_one (o : Fin 3) : ∃ ψ : Fin 3 × C → ℂ, Division.Mode o (finRotate 3) 1 ψ ∧ ∀ y, ∃ c, ψ (y, c) ≠ 0 := Division.both_have_one o _

end E8Transitions.JointEnds
