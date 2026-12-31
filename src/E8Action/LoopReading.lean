import E8Action.GaugePriceScale
import E8Action.FlatPersistence
import PersistenceMechanics.TickRegistration

/-!
# How often is a triangle read in a tick? Once

`LatticeGibbs.action` has each triangle six times: three places to start, and two ways round. Are these six events?

**1. The start can not be read** (`start_unread`). The colour frame at a place is no fact that a record can use. So a reading must be the same in each frame. To start at the next place is a change of the frame (`rotate`). **So no reading tells the three starts apart.** A probe that is kept fixed in one frame can tell them apart (`local_probe`), but this reads the frame.

**2. The way round is which route is called the first** (`flag_is_comparison`, `reverse`). To read a triangle is to compare two routes with the same ends, the straight link and the other two. The flag is the size of the difference, and the size does not see which one is taken from the other. If the triangle goes over a tick, the ends are given by the order in time.

**3. So it is one event** (`one_event`). Events are counted by what they are and where they land (`PersistenceMechanics.TickRegistration`). If what they are has to be a reading, the six have one name. **The weight of a triangle is then `1/2`** (`GaugePriceScale.survival_once`), and `g² = 2` for the links of the action.

**Premises.**
* What tells two events apart has to be a reading that does not depend on the frame. This is Closure for the frame of a colour (PM-1).
* The link back is the inverse of the link (`E8Action.ReciprocalLinks`). `LatticeGibbs.action` also takes links that are not, and there the six terms can differ.
* That the way round is not an event of its own. It is a reading of its own if the phase is read and not the flag: `Im tr` changes its sign.

**4. The weight and the pulse** (`diagonal_no_pulse`). A weight for each configuration is no `exp(−H)` if `H` moves between bills that differ. The weight of the action is one for a step from a configuration to the next. `E8Action.Reconstruction` goes from there to `exp(−i H t)`.
-/

noncomputable section
namespace E8Action.LoopReading
open Matrix CommonResponse GaugePriceScale

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℂ

/-- Reversing a reciprocal loop preserves even a single probe's flag. -/
theorem reverse (U : Mat ι) (h : U ∈ unitary (Mat ι)) (v : ι → ℂ) : stateFlag Uᴴ v = stateFlag U v := by
  have a : U * Uᴴ = 1 := h.2
  rw [stateFlag, ← LinkExpansion.unitary_nsq' U h.1, mulVec_sub, mulVec_mulVec, a, one_mulVec]
  rw [← neg_sub, stateFlag]
  simp [nsq]
  ring

/-- The ordered product at the next start is a change of the frame. -/
theorem rotate (A B C : Mat ι) (h : A ∈ unitary (Mat ι)) : B * C * A = Aᴴ * (A * B * C) * A := by
  have a : Aᴴ * A = 1 := h.1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.one_mul]

/-- **No reading sees the start.** `f` is any reading that is the same in each frame. -/
theorem start_unread {X : Type*} (f : Mat ι → X) (free : ∀ V ∈ unitary (Mat ι), ∀ U, f (Vᴴ * U * V) = f U) (A B C : Mat ι)
    (ha : A ∈ unitary (Mat ι)) (hb : B ∈ unitary (Mat ι)) : f (B * C * A) = f (A * B * C) ∧ f (C * A * B) = f (A * B * C) := by
  have one : f (B * C * A) = f (A * B * C) := by rw [rotate A B C ha, free A ha]
  exact ⟨one, by rw [rotate B C A hb, free B hb, one]⟩

/-- The reading of the bill is such a reading, and it does not see the way round. -/
theorem bill_free (V U : Mat ι) (hv : V ∈ unitary (Mat ι)) :
    (trace (1 - Vᴴ * U * V)).re = (trace (1 - U)).re ∧ (trace (1 - Uᴴ)).re = (trace (1 - U)).re := by
  have a : V * Vᴴ = 1 := hv.2
  constructor
  · rw [trace_sub, trace_sub, trace_mul_comm, ← Matrix.mul_assoc, a, Matrix.one_mul]
  · rw [trace_sub, trace_sub, trace_conjTranspose]; simp

/-- **A flag compares two routes**: the probe by `A` after `B`, and by the straight link `C`. The size does not see which one is the first. -/
theorem flag_is_comparison (A B C : Mat ι) (hc : C ∈ unitary (Mat ι)) (v : ι → ℂ) :
    stateFlag (Cᴴ * (A * B)) v = nsq (C *ᵥ v - (A * B) *ᵥ v) / 4 ∧ nsq (C *ᵥ v - (A * B) *ᵥ v) = nsq ((A * B) *ᵥ v - C *ᵥ v) := by
  have a : C * Cᴴ = 1 := hc.2
  constructor
  · rw [stateFlag, ← LinkExpansion.unitary_nsq' C hc.1, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, a, Matrix.one_mul]
  · rw [← neg_sub]; simp only [nsq, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- A probe that is fixed in one frame reads the frame. -/
theorem local_probe :
    let U : Mat (Fin 3) := !![1,0,0;0,-1,0;0,0,-1]
    let V : Mat (Fin 3) := !![0,1,0;0,0,1;1,0,0]
    let v := Pi.single (0 : Fin 3) (1 : ℂ)
    U ∈ unitary (Mat (Fin 3)) ∧ V ∈ unitary (Mat (Fin 3)) ∧ U.det = 1 ∧ V.det = 1 ∧ stateFlag U v = 0 ∧ stateFlag (V*U*Vᴴ) v = 1 := by
  intro U V v
  have u : U ∈ unitary (Mat (Fin 3)) := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [U,star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  have w : V ∈ unitary (Mat (Fin 3)) := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [V,star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  refine ⟨u,w,?_,?_,?_,?_⟩ <;>
    norm_num [U,V,v,det_fin_three,stateFlag,nsq,dotProduct,mulVec,vecMul,Matrix.mul_apply,
      Pi.single_apply,Fin.sum_univ_three]

/-! ## The count -/

open PersistenceMechanics TickRegistration

/-- A start, and a way round. -/
abbrev View := Fin 3 × Bool

/-- The loop that a view goes round. -/
def loop (A B C : Mat ι) : View → Mat ι
  | (0, false) => A * B * C
  | (1, false) => B * C * A
  | (2, false) => C * A * B
  | (0, true) => (A * B * C)ᴴ
  | (1, true) => (B * C * A)ᴴ
  | (2, true) => (C * A * B)ᴴ

/-- A flagged probe in each of the six views, with one landing. `key` says what the event is. -/
def word {T : Type} (key : View → T) : List (Step T Bool) :=
  [(key (0,false),true),(key (0,true),true),(key (1,false),true),(key (1,true),true),(key (2,false),true),(key (2,true),true)]

/-- If all six have names of their own there are six events, with names by the start three, and with one name one. -/
theorem counts : (registered false (word (fun _ => ()))).card = 1 ∧ (registered false (word Prod.fst)).card = 3 ∧ (registered false (word id)).card = 6 := by
  decide +kernel

/-- **One event.** What an event is has to be a reading of its loop: the same in each frame, and for both ways round. -/
theorem one_event {T : Type} [DecidableEq T] (f : Mat ι → T) (free : ∀ V ∈ unitary (Mat ι), ∀ U, f (Vᴴ * U * V) = f U) (ways : ∀ U, f Uᴴ = f U)
    (A B C : Mat ι) (ha : A ∈ unitary (Mat ι)) (hb : B ∈ unitary (Mat ι)) :
    (registered false (word fun x => f (loop A B C x))).card = 1 := by
  obtain ⟨p, q⟩ := start_unread f free A B C ha hb
  have same : (fun x : View => f (loop A B C x)) = fun _ => f (A * B * C) := by
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> first | rfl | exact p | exact q | exact ways _ | exact (ways _).trans p | exact (ways _).trans q
  rw [same]
  simp [word, registered, Finset.filter_singleton]

/-! ## The weight and the pulse -/

/-- **A weight for each configuration is no `exp(−H)`** if `H` moves between two bills that differ. -/
theorem diagonal_no_pulse (H : Mat ι) (S : ι → ℝ) (i j : ι) (move : H i j ≠ 0) (different : S i ≠ S j) :
    diagonal (fun k => (Real.exp (-S k) : ℂ)) ≠ NormedSpace.exp (-H) := by
  intro h
  have c : Commute H (NormedSpace.exp (-H)) := (Commute.refl H).neg_right.exp_right
  rw [← h] at c
  have e := congrFun (congrFun c.eq i) j
  rw [mul_diagonal, diagonal_mul, mul_comm] at e
  have a := mul_right_cancel₀ move e
  exact different (neg_injective (Real.exp_injective (Complex.ofReal_injective a.symm)))

end E8Action.LoopReading
