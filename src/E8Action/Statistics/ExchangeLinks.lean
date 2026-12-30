import E8Action.Link.LinkWorld
import Mathlib.Tactic

/-!
# Do the links hold the sign of an exchange?

A charge that hops writes its link (`LinkWorld.hop`).

* `triangle_write`, `open_path`: two charges that change places round a triangle leave a round of flow on the links. **So this is no closed exchange of the whole state.**
* `past_occupied`: to pass a full place, and to go by way of it, put the charges alike and the links not. No phase can make the two alike. So `SameOperation.past` does not hold as it stands for charges in space. The round has to be in it.
* `spokes`, `phases`: an exchange on three spokes does close, with each link gone once each way. The phases of the links then cancel. **So the law of Gauss gives no sign.**

A phase that depends on the other carrier is not shut out, and is not derived.
-/
noncomputable section
namespace E8Action.ExchangeLinks
open FieldMoves Finsupp

/-- Occupants initially at 0 and six 3. First 0 moves to six 0,
then six 3 to 0, then six 0 to six 3. -/
theorem triangle_write (s : LinkWorld.World (Fin 3 → ℤ) (Fin 6 × (Fin 3 → ℤ))) :
    let h := LinkWorld.hop start (stop six)
    h ((4,six 3),false) (h ((3,0),false) (h ((0,0),true) s)) =
      (s.1,s.2 - triangle) := by
  intro h
  have t : six 3 + six 4 = six 0 := by decide +kernel
  have f : (![1,0,-1] : Fin 3 → ℤ) = six 3 := rfl
  simp only [h, LinkWorld.hop, FieldMoves.head, FieldMoves.tail, sign,
    Bool.false_eq_true, ite_false, ite_true, start, stop, zero_add, t,
    triangle, f, single_neg, Prod.mk.injEq]
  constructor <;> abel

theorem open_path (s : LinkWorld.World (Fin 3 → ℤ) (Fin 6 × (Fin 3 → ℤ))) :
    (s.1,s.2 - triangle) ≠ s ∧
    LinkWorld.Move start (stop six) (s.1,s.2 - triangle) s := by
  constructor
  · intro e
    have z : s.2 - triangle = s.2 := congrArg Prod.snd e
    exact triangle_least.2.1 (by simpa using z)
  · have h := LinkWorld.Move.round (src := start) (tgt := stop six)
      (s := (s.1,s.2 - triangle)) triangle triangle_least.1
    simpa using h

/-- Exchange on three spokes. Each is oriented from the central vacancy
towards a leaf. One carrier waits at the third leaf while the other passes. -/
theorem spokes {V E : Type} (src tgt : E → V) (a b c : E) (s : LinkWorld.World V E) :
    let h := LinkWorld.hop src tgt
    h (b,true) (h (c,false) (h (a,true) (h (b,false) (h (c,true) (h (a,false) s))))) = s := by
  intro h
  apply Prod.ext <;>
    simp only [h, LinkWorld.hop, FieldMoves.head, FieldMoves.tail, sign,
      Bool.false_eq_true, ite_false, ite_true, single_neg] <;> abel

/-- With no sign in the transport, reciprocal phases cancel on this exchange. -/
theorem phases (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a⁻¹*c*b⁻¹*a*c⁻¹*b = 1 := by field_simp


/-- Direct hop from 0 to six 0, versus first clearing the occupied six 3
into six 0 and moving 0 into six 3. The charge result agrees. The two
link outputs differ by a triangle, so a phase cannot identify the paths. -/
theorem past_occupied (s : LinkWorld.World (Fin 3 → ℤ) (Fin 6 × (Fin 3 → ℤ))) :
    let h := LinkWorld.hop start (stop six)
    let direct := h ((0,0),true) s
    let via := h ((3,0),true) (h ((4,six 3),true) s)
    via.1 = direct.1 ∧ via.2 = direct.2 + triangle ∧ via ≠ direct := by
  intro h direct via
  have t : six 3 + six 4 = six 0 := by decide +kernel
  have f : (![1,0,-1] : Fin 3 → ℤ) = six 3 := rfl
  have a : via.1 = direct.1 := by
    simp only [via,direct,h,LinkWorld.hop,FieldMoves.head,FieldMoves.tail,
      ite_true,start,stop,zero_add,t]
    abel
  have b : via.2 = direct.2 + triangle := by
    simp only [via,direct,h,LinkWorld.hop,sign,ite_true,triangle,f,single_neg]
    abel
  refine ⟨a,b,fun eq => triangle_least.2.1 ?_⟩
  rw [eq] at b
  exact (add_left_cancel (show direct.2 + triangle = direct.2 + 0 by rw [← b,add_zero]))
end E8Action.ExchangeLinks
