import E8Action.Link.LinkWorld
import E8Action.StateIdentification
/-!
# Can one event move two charges?

`LinkWorld.Move` lists what one term of the total can do. A hop in it moves one charge and writes one link.

* `not_one`: so no one term moves charge and writes two links. **That the list has no such term is supplied.** Gauss alone lets one in.
* `effective`: within one pulse two charges do both hop, each on its link, with the amplitude `−sin² u`. This is of second order, and it is two hops.
* `invisible`: a hop there and one back on the same link leave no trace on it.
-/
noncomputable section
namespace E8Action.DoubleHop
open Matrix LinkWorld FieldMoves OnePulse Finsupp

/-- Two distinct writes with a visible change of charge cannot be one Move. -/
theorem not_one {V E : Type} (s t : E → V) {x y : World V E} (charge : y.1 ≠ x.1)
    (a b : E) (ab : a ≠ b) (ha : y.2 a ≠ x.2 a) (hb : y.2 b ≠ x.2 b) :
    ¬ Move s t x y := by
  intro h
  cases h with
  | stay => exact charge rfl
  | round => exact charge rfl
  | hop p =>
    by_cases e : p.1 = a
    · apply hb; simp [hop, e, ab]
    · apply ha; simp [hop, e]

/-- A reciprocal pair of writes on one link has no net record in World. -/
theorem invisible {V E : Type} (s t : E → V) (x : World V E) (a : E) :
    hop s t (a,false) (hop s t (a,true) x) = x := by
  apply Prod.ext <;> simp [hop, FieldMoves.head, FieldMoves.tail, FieldMoves.sign, Finsupp.single_neg]

/-- Supplied two disjoint links, with one charge at either end of each.
One link alone gives a two-state sector instead. -/
def src : Fin 2 → Fin 4 := ![0,2]
def tgt : Fin 2 → Fin 4 := ![1,3]
def start : World (Fin 4) (Fin 2) := (single 0 1 + single 2 1,0)
def scene : Fin 4 → World (Fin 4) (Fin 2) :=
  ![start,hop src tgt (0,true) start,hop src tgt (1,true) start,
     hop src tgt (1,true) (hop src tgt (0,true) start)]

theorem direct : ¬Move src tgt (scene 0) (scene 3) := by
  apply not_one src tgt _ 0 1 (by decide)
  all_goals first | (intro h; have q := congrArg (fun f : Fin 4 →₀ ℤ => f 0) h; norm_num [scene,start,hop,src,tgt,FieldMoves.head,FieldMoves.tail,Finsupp.single_apply] at q)
                  | norm_num [scene,start,hop,FieldMoves.sign,Finsupp.single_apply]

/-- Supplied equal strengths for the two hops. Move also admits unequal ones. -/
def A : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0]
def B : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]

set_option maxHeartbeats 1500000 in
theorem terms (i j : Fin 4) (h : (A+B) i j ≠ 0) : Move src tgt (scene j) (scene i) := by
  have rev (k : Fin 2) (x : World (Fin 4) (Fin 2)) :
      Move src tgt (hop src tgt (k,true) x) x := by
    have u := Move.hop (src := src) (tgt := tgt) (s := hop src tgt (k,true) x) (k,false)
    rw [invisible] at u; exact u
  have c : scene 3 = hop src tgt (0,true) (scene 2) := by
    change hop src tgt (1,true) (hop src tgt (0,true) start) = hop src tgt (0,true) (hop src tgt (1,true) start)
    apply Prod.ext <;> simp only [hop] <;> abel
  fin_cases i <;> fin_cases j <;> norm_num [A,B] at h
  · exact rev 0 start
  · exact rev 1 start
  · exact Move.hop (0,true)
  · exact rev 1 (scene 1)
  · exact Move.hop (1,true)
  · change Move src tgt (scene 3) (scene 2); rw [c]; exact rev 0 (scene 2)
  · exact Move.hop (1,true)
  · change Move src tgt (scene 2) (scene 3); rw [c]; exact Move.hop (0,true)

/-- A double transition in the exponential of single hops. -/
theorem effective (u : ℝ) :
    pulse ((u : ℂ) • (A+B)) 3 0 = -(Real.sin u : ℂ)^2 := by
  have aa : A*A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  have bb : B*B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  have c : Commute A B := by
    show A*B = B*A
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [pulse,smul_smul,show -Complex.I * (u : ℂ) = Complex.I * ((-u : ℝ) : ℂ) by simp,
    smul_add, Matrix.exp_add_of_commute _ _ ((c.smul_left _).smul_right _),
    NativeObservation.exp_involution _ aa,NativeObservation.exp_involution _ bb]
  simp [LocalUnitary.rotation,Matrix.mul_apply,Fin.sum_univ_succ,A,B,Matrix.one_apply]
  ring_nf
  simp [Complex.I_sq]
end E8Action.DoubleHop
