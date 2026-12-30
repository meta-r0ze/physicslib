import E8Action.CarrierStatistics
import E8Action.Machine.CarrierRootGate
import Mathlib.Tactic

/-!
# In one bank the root turns settle the sign

A bank has eight slots, so 28 pairs. A quarter turn of a root (`CarrierRootGate`) in one of twelve frames brings together each pair that is not opposite (`cover`, 24 pairs). No root brings a slot to its opposite (4 pairs).

`bank_sign`: **if one content for each slot survives these turns, made on each of the two carriers alike, the exchange is `−1`**, also for the opposite pairs. For all three classes of carriers. For the opposite pairs let `S(a)` be the sum of the two orders. The turns give `S(a) + S(b) = 0` for each two that are not opposite, and three of these leave only zero.

**Premise.** That a turn acts on each of the two alike and by itself. See `SameOperation`.
-/
noncomputable section
namespace E8Action.RootMeet
open Matrix CarrierStatistics CarrierEvents CarrierWeyl CarrierParity CoherentPreparation

/-- Simple reflections in different root frames. -/
def frames : List (List (Fin 4) × Fin 4) :=
  [([],0),([],1),([],2),([],3),([0],1),([1],2),([1],3),([0,1],2),
   ([0,1],3),([2,1],3),([0,2,1],3),([1,0,2,1],3)]

def turn (c : Fin 3) (t : List (Fin 4) × Fin 4) : Equiv.Perm (Carrier c) :=
  let e := (t.1.map (simple c)).prod
  e * simple c t.2 * e⁻¹

set_option maxHeartbeats 2500000 in
theorem cover : ∀ (c : Fin 3) (a b : Carrier c), a ≠ b → antipode c a ≠ b →
    frames.any (fun t => decide (turn c t a = b)) = true := by
  decide +kernel

theorem anti : ∀ (c : Fin 3) (a : Carrier c), antipode c (antipode c a) = a := by
  decide +kernel

theorem commute : ∀ (c : Fin 3) (j : Fin 4) (a : Carrier c),
    simple c j (antipode c a) = antipode c (simple c j a) := by decide +kernel

theorem neighbours : ∀ (c : Fin 3) (a : Carrier c), ∃ b d : Carrier c,
    a ≠ b ∧ antipode c a ≠ b ∧ a ≠ d ∧ antipode c a ≠ d ∧ b ≠ d ∧ antipode c b ≠ d := by
  intro c a
  have pick (x y z w : Carrier c) : ∃ d, x ≠ d ∧ y ≠ d ∧ z ≠ d ∧ w ≠ d := by
    have h : ({x,y,z,w} : Finset _).card < (Finset.univ : Finset (Carrier c)).card := by
      rw [Finset.card_univ, carrier_card]
      have a := Finset.card_insert_le x {y,z,w}
      have b := Finset.card_insert_le y {z,w}
      have t := Finset.card_insert_le z {w}
      rw [Finset.card_singleton] at t
      omega
    obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨d, by simpa [eq_comm, and_assoc] using hd⟩
  obtain ⟨b,u,v,_⟩ := pick a (antipode c a) a a
  obtain ⟨d,h⟩ := pick a (antipode c a) b (antipode c b)
  exact ⟨b,d,u,v,h⟩

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The two independent quarter turns, with the common factor removed. -/
theorem row (e : Equiv.Perm X) (Ψ : X → X → ℂ) (a b : X) :
    together (quarterGate (e.permMatrix ℂ)) Ψ a b =
      ((1 / Real.sqrt 2 : ℝ) : ℂ)^2 *
      (Ψ a b - Ψ (e a) (e b) + Complex.I * (Ψ (e a) b + Ψ a (e b))) := by
  simp only [together, quarterGate, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem frame_gate (c : Fin 3) (t : List (Fin 4) × Fin 4) :
    let e := (t.1.map (simple c)).prod
    quarterGate ((turn c t).permMatrix ℂ) =
      (e⁻¹).permMatrix ℂ * quarterGate ((simple c t.2).permMatrix ℂ) * e.permMatrix ℂ := by
  intro e
  change quarterGate ((e * simple c t.2 * e⁻¹).permMatrix ℂ) = _
  simp [quarterGate, mul_add, add_mul, ← Matrix.permMatrix_mul, mul_assoc]

theorem turns_opp (c : Fin 3) (t : List (Fin 4) × Fin 4) (a : Carrier c) :
    turn c t (antipode c a) = antipode c (turn c t a) := by
  have f (L : List (Fin 4)) (x : Carrier c) :
      (L.map (simple c)).prod (antipode c x) = antipode c ((L.map (simple c)).prod x) := by
    induction L with
    | nil => rfl
    | cons j l ih => simp only [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih,commute]
  let e := (t.1.map (simple c)).prod
  have h : e⁻¹ (antipode c a) = antipode c (e⁻¹ a) := by
    apply e.injective
    rw [show e (antipode c (e⁻¹ a)) = antipode c (e (e⁻¹ a)) from f _ _]
    simp
  change e (simple c t.2 (e⁻¹ (antipode c a))) = _
  rw [h,commute,show e (antipode c _) = _ from f _ _]
  rfl

/-- A bank with a common independent lift of the root quarter turns.
The hypotheses concern only operation and exclusion, with no exchange law. -/
theorem bank_sign (c : Fin 3) (P : (Carrier c → Carrier c → ℂ) → Prop)
    (exclude : ∀ ψ, P ψ → ∀ a, ψ a a = 0)
    (lift : ∀ ψ, P ψ → ∀ t ∈ frames,
      P (together (quarterGate ((turn c t).permMatrix ℂ)) ψ))
    (ψ) (ok : P ψ) : swap ψ = (-1 : ℂ) • ψ := by
  have scalar : ((1 / Real.sqrt 2 : ℝ) : ℂ)^2 ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  have edge (φ) (valid : P φ) (a b : Carrier c) (ab : a ≠ b) (opp : antipode c a ≠ b) :
      φ b a + φ a b = 0 := by
    obtain ⟨t,mem,eq⟩ := List.any_eq_true.mp (cover c a b ab opp)
    have e := exclude _ (lift φ valid t mem) a
    rw [row, of_decide_eq_true eq, exclude φ valid a, exclude φ valid b,
      sub_self, zero_add] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left scalar)).resolve_left Complex.I_ne_zero
  let S := fun a => ψ a (antipode c a) + ψ (antipode c a) a
  have pair (a b : Carrier c) (ab : a ≠ b) (opp : antipode c a ≠ b) :
      S a + S b = 0 := by
    obtain ⟨t,mem,eq⟩ := List.any_eq_true.mp (cover c a b ab opp)
    have inv : turn c t b = a := by
      rw [← of_decide_eq_true eq]
      change (turn c t * turn c t) a = a
      have h : turn c t * turn c t = 1 := by
        unfold turn
        dsimp
        simp only [mul_assoc, inv_mul_cancel_left, ← mul_assoc (simple c t.2), CarrierRootGate.simple_sq, one_mul, mul_inv_cancel]
      rw [h]; rfl
    have d : a ≠ antipode c b := fun x => opp (by rw [x,anti])
    have n := (antipode c).injective.ne ab
    have e := edge _ (lift ψ ok t mem) a (antipode c b) d n
    rw [row,row,turns_opp,inv,of_decide_eq_true eq] at e
    have p := edge ψ ok a (antipode c b) d n
    have q := edge ψ ok b (antipode c a) (Ne.symm opp) n.symm
    rw [← mul_add] at e
    have z := (mul_eq_zero.mp e).resolve_left scalar
    apply mul_left_cancel₀ Complex.I_ne_zero
    dsimp [S]
    linear_combination z - p + q
  funext a b
  change ψ b a = -1 * ψ a b
  by_cases h : a = b
  · subst b; simp [exclude ψ ok]
  by_cases k : antipode c a = b
  · subst b
    obtain ⟨i,j,ai,ni,aj,nj,ij,nij⟩ := neighbours c a
    have z : S a = 0 := by
      linear_combination (pair a i ai ni + pair a j aj nj - pair i j ij nij) / 2
    dsimp [S] at z
    linear_combination z
  linear_combination edge ψ ok a b h k

end E8Action.RootMeet
