import E8Action.Machine.SiteSeparation
import Mathlib.Tactic

/-!
# From one site to a ring of sites

`propagate`: what holds for each pair of slots at one site holds for each pair on the ring of the reference walk. One carrier goes and the other waits. This asks that root words can be put between the ticks, and that the walk comes by the site where it turns. For the vector carriers. For the other two classes it is open.
-/
noncomputable section
namespace E8Action.MeetingSites
open CarrierEvents CarrierWeyl CarrierParity SiteSeparation
open ActualRootRepair (label)
abbrev V := Carrier 0

/-- The three unsigned swaps suffice for ordered pairs of axes. -/
def words : List (List (Fin 4)) :=
  [[],[0],[1],[2],[0,1],[0,2],[1,0],[0,1,0],[1,0,2],[2,1,0],[0,2,1,0],[1,2,1,0]]
def image (w : List (Fin 4)) (v : V) : V := w.foldl (fun a j => simple 0 j a) v

def different (a b : V) := a ≠ b ∧ antipode 0 a ≠ b
instance (a b : V) : Decidable (different a b) := by unfold different; infer_instance

set_option maxHeartbeats 2500000 in
theorem place : ∀ a b : V, words.any (fun w =>
    let x := image w a
    let y := image w b
    decide ((∃ i, x = label (.inl i)) ∧
      if different a b then (∀ j, label j ≠ y) else (∃ i, y = label (.inl i)))) = true := by
  decide +kernel

theorem spare : ∀ (i) (a : V), (∀ j, label j ≠ a) →
    different (label (.inl i)) a ∧ different (label (.inr i)) a := by
  unfold different
  decide +kernel

theorem changed : ∀ i j, different (label (.inl i)) (label (.inr j)) ∧
    different (label (.inr i)) (label (.inl j)) := by unfold different; decide +kernel

variable {X : Type} [DecidableEq X]

/-- Any pair property tested at one site propagates back through the native
program if it propagates back through each individual root and tick.
This requires the freedom to interleave them. -/
theorem propagate (o : X) (e : Equiv.Perm X)
    (R : X × V → X × V → Prop)
    (localTest : ∀ x a b, R (x,a) (x,b))
    (root : ∀ x y a b j, R (x,simple 0 j a) (y,simple 0 j b) → R (x,a) (y,b))
    (tick : ∀ p q, R (goes o e p) (goes o e q) → R p q)
    (x y : X) (reachable : ∃ n : ℕ, e^[n] x = y)
    (visit : ∃ n : ℕ, e^[n] (e x) = o) (a b : V) : R (x,a) (y,b) := by
  have back (x y : X) (w : List (Fin 4)) (a b : V) :
      R (x,image w a) (y,image w b) → R (x,a) (y,b) := by
    induction w generalizing a b with
    | nil => exact id
    | cons j l ih => exact fun h => root _ _ _ _ j (ih _ _ h)
  have apart (n : ℕ) (x y : X) (h : e^[n] x = y) (a b : V) (d : different a b) :
      R (x,a) (y,b) := by
    induction n generalizing x a b with
    | zero => exact (show x = y from h) ▸ localTest x a b
    | succ n ih =>
      obtain ⟨w,mem,hw⟩ := List.any_eq_true.mp (place a b)
      obtain ⟨⟨i,u⟩,v⟩ := of_decide_eq_true hw
      rw [ite_eq_left d] at v
      apply back x y w
      rw [u]
      apply tick
      rw [live_goes, idle_stays o e y _ (fun ⟨j,t⟩ => v j t)]
      rw [Function.iterate_succ_apply] at h
      split
      · exact ih _ h _ _ (spare i _ v).2
      · exact ih _ h _ _ (spare i _ v).1
  obtain ⟨n,hn⟩ := visit
  induction n generalizing x y a b
  all_goals
    obtain ⟨l,hl⟩ := reachable
    by_cases s : x = y
    · rw [← s]; exact localTest _ _ _
    by_cases d : different a b
    · exact apart l x y hl a b d
    obtain ⟨w,mem,hw⟩ := List.any_eq_true.mp (place a b)
    obtain ⟨⟨i,u⟩,v⟩ := of_decide_eq_true hw
    rw [ite_eq_right d] at v
    obtain ⟨j,v⟩ := v
    apply back x y w
    rw [u,v]
    apply tick
    rw [live_goes,live_goes]
    have r : e^[l] (e x) = e y := by rw [← hl, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have ne := e.injective.ne s
    by_cases tx : e x = o
    · rw [ite_eq_left tx,ite_eq_right (show e y ≠ o by exact fun h => ne (tx.trans h.symm))]
      exact apart l _ _ r _ _ (changed i j).2
    rw [ite_eq_right tx]
    by_cases ty : e y = o
    · rw [ite_eq_left ty]; exact apart l _ _ r _ _ (changed i j).1
    rw [ite_eq_right ty]
  · exact (tx hn).elim
  · rename_i n ih
    rw [Function.iterate_succ_apply] at hn
    exact ih _ _ ⟨l,r⟩ _ _ hn
end E8Action.MeetingSites
