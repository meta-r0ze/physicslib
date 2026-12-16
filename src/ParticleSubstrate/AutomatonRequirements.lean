import ParticleSubstrate.SubstrateSchedule
import PersistenceMechanics.Requirements

/-!
# What the aligned walk forces

Paper I §4 serializes distinguishable addresses. Applying the same test
to a list of matrix factors requires a separate address per occurrence.
A slot and a lane distinguish addresses, without asserting that factors
on different lanes can execute together.
-/
noncomputable section
namespace ParticleSubstrate.AutomatonRequirements
open PersistenceMechanics.Requirements E8Substrate.E8Values AlignedRootWalk

theorem causal_pair : Pillar.toll.requirement = .causality ∧
    Pillar.governor.requirement = .causality := ⟨rfl,rfl⟩

/-- Toll in serial slots for one ordered pass or the symmetric split.
Count the central coin once if it is a separately registered event.
This is the exact cutoff for addressability, independent of pricing. -/
theorem serial_iff (slots : ℕ) :
    (Nonempty (Fin (order.length + 1) ↪ Fin slots) ↔ 25 ≤ slots) ∧
    (Nonempty (Fin ((order ++ order.reverse).length + 1) ↪ Fin slots) ↔ 49 ≤ slots) := by
  simp [Function.Embedding.nonempty_iff_card_le,
    order_complete.1]

/-- No reassignment of lane names can shorten a strictly ordered
dependency chain. The clock projection itself must be injective. -/
theorem ordered_depth {slots : ℕ}
    (time : Fin ((order ++ order.reverse).length + 1) → Fin slots)
    (h : StrictMono time) : 49 ≤ slots :=
  (serial_iff slots).2.mp ⟨⟨time,h.injective⟩⟩

/-- Governor as a width bound, with the coin isolated between passes.
Each pass has 24 occurrences. Independent lane labels allow two per
slot in the address count. This is no commutation theorem. -/
theorem barrier_width (lanes : ℕ) :
    (∃ left right : ℕ, left + 1 + right ≤ Delta ∧
      Nonempty (Fin order.length ↪ Fin left × Fin lanes) ∧
      Nonempty (Fin order.reverse.length ↪ Fin right × Fin lanes)) ↔
      2 ≤ lanes := by
  simp only [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
    Fintype.card_prod, List.length_reverse, order_complete.1, Delta_eq]
  constructor
  · rintro ⟨l,r,h,hl,hr⟩
    by_contra! hn
    interval_cases lanes <;> simp_all; omega
  · intro h
    exact ⟨12,12,by decide,by omega,by omega⟩

/-- Within a full serial refresh, an ordered pass and a separately
registered coin leave 18 addresses. A symmetric pass exceeds it by
six. These are differences against a budget, not idle counts. -/
theorem serial_balance :
    Delta - (order.length + 1) = 18 ∧
    (order ++ order.reverse).length + 1 - Delta = 6 := by
  rw [RestSchedule.root_factor_inventory, order_complete.1, Delta_eq]
  decide

/-- Even a one-component payload is allowed by the unitary word
interface. Surjectivity by itself cannot require two walls. -/
theorem both_words {n : Type} [Fintype n] [DecidableEq n]
    (N : Root → E8Action.AlignedWalk.Hop n) (rate : Root → ℝ)
    (Q : ℝ → Matrix n n ℂ) (hq : ∀ t, Q t ∈ unitary (Matrix n n ℂ)) (t : ℝ) :
    E8Action.AlignedWalk.word N rate order t * Q t ∈ unitary (Matrix n n ℂ) ∧
    E8Action.AlignedWalk.tick N rate order Q t ∈ unitary (Matrix n n ℂ) :=
  ⟨(unitary _).mul_mem (E8Action.AlignedWalk.word_unitary _ _ _ _) (hq t),
   E8Action.AlignedWalk.tick_unitary _ _ _ _ hq t⟩

end ParticleSubstrate.AutomatonRequirements
