import ParticleSubstrate.SpinRootFamily
import PersistenceMechanics.ReversibleEncoding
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


theorem conservation_pair : Pillar.map.requirement = .conservation ∧
    Pillar.protocol.requirement = .conservation := ⟨rfl,rfl⟩

/-- Three orbit tags are necessary and rootKind attains this minimum
(same_orbit_iff). They do not recover individual roots. -/
theorem map_bound {A : Type} [Fintype A] (tag : Root → A)
    (h : ∀ r s, tag r = tag s → rootKind r = rootKind s) :
    3 ≤ Fintype.card A := by
  have hi : Function.Injective (fun i => tag (seed i)) := by
    intro i j hij
    simpa only [SpinRootFamily.seed_kind] using h _ _ hij
  simpa using Fintype.card_le_of_injective _ hi

/-- Sharp extra alphabet for retaining direction alongside the orbit.
Index within each fibre, reusing indices across different fibres. -/
theorem direction_iff (m : ℕ) :
    (∃ tag : Root → Fin m, Function.Injective
      (PersistenceMechanics.ReversibleEncoding.encode rootKind tag)) ↔ 12 ≤ m := by
  constructor
  · rintro ⟨tag,h⟩
    have hb := PersistenceMechanics.ReversibleEncoding.fiber_card_le rootKind tag h 2
    rw [root_kind_counts, Fintype.card_fin] at hb
    exact hb
  · intro hm
    let S := fun i : Fin 3 => Finset.univ.filter fun r : Root => rootKind r = i
    have he : ∀ i, Nonempty (↥(S i) ↪ Fin m) := by
      intro i
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe]
      unfold S
      rw [root_kind_counts]
      fin_cases i <;> norm_num <;> omega
    let e := fun i => Classical.choice (he i)
    refine ⟨fun r => e (rootKind r) ⟨r,by simp [S]⟩, ?_⟩
    intro r s h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have eq (x : Root) (i : Fin 3) (hx : rootKind x = i) :
        e (rootKind x) ⟨x,by simp [S]⟩ = e i ⟨x,by simp [S,hx]⟩ := by
      subst i
      rfl
    change rootKind r = rootKind s at a
    dsimp only at b
    rw [eq r _ a] at b
    exact congrArg Subtype.val ((e _).injective b)

open Matrix

/-- Conservation and causal coverage on amplitudes, before imposing
any finite encoding. The adjoint works in both directions. -/
theorem reversible {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (h : U ∈ unitary (Matrix n n ℂ)) :
    Function.Bijective (fun x => U *ᵥ x) := by
  have hl : Function.LeftInverse (fun x => Uᴴ *ᵥ x) (fun x => U *ᵥ x) := by
    intro x
    dsimp
    rw [mulVec_mulVec, show Uᴴ * U = 1 from h.1, one_mulVec]
  have hr : Function.RightInverse (fun x => Uᴴ *ᵥ x) (fun x => U *ᵥ x) := by
    intro x
    dsimp
    rw [mulVec_mulVec, show U * Uᴴ = 1 from h.2, one_mulVec]
  exact ⟨hl.injective,hr.surjective⟩

theorem protocol (F : SpinRootFamily.Family) (q : ℕ) [NeZero q] (hq : 2 ∣ q)
    (rate : Root → ℝ) (coin : ℝ → SpinRootFamily.Mat)
    (hc : ∀ t, coin t ∈ unitary SpinRootFamily.Mat) (t : ℝ) :
    let U := SpinRootFamily.walk F q rate coin t
    Function.Bijective (fun x => U *ᵥ x) ∧
      ∀ k : E8Substrate.Glue, projector q hq k * U = U * projector q hq k :=
  ⟨reversible _ (SpinRootFamily.walk_unitary F q rate coin hc t),
    walk_preserves_generation q hq F.link F.nilpotent F.support_projector rate coin t⟩

end ParticleSubstrate.AutomatonRequirements
