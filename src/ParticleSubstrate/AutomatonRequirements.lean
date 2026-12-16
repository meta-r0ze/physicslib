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


theorem finite_pair : Pillar.capacity.requirement = .finiteness ∧
    Pillar.margin.requirement = .finiteness := ⟨rfl,rfl⟩

/-- A finite alphabet permits every real configuration price, even
with the same update. These requirements alone do not price a tick. -/
def finite_register {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (cost : ι → ℝ) :
    PMRequirements ι :=
  ⟨e,cost,fun _ => Set.toFinite _,e.injective,e.surjective⟩

/-- If every amplitude vector is a configuration, even a single
node contains a real line. No real price has finite sublevels there.
The argument applies equally to any continuum of distinct records. -/
theorem no_continuum {S : Type} (f : ℝ → S) (hf : Function.Injective f)
    (P : PMRequirements S) : False := by
  have hc : (Set.univ : Set S).Countable := by
    refine Set.Countable.mono ?_ (Set.countable_iUnion fun n : ℕ =>
      (P.finiteness (n : ℝ)).countable)
    intro x _
    obtain ⟨n,hn⟩ := exists_nat_gt (P.cost x)
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  let := Set.countable_univ_iff.mp hc
  exact Set.not_countable_univ (Set.countable_univ_iff.mpr hf.countable)

theorem full_node_excluded (P : PMRequirements (E8Action.ConcreteFermion.Sites → ℂ)) :
    False := by
  apply no_continuum (fun x _ => (x : ℂ)) _ P
  intro x y h
  exact Complex.ofReal_injective (congrFun h (.inl 0))

/-- Binary embedding margin at fixed address task. The basis label
and the incident direction require different widths, even locally. -/
theorem address_bits (b : ℕ) :
    (Nonempty (E8Action.ConcreteFermion.Sites ↪ (Fin b → Bool)) ↔ 3 ≤ b) ∧
    (Nonempty (Root ↪ (Fin b → Bool)) ↔ 5 ≤ b) := by
  have hr : Fintype.card Root = 24 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset Root) = order.toFinset from
      by ext x; simp [order_complete.2.2 x], List.toFinset_card_of_nodup order_complete.2.1]
    exact order_complete.1
  simp only [Function.Embedding.nonempty_iff_card_le, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, hr, E8Action.ConcreteFermion.Sites,
    Fintype.card_sum]
  by_cases h : 5 ≤ b
  · have hp : 2^5 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h
    omega
  · interval_cases b <;> decide

/-- Finite budget and lossless evolution force an exact return within
the sublevel cardinal. Apply this to a retained clock register only
when its entire forward orbit stays inside the budget. A return of
that register does not count repair attempts. -/
theorem bounded_return {S : Type} (P : PMRequirements S) (x : S) (c : ℝ)
    (hb : ∀ i : ℕ, P.cost (P.step^[i] x) ≤ c) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card {s : S // P.cost s ≤ c} ∧ P.step^[n] x = x := by
  let A := {s : S // P.cost s ≤ c}
  let _ : Fintype A := (P.finiteness c).fintype
  let f : Fin (Fintype.card A + 1) → A := fun i => ⟨_, hb i⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at hh
    omega
  have aux (i j : Fin (Fintype.card A + 1)) (h : i < j) (he : f i = f j) :
      ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card A ∧ P.step^[n] x = x := by
    rw [Nat.card_eq_fintype_card]
    refine ⟨j.val - i.val, by omega, by omega, P.conservation.iterate i.val ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (show i.val ≤ j.val from h.le)]
    exact congrArg Subtype.val he.symm
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hne⟩ := hn
  exact (lt_or_gt_of_ne hne).elim (fun h => aux i j h he) (fun h => aux j i h he.symm)


/-- On a finite node or torus, a finite codebook of amplitudes needs
only forward closure. Conservation then supplies causal coverage on
the codebook itself. No inverse-closure or pricing law is assumed. -/
def closed_register {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hu : U ∈ unitary (Matrix n n ℂ))
    (A : Finset (n → ℂ)) (closed : ∀ x ∈ A, U *ᵥ x ∈ A)
    (cost : ↥A → ℝ) : PMRequirements ↥A := by
  let step : ↥A → ↥A := fun x => ⟨_,closed x x.property⟩
  have hi : Function.Injective step := by
    intro x y h
    exact Subtype.ext ((reversible U hu).1 (congrArg Subtype.val h))
  exact finite_register (Equiv.ofBijective step ⟨hi,Finite.surjective_of_injective hi⟩) cost

/-- The retained observable follows the original walk exactly. -/
theorem closed_step {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hu : U ∈ unitary (Matrix n n ℂ))
    (A : Finset (n → ℂ)) (closed : ∀ x ∈ A, U *ᵥ x ∈ A)
    (cost : ↥A → ℝ) (x : ↥A) :
    ((closed_register U hu A closed cost).step x).val = U *ᵥ x.val := rfl

end ParticleSubstrate.AutomatonRequirements
