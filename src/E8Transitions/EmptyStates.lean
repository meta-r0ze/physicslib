import E8Action.Machine.NativeReferenceBackground
import E8Substrate.ScheduleReconstruction

/-!
# How many states an empty site has

`PersistenceMechanics.Room.one_more_site`: empty space favours a new site only if an empty site has more than one state. Here are the
parts of an empty site in the E8 machine, one at a time.

**The reference.** `reference_shared`: in a connected region the still states of the moving carriers hold one shared value.
Their number does not depend on the number of sites. So the reference gives a new site no state of its own.

**The idle carriers.** The reference update moves four of the eight carriers of a site, on two of the four axes. It leaves the
other four as they are.
* `still_count`: so the still states number `|A|^(2 + 4n)` on `n` sites. `one_more`: each further site has `|A|⁴` more.
* `idle_unread`: what they hold never changes what the moving carriers do. This update cannot read them.
That they stand still is how the protocol is written (`NativeCarrierProtocol.lookup`). It is not derived.

**The clock.** Its reading is a function of the address (`E8Action.ClockRing.clockReading`), so a site has no clock state of its own.

**The refresh.** `gap_words`: 32 services and 11 idle slots can be placed in `C(32,11) = 129024480` ways, counted from a service.
`gap_word_read`: the substrate can read which one it is. Closure asks for that. No update law for this pattern is known, and it is
not known whether sites share it (TODO).
-/

namespace E8Transitions.EmptyStates
open E8Action E8Action.NativeCarrierState E8Action.NativeReferenceBackground Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Type*}

/-- The carriers that the reference update leaves alone. -/
abbrev Idle := {c : C // c ∉ Set.range ActualRootRepair.label}

/-- Four of eight. -/
theorem idle_card : Nat.card Idle = 4 := by
  classical
  have h : Fintype.card {c : C // c ∈ Set.range ActualRootRepair.label} = 4 := by
    rw [show Fintype.card {c : C // c ∈ Set.range ActualRootRepair.label} = Fintype.card (Set.range ActualRootRepair.label) from
      Fintype.card_congr (Equiv.refl _), Set.card_range_of_injective ActualRootRepair.label_injective]
    simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h, CarrierEvents.carrier_card]

/-- **The reference is shared.** Two still states of a connected region that agree on the moving carriers of one site agree on the
moving carriers of every site. -/
theorem reference_shared (o : X) (e : Equiv.Perm X) (hc : Connected o e) {s t : Config X A} (hs : tick o e s = s)
    (ht : tick o e t = t) (x₀ : X) (h : ∀ j, s (x₀, ActualRootRepair.label j) = t (x₀, ActualRootRepair.label j)) (x : X)
    (j : ActualRootRepair.Ports) : s (x, ActualRootRepair.label j) = t (x, ActualRootRepair.label j) := by
  obtain ⟨r, hr⟩ := (stationary_iff o e hc s).1 hs
  obtain ⟨q, hq⟩ := (stationary_iff o e hc t).1 ht
  have e (i) : r i = q i := by rw [← (hr x₀ i).1, ← (hq x₀ i).1, h]
  rcases j with i | i
  · rw [(hr x i).1, (hq x i).1, e]
  · rw [(hr x i).2, (hq x i).2, e]

omit [Fintype X] in
/-- **The idle carriers are not read.** -/
theorem idle_unread (o : X) (e : Equiv.Perm X) {s t : Config X A}
    (h : ∀ x j, s (x, ActualRootRepair.label j) = t (x, ActualRootRepair.label j)) (n : ℕ) (x : X) (j : ActualRootRepair.Ports) :
    (tick o e)^[n] s (x, ActualRootRepair.label j) = (tick o e)^[n] t (x, ActualRootRepair.label j) := by
  induction n generalizing s t with
  | zero => exact h x j
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih fun y i => ?_
    change s (NativeCarrierProtocol.lookup o e (y, _)) = t (NativeCarrierProtocol.lookup o e (y, _))
    rw [NativeCarrierProtocol.lookup_label]
    exact h _ _

open Classical in
/-- A still state is a shared reference and a free value for each idle carrier of each site. -/
noncomputable def stillEquiv (o : X) (e : Equiv.Perm X) (hc : Connected o e) :
    {s : Config X A // tick o e s = s} ≃ (Fin 2 → A) × (X × Idle → A) where
  toFun s := (fun i => s.1 (o, ActualRootRepair.label (.inl i)), fun p => s.1 (p.1, p.2.1))
  invFun q := ⟨fun p => if h : p.2 ∈ Set.range ActualRootRepair.label then Sum.elim q.1 q.1 h.choose else q.2 (p.1, ⟨p.2, h⟩), by
    have key (j) : ∀ h : ActualRootRepair.label j ∈ Set.range ActualRootRepair.label, h.choose = j := fun h =>
      ActualRootRepair.label_injective h.choose_spec
    exact (stationary_iff o e hc _).2 ⟨q.1, fun x i => by constructor <;> simp [key]⟩⟩
  left_inv s := by
    obtain ⟨r, hr⟩ := (stationary_iff o e hc s.1).1 s.2
    refine Subtype.ext (funext fun ⟨x, c⟩ => ?_)
    by_cases h : c ∈ Set.range ActualRootRepair.label
    · obtain ⟨j, rfl⟩ := h
      have key (h : ActualRootRepair.label j ∈ Set.range ActualRootRepair.label) : h.choose = j :=
        ActualRootRepair.label_injective h.choose_spec
      rcases j with i | i <;> simp [key, hr]
    · simp [h]
  right_inv q := by
    have key (j) : ∀ h : ActualRootRepair.label j ∈ Set.range ActualRootRepair.label, h.choose = j := fun h =>
      ActualRootRepair.label_injective h.choose_spec
    refine Prod.ext (funext fun i => by simp [key]) (funext fun ⟨x, c⟩ => ?_)
    have := c.2
    simp [this]

/-- **The still states of `n` sites.** -/
theorem still_count [Finite A] (o : X) (e : Equiv.Perm X) (hc : Connected o e) :
    Nat.card {s : Config X A // tick o e s = s} = Nat.card A ^ (2 + 4 * Fintype.card X) := by
  rw [Nat.card_congr (stillEquiv o e hc), Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_prod, idle_card, pow_add]
  simp [mul_comm]

/-- **One more site** has `|A|⁴` more still states, all of them in the idle carriers. -/
theorem one_more [Finite A] {Y : Type*} [Fintype Y] [DecidableEq Y] (o : X) (e : Equiv.Perm X) (hc : Connected o e) (o' : Y)
    (e' : Equiv.Perm Y) (hc' : Connected o' e') (more : Fintype.card Y = Fintype.card X + 1) :
    Nat.card {s : Config Y A // tick o' e' s = s} = Nat.card A ^ 4 * Nat.card {s : Config X A // tick o e s = s} := by
  rw [still_count o e hc, still_count o' e' hc', more, ← pow_add]
  congr 1
  ring

/-- **The patterns of one refresh.** An idle slot follows 11 of the 32 services. -/
theorem gap_words : (powersetCard 11 (univ : Finset (Fin 32))).card = 129024480 := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  decide +kernel

/-- **The pattern can be read**, and it fills the period: 32 services and 11 idle slots make 43. -/
theorem gap_word_read :
    Set.InjOn E8Substrate.Sectors.obs {g : Fin 32 → ℕ | ∀ i, g i ≤ 1} ∧
      ∀ S ∈ powersetCard 11 (univ : Finset (Fin 32)), E8Substrate.Sectors.period (fun i => if i ∈ S then 1 else 0) = 43 := by
  refine ⟨(E8Substrate.Sectors.obs_injOn_iff (by norm_num) 1).2 le_rfl, fun S hS => ?_⟩
  simp [E8Substrate.Sectors.period, (mem_powersetCard.1 hS).2]

end E8Transitions.EmptyStates
