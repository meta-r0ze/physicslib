import E8Transitions.Birth
import E8Action.Machine.SiteSeparation
import E8Action.Machine.NativeReferenceBackground
import E8Action.Execution.RestProtocol
import PersistenceMechanics.Population

/-!
# Cells, sites, records and nodes

What does it mean that a node divides? Four counts are kept apart.

| Word | What it is here | Its number |
| --- | --- | --- |
| Occupied cell | A site and a carrier label that is full | Kept by the native tick (`NativeCarrierState.occupation_preserved`) |
| Occupied site | A site with a full cell | At most the number of cells (`sites_le_cells`). It can change (`SiteSeparation.separates`) |
| Separate record | A reading of the state that follows its own rule and does not limit the others (`PersistenceMechanics.Population.Separate`, `Lumpable`) | The same at all times, for an update that loses nothing (`Population.same_number`), and at most what the states allow (`records_room`) |
| Persisting node | `PersistenceMechanics.Execution.AdmittedExecution` with `Persists`. The one that is worked out on E8 is `E8Action.Execution.RestProtocol.restRecord` | **Not fixed by the definition** |

**The gap in the definition** (`definition_counts_nothing`). `AdmittedExecution` takes the reading, the model and the pair of its Protocol from outside, and says that each application owes a source for them. If no source is asked, each update of each kind of state carries a persisting record, also an empty one. **So the definition says when a record that is given lasts. It does not say how many there are.** For `restRecord` the source is there: the state is an amplitude on the two walls of one site, the pair is one component of each wall, and the coupling is the hop between them.

**None of the counts gives the next one.**
* One carrier can hold two separate records (`one_carrier_two`). With no carrier there is none (`records_room` with `N = 0`).
* Two separate records can be at the same sites (`two_lines`). A line is a live label with its record label.
* One record can be on all sites (`both_have_one`).
* So neither a site nor a cell is a node, and a record needs no cells of its own.

**The smallest separation** (`smallest`). On a ring of three a live channel and a record channel leave one site for two.
* The live channel alone has no state that only turns its phase (`live_alone_none`). So it has no locked pair, and what fails is **Protocol**. Both channels together have such a state (`both_have_one`).
* **So this event parts one line from its reference. It does not make two nodes.** Its two halves are parts of one record.
* `lines_never_part`: the two lines are the only two such pairs, and no word of ticks and roots parts them. So the machine does not divide its own two lines either.

**Premises.** Those of the native machine. For `live_alone_none` the sites form one ring.
-/

noncomputable section
open Function Matrix
namespace E8Transitions.Division
open E8Action E8Action.Execution E8Action.SiteSeparation E8Action.NativeCarrierState PersistenceMechanics PersistenceMechanics.Population PersistenceMechanics.ReversibleEncoding PersistenceMechanics.Execution
open UnitaryPillars

/-! ## What the definition of a held record leaves open -/

/-- A record that reads the same at each state. -/
def constant (S : Type) (tick : S → S) (start : S) : AdmittedExecution ℝ UnitaryProtocol where
  Sub := S
  tick := tick
  start := start
  read := fun _ => ⟨0, 0, Real.pi, 1⟩
  model := RestExecution.model (RestProtocol.actualRestProtocol 1 one_ne_zero) Real.pi Real.pi_pos
  reads_trace := fun t => by simp [RestExecution.model, RestExecution.trace]

/-- **Each update of each kind of state carries a persisting record in the sense of `AdmittedExecution`**, also an empty one: the reading may ignore the state, and the pair of the Protocol is given by hand. So this definition alone gives no number of nodes. -/
theorem definition_counts_nothing (S : Type) (tick : S → S) (start : S) : (constant S tick start).Persists ∧ (constant S tick start).tick = tick ∧ (constant S tick start).start = start :=
  ⟨RestProtocol.rest_record_persists 1 one_ne_zero Real.pi Real.pi_pos le_rfl, rfl, rfl⟩

/-! ## Cells, sites and separate records -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **There are at most as many occupied sites as occupied cells.** -/
theorem sites_le_cells (s : Config X Bool) : (sites s).card ≤ occupation s := by
  classical
  have e : occupation s = (Finset.univ.filter fun p => s p = true).card := by rw [occupation, Finset.card_filter]
  rw [e]
  have : sites s ⊆ (Finset.univ.filter fun p => s p = true).image Prod.fst := fun x hx => by
    obtain ⟨-, c, hc⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_image.2 ⟨(x, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le

/-- The states with `N` occupied cells. -/
abbrev Sector (X : Type*) [Fintype X] (N : ℕ) := {s : Config X Bool // occupation s = N}

/-- **What the kept number of carriers allows.** With `N` occupied cells there are at most as many separate records as this. With none there is no record. -/
theorem records_room {N : ℕ} {ι : Type*} [Fintype ι] {R : ι → Type*} [∀ i, Nontrivial (R i)] {r : ∀ i, Sector X N → R i} (h : Separate r) : 2 ^ Fintype.card ι ≤ (8 * Fintype.card X).choose N := by
  classical
  refine (room h).trans ?_
  let f : Sector X N → Finset (X × C) := fun s => Finset.univ.filter fun p => s.1 p = true
  have inj : Injective f := fun s t e => Subtype.ext (funext fun p => by
    have := congrArg (fun F : Finset (X × C) => p ∈ F) e
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this)
  have card (s : Sector X N) : (f s).card = N := by rw [← s.2, occupation, Finset.card_filter]
  calc Fintype.card (Sector X N) = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    _ ≤ (Finset.powersetCard N (Finset.univ : Finset (X × C))).card := Finset.card_le_card fun F hF => by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hF
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card s⟩
    _ = (8 * Fintype.card X).choose N := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, CarrierEvents.carrier_card, mul_comm]

/-- The idle labels. -/
abbrev Idle := {c : C // c ∉ Set.range ActualRootRepair.label}

/-- **One carrier can hold two separate records**: at which site it is, and which label it has. The native tick leaves an idle carrier where it is, so both are kept. -/
theorem one_carrier_two {X : Type} [DecidableEq X] (o : X) (e : Equiv.Perm X) : (∀ p : X × Idle, goes o e (p.1, p.2.1) = (p.1, p.2.1)) ∧ Separate (S := X × Idle) (R := fun i : Bool => if i then X else Idle) (fun i => match i with | true => Prod.fst | false => Prod.snd) ∧ Nontrivial Idle := by
  refine ⟨fun p => idle_stays o e p.1 p.2.1 p.2.2, fun f => ⟨(f true, f false), by funext i; cases i <;> rfl⟩, ?_⟩
  have ne : axisLabel 2 ≠ axisLabel 3 := by decide +kernel
  refine ⟨⟨⟨axisLabel 2, ?_⟩, ⟨axisLabel 3, ?_⟩, fun h => ne (congrArg Subtype.val h)⟩⟩
  · rintro ⟨j, hj⟩; exact axis_kinds.2.2.1 j hj
  · rintro ⟨j, hj⟩; exact axis_kinds.2.2.2 j hj

/-! ## Two records at the same sites -/

omit [Fintype X] in
/-- **The two lines are two separate records at the same sites, and each follows its own rule** under the native tick. A line is a live label with its record label, on all sites (`NativeReferenceBackground.readPair`). -/
theorem two_lines {A : Type*} [Nonempty A] (o : X) (e : Equiv.Perm X) : Separate (fun (i : Fin 2) (s : Config X A) => NativeReferenceBackground.readPair s i) ∧ ∀ i, Lumpable (tick (A := A) o e) fun s => NativeReferenceBackground.readPair s i := by
  classical
  constructor
  · intro f
    let a : A := Classical.arbitrary A
    refine ⟨fun q => if q.2 = ActualRootRepair.label (.inl 0) then (f 0 q.1).1 else if q.2 = ActualRootRepair.label (.inr 0) then (f 0 q.1).2 else
      if q.2 = ActualRootRepair.label (.inl 1) then (f 1 q.1).1 else if q.2 = ActualRootRepair.label (.inr 1) then (f 1 q.1).2 else a, ?_⟩
    funext i x
    fin_cases i <;> simp [NativeReferenceBackground.readPair, ActualRootRepair.label_injective.eq_iff]
  · intro i s t h
    change NativeReferenceBackground.readPair s i = NativeReferenceBackground.readPair t i at h
    change NativeReferenceBackground.readPair (tick o e s) i = NativeReferenceBackground.readPair (tick o e t) i
    rw [NativeReferenceBackground.readPair_step, NativeReferenceBackground.readPair_step, h]

/-! ## The smallest separation parts a record from its reference -/

/-- An amplitude that only turns its phase under the native tick. -/
def Mode (o : X) (e : Equiv.Perm X) (z : ℂ) (ψ : X × C → ℂ) : Prop := RootCarrierWalk.update o e *ᵥ ψ = z • ψ

theorem mode_step {o : X} {e : Equiv.Perm X} {z : ℂ} {ψ : X × C → ℂ} (h : Mode o e z ψ) (p : X × C) : ψ p = z * ψ (goes o e p) := by
  have := congrFun h (goes o e p)
  rw [NativeCarrierProtocol.matrix_eq, permMatrix_mulVec] at this
  simpa [goes] using this

/-- **The live channel alone has no such state**, and so no pair for a Protocol: at the coupling site its amplitude goes to the record channel. This is for each closed ring of sites. -/
theorem live_alone_none {o : X} {e : Equiv.Perm X} (ring : ∀ x, ∃ n, 0 < n ∧ (e ^ n) x = o) {z : ℂ} {ψ : X × C → ℂ} (h : Mode o e z ψ) (only : ∀ x c, kind c ≠ 0 → ψ (x, c) = 0) : ψ = 0 := by
  have live (n : ℕ) (i : Fin 2) : ∀ x, 0 < n → (e ^ n) x = o → ψ (x, ActualRootRepair.label (.inl i)) = 0 := by
    induction n with
    | zero => intro x h; omega
    | succ n ih =>
      intro x _ hx
      rw [mode_step h, live_goes]
      by_cases k : e x = o
      · rw [ite_eq_left k, only _ _ (by rw [kind_label.2]; decide), mul_zero]
      · rw [ite_eq_right k]
        have hx' : (e ^ n) (e x) = o := by rwa [pow_succ, Equiv.Perm.mul_apply] at hx
        have : 0 < n := Nat.pos_of_ne_zero fun z => k (by rw [z] at hx'; simpa using hx')
        rw [ih _ this hx', mul_zero]
  funext ⟨x, c⟩
  rcases kinds c with ⟨i, rfl, -⟩ | ⟨i, rfl, k⟩ | ⟨-, k⟩
  · obtain ⟨n, n0, hn⟩ := ring x; exact live n i x n0 hn
  · exact only x _ (by rw [k]; decide)
  · exact only x _ (by rw [k]; decide)

/-- **Both channels together have one**: the reference background. It is on each site, so one record can be on many sites. -/
theorem both_have_one (o : X) (e : Equiv.Perm X) : ∃ ψ : X × C → ℂ, Mode o e 1 ψ ∧ ∀ x, ∃ c, ψ (x, c) ≠ 0 := by
  refine ⟨NativeReferenceBackground.referenceField ![1, 0], ?_, fun x => ⟨ActualRootRepair.label (.inl 0), ?_⟩⟩
  · rw [Mode, one_smul]; exact NativeReferenceBackground.referenceField_fixed o e _
  · change ActualRootRepair.pack _ _ (ActualRootRepair.label (.inl 0)) ≠ 0
    rw [ActualRootRepair.pack, ActualRootRepair.encoded_coordinate]; simp

/-- **The machine never parts the two lines.** For each word of ticks and roots the two live labels of a site go to one site, and so do the two record labels. What it can part is a live label from its record label, and this is one line and its reference. -/
theorem lines_never_part {X : Type*} [DecidableEq X] (w : List (Step X)) (x : X) : (play w (x, ActualRootRepair.label (.inl 0))).1 = (play w (x, ActualRootRepair.label (.inl 1))).1 ∧ (play w (x, ActualRootRepair.label (.inr 0))).1 = (play w (x, ActualRootRepair.label (.inr 1))).1 := by
  have a : CarrierParity.antipode 0 (ActualRootRepair.label (.inl 0)) = ActualRootRepair.label (.inl 1) ∧ CarrierParity.antipode 0 (ActualRootRepair.label (.inr 0)) = ActualRootRepair.label (.inr 1) := by decide +kernel
  constructor
  · rw [← a.1, opposite_together]
  · rw [← a.2, opposite_together]

/-- **So the smallest separation** makes two occupied sites, keeps the number of cells, and puts a live channel at one site and its record channel at the other. -/
theorem smallest (o x : Fin 3) : (sites (pair x)).card = 1 ∧ (sites (tick o (finRotate 3) (pair x))).card = 2 ∧ occupation (tick o (finRotate 3) (pair x)) = occupation (pair x) ∧ (∀ x, ∃ n, 0 < n ∧ ((finRotate 3) ^ n) x = o) := by
  refine ⟨(ring_separates o x).1, (ring_separates o x).2, occupation_preserved _ _ _, ?_⟩
  have : ∀ o x : Fin 3, ∃ n : Fin 4, 0 < n.1 ∧ ((finRotate 3) ^ n.1) x = o := by decide +kernel
  intro x
  obtain ⟨n, h⟩ := this o x
  exact ⟨n.1, h⟩

end E8Transitions.Division
