import PersistenceMechanics.Replication
import E8Transitions.StepCharge
import E8Transitions.SplitRecord
import E8Action.Machine.RecordSupply

/-!
# Can one node become two?

**What is counted here.** A node is a message with a forward tick, in a list. No execution is built for it. So `number_kept`, `clocks_le` and `rest_splits` are about sums of steps, and `native_cannot_copy` is about cells. Whether something persists by itself is asked in `Division`.

**The smallest thing that persists.** In both readings here it is a relation. A record at rest needs its reference: with the hop between the two walls removed its Protocol fails (`E8Action.RestProtocol.restRecord`, `restProtocol_needs_hop`, `nonzero_energy_both_walls`). And if states are
differences, one node alone has one state only (`PersistenceMechanics.Replication.alone`).

**The write.** `native_cannot_copy`: the reference update of the machine, any number of times, and with any change of single cells between, cannot copy a value. This is stronger than `NativeCarrierState.occupation_preserved`, which counts values only.

**The number of nodes.** Let a node that persists have its own clock: each tick it takes one forward tick.
* `number_kept`: if ticks go in and ticks come out with the same sum, their number is kept. So one node does not become two.
* `clocks_le`: messages with the sum `x` give at most `count · x` nodes with a clock. This number is kept, so there is no growth without end from one message.
  Both rest on a kept sum. It is the premise of `Meeting`, for nodes that meet. PM does not ask for it when the number of nodes changes (`Reproduction.more_nodes_obey`).
* `rest_splits`: the message `rest` counts two ticks. It is the sum of two messages with one tick each, at no cost. This is a way to write it, and no event is shown that does it. If one does, it uses up a stored tick.

**The copy that E8 allows.** `copy_by_meeting`: a node with the tick `r` meets a node with the tick `p`, and they overlap by `1`. Out come two nodes with the tick `r` and a remainder `p − r`. The sum is kept. The remainder takes no tick, and with it the old step `p` can be read back. It costs one minimum.
So **the Map is copied onto a node that is already there**. There are two nodes before and two after. `blank_stays`: an empty message is not written. (Premise of `SplitRecord`: a message that is met gives off a copy.)

**A birth is seen only as a difference.** `birth_price`: a new node that differs from the old one costs at least one minimum.

**The clean supply.**
* `supply_is_map`: exact repair at each tick holds exactly if each cell upstream already has the reference value. So the supply is not empty capacity. **It is a store of copies of the Map.** The update does not make them.
* `closed_world`: put the supply inside. A finite closed world returns, and each value stays within its bound for ever. So with a Margin as large as the disturbance, **it persists with no new capacity, no new node and no supply from outside.** What it gives up is exact repair at each tick.
-/

noncomputable section
open Matrix
namespace E8Transitions.Birth
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Action.ClockRing TickCount TickSpeeds Space PersistenceMechanics

/-! ## The write -/

theorem native_routed {X A : Type*} [Fintype X] [DecidableEq X] (o : X) (e : Equiv.Perm X) : Replication.Routed (fun s : E8Action.NativeCarrierState.Config X A => E8Action.NativeCarrierState.tick o e s) :=
  ⟨E8Action.NativeCarrierProtocol.lookup o e, fun _ a => a, fun _ _ => rfl⟩

/-- **No word of native updates and changes of single cells makes a copy.** -/
theorem native_cannot_copy {X A : Type*} [Fintype X] [DecidableEq X] [Nontrivial A] (L : List ((E8Action.NativeCarrierState.Config X A) → E8Action.NativeCarrierState.Config X A))
    (h : ∀ f ∈ L, (∃ o e, f = fun s => E8Action.NativeCarrierState.tick o e s) ∨ ∃ g : X × E8Action.NativeCarrierState.C → A → A, f = fun s x => g x (s x)) (s : E8Action.NativeCarrierState.Config X A)
    {p q : X × E8Action.NativeCarrierState.C} (ne : p ≠ q) : ¬ ∀ m, (L.foldr (· ∘ ·) id) (Function.update s p m) p = m ∧ (L.foldr (· ∘ ·) id) (Function.update s p m) q = m := by
  classical
  refine Replication.routed_cannot_copy ?_ s ne
  clear s ne
  induction L with
  | nil => exact ⟨1, fun _ a => a, fun _ _ => rfl⟩
  | cons f L ih =>
    change Replication.Routed (f ∘ L.foldr (· ∘ ·) id)
    refine Replication.routed_comp (f := f) ?_ (ih fun f hf => h f (List.mem_cons_of_mem _ hf))
    rcases h f List.mem_cons_self with ⟨o, e, rfl⟩ | ⟨g, rfl⟩
    · exact native_routed o e
    · exact ⟨1, g, fun _ _ => rfl⟩

/-! ## The number of nodes -/

/-- **As many nodes out as in.** -/
theorem number_kept {L L' : List V} (h : ∀ r ∈ L, r ∈ ticks) (h' : ∀ r ∈ L', r ∈ ticks) (s : L.sum = L'.sum) : L.length = L'.length := (StepCharge.kinds_kept h h' s).1

/-- One node with one tick does not become two. -/
theorem one_stays_one {r a b : V} (hr : r ∈ ticks) (ha : a ∈ ticks) (hb : b ∈ ticks) : a + b ≠ r := by
  intro e
  have := number_kept (L := [a, b]) (L' := [r]) (by simp [ha, hb]) (by simp [hr]) (by simpa using e)
  simp at this

/-- **The kept tick count bounds the clocks.** -/
theorem clocks_le (L : List V) (h : ∀ r ∈ L, 1 ≤ pairing r count) : (L.length : ℤ) ≤ pairing L.sum count := by
  rw [StepCharge.sum_pair]
  induction L with
  | nil => simp
  | cons a L ih =>
    have := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    have := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith

/-- **`rest` counts two ticks and is the sum of two that go to opposite sides**, with no cost left over. -/
theorem rest_splits : ∃ a b : V, a ∈ ticks ∧ b ∈ ticks ∧ a + b = RestTicks.rest ∧ place a = -place b ∧ place a ≠ 0 ∧ pairing RestTicks.rest count = 2 ∧
    pairing a a + pairing b b = pairing RestTicks.rest RestTicks.rest := by
  have w : ∃ a ∈ ticks, ∃ b ∈ ticks, a + b = RestTicks.rest ∧ place a = -place b ∧ place a ≠ 0 ∧ pairing RestTicks.rest count = 2 ∧
    pairing a a + pairing b b = pairing RestTicks.rest RestTicks.rest := by decide +kernel
  obtain ⟨a, ha, b, hb, h⟩ := w
  exact ⟨a, b, ha, hb, h⟩

/-! ## The copy -/

/-- **A step is copied onto a node that is there.** The remainder keeps the old step. -/
theorem copy_by_meeting : (∃ r ∈ ticks, ∃ p ∈ ticks, pairing p r = 1) ∧ ∀ r ∈ ticks, ∀ p ∈ ticks, pairing p r = 1 →
    r + p = r + r + (p - r) ∧ pairing (p - r) (p - r) = 2 ∧ pairing (p - r) count = 0 ∧ p - r ∉ ticks ∧ pairing r r + pairing r r + pairing (p - r) (p - r) = pairing r r + pairing p p + 2 := by
  refine ⟨by decide +kernel, fun r hr p hp h => ⟨by abel, ?_⟩⟩
  have k : ∀ r ∈ ticks, ∀ p ∈ ticks, pairing p r = 1 → pairing (p - r) (p - r) = 2 ∧ pairing (p - r) count = 0 ∧ p - r ∉ ticks ∧
      pairing r r + pairing r r + pairing (p - r) (p - r) = pairing r r + pairing p p + 2 := by decide +kernel
  exact k r hr p hp h

/-- **An empty message is not written**, whatever it meets. -/
theorem blank_stays (r : V) : Splitting.flip Lattices.gram r 0 = 0 := by simp [Splitting.flip, B]

/-- **A new node that differs costs at least one minimum.** -/
theorem birth_price {x y : V} (h : x ≠ y) : 2 ≤ pairing (y - x) (y - x) := Splitting.least hyp_gram (sub_ne_zero.2 h.symm)

/-! ## The supply -/

open E8Action.RecordSupply in
/-- **The clean supply is a store of the Map.** -/
theorem supply_is_map {X A : Type*} [DecidableEq X] (o : X) (e : Equiv.Perm X) (hopen : ∀ m, 1 ≤ m → (e ^ m) o ≠ o) (s : X → A × A) (r : A) :
    (∀ t, 1 ≤ t → (run o e t s o).1 = r) ↔ ∀ m, 1 ≤ m → (s ((e ^ m) o)).2 = r := by
  have k (t : ℕ) : (run o e (t + 1) s o).1 = (s ((e ^ (t + 1)) o)).2 := live_at_site o e s t fun j _ => hopen (1 + j) (by omega)
  constructor
  · intro h m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [← k]; exact h _ hm
  · intro h t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    rw [k]; exact h _ ht

open E8Action.RecordSupply in
theorem step_injective {X A : Type*} [DecidableEq X] (o : X) (e : Equiv.Perm X) : Function.Injective (step (A := A) o e) := by
  intro s t h
  have a (x) : (s x).1 = (t x).1 := by
    by_cases c : e x = o
    · have := congrArg Prod.snd (congrFun h o)
      simp only [step, ite_true] at this
      rwa [show e⁻¹ o = x by rw [← c]; simp] at this
    · have := congrArg Prod.fst (congrFun h (e x))
      simpa [step, c] using this
  have b (x) : (s x).2 = (t x).2 := by
    by_cases c : e⁻¹ x = o
    · have := congrArg Prod.fst (congrFun h o)
      simp only [step, ite_true] at this
      rwa [show e o = x by rw [← c]; simp] at this
    · have := congrArg Prod.snd (congrFun h (e⁻¹ x))
      have c' : (Equiv.symm e) x ≠ o := c
      simpa [step, c'] using this
  funext x; exact Prod.ext (a x) (b x)

open E8Action.RecordSupply in
/-- **A closed finite world lasts with no supply from outside.** `Within` is the Margin: each value starts inside it. -/
theorem closed_world {X A : Type*} [DecidableEq X] [Finite X] [Finite A] (o : X) (e : Equiv.Perm X) (Within : A → Prop) (s : X → A × A) (h : ∀ x, Within (s x).1 ∧ Within (s x).2) :
    (∀ t x, Within (run o e t s x).1 ∧ Within (run o e t s x).2) ∧ ∃ n, 0 < n ∧ run o e n s = s := by
  refine ⟨fun t x => run_preserves o e Within s h t x, ?_⟩
  obtain ⟨n, hn, r⟩ := Distinguishability.returns (step o e) (step_injective o e) s
  refine ⟨n, hn, ?_⟩
  have k (m : ℕ) : run o e m s = (step o e)^[m] s := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  rw [k, r]

end E8Transitions.Birth
