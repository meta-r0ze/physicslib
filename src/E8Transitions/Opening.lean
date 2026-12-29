import E8Transitions.Release
import E8Action.Machine.SiteSeparation

/-!
# Can a seed open without a choice?

A seed prefers no direction (`Seed.keeps_direction`). Closure asks for an update that adds no preference. So what comes out must be the same for all slice reflections, if all that goes in is.

**The label.** Each corner has two ticks. One overlaps `cu` by `1` and the other by `-1` (`two_labels`). The slice reflections keep this overlap (`label_kept`).

| Cost of the seed | Ticks with label `+` | Frames with this sum | Frames that no slice reflection changes |
| --- | --- | --- | --- |
| `12` | `2` | `6` | `0` |
| `14` | `1` or `3` | `4` each | `0` |
| `20` | `0` or `4` | `1` each | `1` each |

* `counted`, `same_label_iff`: a frame is kept by all slice reflections exactly if its four labels are the same.
* `needs_dear`: **if a symmetric rule opens a seed, in a symmetric background, into forward roots, the seed overlaps `cu` by `4` or `-4`.** So it is one of cost `20`. `cheap_cannot`: the seed of cost `12` cannot open to one labelled frame in this way. No rule that adds nothing can pick one of the six.
* `dear_opens`: the sum of `Volume.four` can. Its one way to open (`Seed.one_way`) is kept by all slice reflections. **Nothing has to be chosen.**
* So the cheapest seed is not the one that can open. Economy compares seeds that can run, so it does not pick the cost `12` before this is settled.

**With two silent roots.** `uniform`: four ticks of one label, and twice the clock root of the other sign. The sum is the seed of cost `12`, the cost is kept, and all slice reflections keep the set.
* `only_two`: with four ticks and two silent roots there are two such sets, one for each label, and no others.
* `no_right_angle`: **neither has a tree with a right angle at each split.** No two of its six roots are at a right angle, and each tree has two leaves that split last. So these sets keep the cost in total and not stage by stage.
* `clock_swaps`: the reflection in `cu` keeps the clock reading of each root and the seed, and it exchanges the two sets. So if the label is no preference either, none of the two is left.

**What Closure gives.** `equal_amplitude`, `equal_chance`.
* An amplitude on the six frames that the exchanges of corners keep up to a phase is one number on all six. The phase is then `1`.
* A weight on the six that they keep is `1/6` for each.
* **Closure gives equal shares in each case. It does not say if the shares are amplitudes or chances.** It excludes one definite frame.

**Ways out that are there.**
| Way | What it takes |
| --- | --- |
| All six at once, with equal amplitudes | A coherent opening. `CoherentPreparation` has a gate for two cells. An opening to four addresses is not there |
| A reference that is not symmetric | It has to tell six frames apart. `PMCosmology.Alike.alike_stays`: a symmetric background does not get one later |
| Read the frames as one, without the label | In space all six are one picture (`one_picture`). But the label is a difference of E8 (`Still.label`): it costs one minimum and changes the sector key. To forget it merges six states |
| A seed that has the label in it | Cost `20`. The one bit, `+` or `-`, is in the seed |

**The four channels.** `channel`: the part of a corner tick in the spacetime D₄ is a carrier of the machine, a minimal vector of a spinor class. Its four numbers are the place and the overlap with `rest`.
* `one_register`: the two labels are the two spinor classes. The four ticks of one label are four carriers of one class, at right angles to each other. So a seed of cost `20` fits in one register of eight cells. `two_registers`: one of cost `12` needs two.
* All four have the same internal part (`same_inside`). So they differ by the spacetime carrier alone.
* **The routing**: `own_step`. `E8Transitions.OwnRoute` says when it is forced. Each spinor carrier goes along its own place. It is a permutation of the cells, it copies nothing, and it brings four channels at one site to four sites in one tick. The machine has a label-dependent routing for the vector class only (`SiteSeparation`), and there it needs a supplied program.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.Opening
open E8Substrate E8Substrate.Lattices E8Action E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space Seed Release
open Volume (mirror)

/-! ## The label -/

theorem two_labels : ∀ k, (at_corner k).map (fun r => pairing r ClockPlane.cu) = [1, -1] ∨ (at_corner k).map (fun r => pairing r ClockPlane.cu) = [-1, 1] := by decide +kernel

theorem label_kept {a : V} (ha : a ∈ sliceRoots) (v : V) : pairing (mirror a v) ClockPlane.cu = pairing v ClockPlane.cu := by
  have h : pairing a ClockPlane.cu = 0 := (mem_slice a ha)
  change pairing (v - E8Unique.B Lattices.gram v a • a) _ = _
  rw [sub_eq_add_neg, pair_add_left, pair_neg_left, show pairing (E8Unique.B Lattices.gram v a • a) ClockPlane.cu = E8Unique.B Lattices.gram v a * pairing a ClockPlane.cu from E8Unique.B_smul_left _ _ _, h]
  ring
where mem_slice : ∀ a ∈ sliceRoots, pairing a ClockPlane.cu = 0 := by decide +kernel

/-- The sixteen labelled frames. -/
def frames : List (List V) := (at_corner 0).flatMap fun a => (at_corner 1).flatMap fun b => (at_corner 2).flatMap fun c => (at_corner 3).map fun d => [a, b, c, d]

def cost (L : List V) : ℤ := pairing L.sum L.sum
def plus (L : List V) : ℕ := (L.filter fun r => pairing r ClockPlane.cu = 1).length

/-- **How many frames share a sum.** -/
theorem counted : frames.length = 16 ∧ ∀ L ∈ frames,
    (plus L = 2 ∧ cost L = 12 ∧ (frames.filter fun M => M.sum = L.sum).length = 6) ∨ ((plus L = 1 ∨ plus L = 3) ∧ cost L = 14 ∧ (frames.filter fun M => M.sum = L.sum).length = 4) ∨
      ((plus L = 0 ∨ plus L = 4) ∧ cost L = 20 ∧ (frames.filter fun M => M.sum = L.sum).length = 1) := by decide +kernel

/-- No slice reflection changes the frame. -/
def Kept (L : List V) : Prop := ∀ a ∈ sliceRoots, (L.map (mirror a)).Perm L

instance (L : List V) : Decidable (Kept L) := by unfold Kept; infer_instance

/-- The number of slice roots whose reflection keeps the frame. Opposite roots give the same reflection. -/
theorem same_label_iff : ∀ L ∈ frames, (Kept L ↔ plus L = 0 ∨ plus L = 4) ∧ (sliceRoots.filter fun a => (L.map (mirror a)).Perm L).length = (if plus L = 2 then 4 else if plus L = 1 ∨ plus L = 3 then 6 else 12) := by decide +kernel

/-! ## No choice -/

theorem reach : ∀ r ∈ ticks, far r = 3 → ∀ k, ∃ a ∈ sliceRoots, ∃ b ∈ sliceRoots, place (mirror b (mirror a r)) = corner k := by decide +kernel

theorem corner_far : ∀ r ∈ ticks, ∀ k, place r = corner k → far r = 3 := by decide +kernel

theorem corner_some : ∀ r ∈ ticks, far r = 3 → ∃ k, place r = corner k := by decide +kernel

theorem label_one : ∀ r ∈ ticks, far r = 3 → pairing r ClockPlane.cu = 1 ∨ pairing r ClockPlane.cu = -1 := by decide +kernel

/-- **A frame that is kept has one label.** -/
theorem kept_label {L : List V} (o : Opens L) (k : Kept L) : pairing L.sum ClockPlane.cu = 4 ∨ pairing L.sum ClockPlane.cu = -4 := by
  obtain ⟨l, t, n⟩ := o
  have single (k : Fin 4) {r s : V} (hr : r ∈ L) (hs : s ∈ L) (pr : place r = corner k) (ps : place s = corner k) : r = s := by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (n k)
    have a : r ∈ L.filter fun r => place r = corner k := List.mem_filter.2 ⟨hr, by simpa using pr⟩
    have b : s ∈ L.filter fun r => place r = corner k := List.mem_filter.2 ⟨hs, by simpa using ps⟩
    rw [hx, List.mem_singleton] at a b
    rw [a, b]
  -- each member goes to a corner
  have tot : (L.filter fun r => far r = 3).length = L.length := by
    have w := blind_member L t l n
    rw [List.filter_eq_self.2 (by simpa using w)]
  have all : ∀ r ∈ L, far r = 3 := fun r hr => by
    have := List.filter_eq_self.1 ((List.filter_sublist).eq_of_length tot) r hr
    simpa using this
  obtain ⟨r, hr⟩ : ∃ r, r ∈ L := List.length_pos_iff_exists_mem.1 (by omega)
  have same : ∀ s ∈ L, pairing s ClockPlane.cu = pairing r ClockPlane.cu := by
    intro s hs
    obtain ⟨k', hk'⟩ := corner_some s (t s hs) (all s hs)
    obtain ⟨a, ha, b, hb, e⟩ := reach r (t r hr) (all r hr) k'
    have m1 : mirror a r ∈ L := (k a ha).subset (List.mem_map_of_mem hr)
    have m2 : mirror b (mirror a r) ∈ L := (k b hb).subset (List.mem_map_of_mem m1)
    rw [← single k' m2 hs e hk', label_kept hb, label_kept ha]
  have s : pairing L.sum ClockPlane.cu = L.length * pairing r ClockPlane.cu := by
    rw [StepCharge.sum_pair, List.map_congr_left same, List.map_const', List.sum_replicate, nsmul_eq_mul]
  rcases label_one r (t r hr) (all r hr) with e | e <;> rw [s, l, e] <;> norm_num
where
  blind_member (L : List V) (t : ∀ r ∈ L, r ∈ ticks) (l : L.length = 4) (n : ∀ k, (L.filter fun r => place r = corner k).length = 1) : ∀ r ∈ L, far r = 3 := by
    have pick (k : Fin 4) : ∃ r ∈ L, place r = corner k := by
      obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.1 (by rw [n k]; exact one_pos : 0 < (L.filter fun r => place r = corner k).length)
      rw [List.mem_filter, decide_eq_true_eq] at hr
      exact ⟨r, hr⟩
    choose f hf pf using pick
    have inj : Function.Injective f := fun i j e => by
      have c : corner i = corner j := by rw [← pf i, ← pf j, e]
      have k : ∀ i j, corner i = corner j → i = j := by decide
      exact k i j c
    have nd : (List.ofFn f).Nodup := List.nodup_ofFn.2 inj
    have sub : List.ofFn f ⊆ L := fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hf i
    have p := (List.subperm_of_subset nd sub).perm_of_length_le (by rw [l, List.length_ofFn])
    intro r hr
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (p.symm.subset hr)
    exact corner_far _ (t _ (hf i)) i (pf i)

/-- **Only a seed with all labels the same can open by a symmetric rule.** `B` is the background, with its own reflections. -/
theorem needs_dear {B : Type*} (act : V → B → B) (rule : V × B → List V) (fair : ∀ a ∈ sliceRoots, ∀ x b, (rule (mirror a x, act a b)).Perm ((rule (x, b)).map (mirror a)))
    (b : B) (hb : ∀ a ∈ sliceRoots, act a b = b) {x : V} (w : pairing x wall = 0) (p : place x = 0) (c : pairing x count = 4)
    (parts : ∀ r ∈ rule (x, b), Forward r) (sum : (rule (x, b)).sum = x) : pairing x ClockPlane.cu = 4 ∨ pairing x ClockPlane.cu = -4 := by
  have o : Opens (rule (x, b)) := seed_opens _ parts (by rw [sum, w]) (by rw [sum, p]) (by rw [sum, c])
  have k : Kept (rule (x, b)) := fun a ha => by
    have := fair a ha x b
    rw [hb a ha, show mirror a x = x from keeps_direction p a ha] at this
    exact this.symm
  have := kept_label o k
  rwa [sum] at this

/-- **The cheapest seed cannot open to one frame without a choice.** -/
theorem cheap_cannot {B : Type*} (act : V → B → B) (rule : V × B → List V) (fair : ∀ a ∈ sliceRoots, ∀ x b, (rule (mirror a x, act a b)).Perm ((rule (x, b)).map (mirror a)))
    (b : B) (hb : ∀ a ∈ sliceRoots, act a b = b) (parts : ∀ r ∈ rule (seed, b), Forward r) : (rule (seed, b)).sum ≠ seed := by
  intro s
  obtain ⟨-, w, p, c⟩ := seed_facts
  have := needs_dear act rule fair b hb w p c parts s
  rw [show pairing seed ClockPlane.cu = 0 by decide +kernel] at this
  norm_num at this

/-- **The seed of `Volume.four` can.** Its one frame is kept, and so is the one with the other label. -/
theorem dear_opens : cost Volume.four = 20 ∧ Kept Volume.four ∧ Kept (Volume.four.map (· - ClockPlane.cu)) ∧ (∀ r ∈ Volume.four.map (· - ClockPlane.cu), r ∈ ticks) := by decide +kernel

/-! ## With two silent roots -/

/-- Four ticks of one label and twice the clock root of the other sign. -/
def uniform : Bool → List V
  | true => Volume.four ++ [-ClockPlane.cu, -ClockPlane.cu]
  | false => Volume.four.map (· - ClockPlane.cu) ++ [ClockPlane.cu, ClockPlane.cu]

theorem uniform_facts : ∀ s, (uniform s).sum = seed ∧ ((uniform s).map fun r => pairing r r).sum = 12 ∧ Kept (uniform s) := by decide +kernel

theorem silent_pair : ∀ s ∈ silent, ∀ t ∈ silent, (∀ a ∈ sliceRoots, (mirror a s = s ∧ mirror a t = t) ∨ (mirror a s = t ∧ mirror a t = s)) → (s = ClockPlane.cu ∨ s = -ClockPlane.cu) ∧ (t = ClockPlane.cu ∨ t = -ClockPlane.cu) := by decide +kernel

/-- **There are two symmetric sets and no more.** The ticks have one label and both silent roots are the clock root of the other sign. -/
theorem only_two (L : List V) (h : ∀ r ∈ L, r ∈ ticks) {s t : V} (hs : s ∈ silent) (ht : t ∈ silent) (sum : L.sum + (s + t) = seed) (k : Kept L)
    (ks : ∀ a ∈ sliceRoots, (mirror a s = s ∧ mirror a t = t) ∨ (mirror a s = t ∧ mirror a t = s)) :
    Opens L ∧ ((pairing L.sum ClockPlane.cu = 4 ∧ s = -ClockPlane.cu ∧ t = -ClockPlane.cu) ∨ (pairing L.sum ClockPlane.cu = -4 ∧ s = ClockPlane.cu ∧ t = ClockPlane.cu)) := by
  obtain ⟨hs', ht'⟩ := silent_pair s hs t ht ks
  have p : place (s + t) = 0 := by
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> decide +kernel
  have o := resting_opens L (fun r hr => tick_forward (mem_ticks.1 (h r hr))) hs ht sum p
  refine ⟨o, ?_⟩
  have z : pairing L.sum ClockPlane.cu + (pairing s ClockPlane.cu + pairing t ClockPlane.cu) = 0 := by
    rw [← pair_add_left, ← pair_add_left, sum]; decide +kernel
  have c : pairing ClockPlane.cu ClockPlane.cu = 2 := by decide +kernel
  rcases kept_label o k with e | e <;> rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp only [e, pair_neg_left, c] at z ⊢ <;> revert z <;> norm_num

/-- **A right-angle tree has two leaves at a right angle**, the ones that split last. -/
theorem last_split : ∀ t : Tree, t.Square → 2 ≤ t.leaves.length → ∃ a ∈ t.leaves, ∃ b ∈ t.leaves, pairing a b = 0
  | .leaf r, _, l => by simp [Tree.leaves] at l
  | .join a b, h, _ => by
    have h0 : pairing a.sum b.sum = 0 := h _ (by simp [Tree.overlaps])
    by_cases la : 2 ≤ a.leaves.length
    · obtain ⟨x, hx, y, hy, e⟩ := last_split a (fun z hz => h z (by simp [Tree.overlaps, hz])) la
      exact ⟨x, by simp [Tree.leaves, hx], y, by simp [Tree.leaves, hy], e⟩
    by_cases lb : 2 ≤ b.leaves.length
    · obtain ⟨x, hx, y, hy, e⟩ := last_split b (fun z hz => h z (by simp [Tree.overlaps, hz])) lb
      exact ⟨x, by simp [Tree.leaves, hx], y, by simp [Tree.leaves, hy], e⟩
    have one (t : Tree) (l : ¬ 2 ≤ t.leaves.length) : ∃ r, t = .leaf r := by
      have pos : ∀ t : Tree, 1 ≤ t.leaves.length := by
        intro t; induction t with
        | leaf r => simp [Tree.leaves]
        | join a b ha hb => simp only [Tree.leaves, List.length_append]; omega
      cases t with
      | leaf r => exact ⟨r, rfl⟩
      | join a b => exact absurd (by simp only [Tree.leaves, List.length_append]; have := pos a; have := pos b; omega) l
    obtain ⟨x, rfl⟩ := one a la
    obtain ⟨y, rfl⟩ := one b lb
    exact ⟨x, by simp [Tree.leaves], y, by simp [Tree.leaves], h0⟩

/-- **The symmetric sets have no right-angle tree.** -/
theorem no_right_angle (s : Bool) (t : Tree) (p : t.leaves.Perm (uniform s)) : ¬ t.Square := by
  intro h
  have l : 2 ≤ t.leaves.length := by rw [p.length_eq]; cases s <;> decide
  obtain ⟨a, ha, b, hb, e⟩ := last_split t h l
  have k : ∀ s, ∀ a ∈ uniform s, ∀ b ∈ uniform s, pairing a b ≠ 0 := by decide +kernel
  exact k s a (p.subset ha) b (p.subset hb) e

/-- **The reflection in the clock root exchanges the two sets**, and keeps the clock and the seed. -/
theorem clock_swaps : (∀ r ∈ rootList, clockReading (mirror ClockPlane.cu r) = clockReading r) ∧ mirror ClockPlane.cu seed = seed ∧ ((uniform true).map (mirror ClockPlane.cu)).Perm (uniform false) ∧ ¬ (uniform true).Perm (uniform false) := by decide +kernel

/-! ## Equal shares -/

/-- A frame with two labels of each kind: which corners have `+`. -/
abbrev Half := {f : Fin 4 → Bool // (univ.filter fun k => f k = true).card = 2}

theorem six_halves : Fintype.card Half = 6 := by decide +kernel

/-- Exchange two corners. -/
def exchange (i j : Fin 4) (f : Half) : Half := ⟨f.1 ∘ Equiv.swap i j, by revert f i j; decide +kernel⟩

/-- **Each slice reflection exchanges two corners and keeps the labels**, and each exchange occurs. -/
theorem slice_exchanges : (∀ a ∈ sliceRoots, ∃ i j, i ≠ j ∧ ∀ k, ∀ r ∈ at_corner k, place (mirror a r) = corner (Equiv.swap i j k)) ∧
    ∀ i j, i ≠ j → ∃ a ∈ sliceRoots, ∀ k, ∀ r ∈ at_corner k, place (mirror a r) = corner (Equiv.swap i j k) := by decide +kernel

theorem two_exchanges : ∀ f g : Half, ∃ i j k l, i ≠ j ∧ k ≠ l ∧ g = exchange k l (exchange i j f) := by decide +kernel

theorem some_kept : ∀ i j, i ≠ j → ∃ f : Half, exchange i j f = f := by decide +kernel

theorem exchange_back : ∀ i j, ∀ f : Half, exchange i j (exchange i j f) = f := by decide +kernel

/-- **An amplitude that is kept up to a phase is one number on all six.** -/
theorem equal_amplitude (ψ : Half → ℂ) (χ : Fin 4 → Fin 4 → ℂ) (h : ∀ i j, i ≠ j → ∀ f, ψ (exchange i j f) = χ i j * ψ f) (ne : ∃ f, ψ f ≠ 0) :
    (∀ i j, i ≠ j → χ i j = 1) ∧ ∀ f g, ψ f = ψ g := by
  obtain ⟨f, hf⟩ := ne
  have c0 (i j : Fin 4) (n : i ≠ j) : χ i j ≠ 0 := fun z => hf (by have := h i j n (exchange i j f); rwa [exchange_back, z, zero_mul] at this)
  have all (g : Half) : ψ g ≠ 0 := by
    obtain ⟨i, j, k, l, n, m, rfl⟩ := two_exchanges f g
    rw [h k l m, h i j n]; exact mul_ne_zero (c0 _ _ m) (mul_ne_zero (c0 _ _ n) hf)
  have one (i j : Fin 4) (n : i ≠ j) : χ i j = 1 := by
    obtain ⟨g, hg⟩ := some_kept i j n
    have := h i j n g
    rw [hg] at this
    exact mul_right_cancel₀ (all g) (by rw [one_mul]; exact this.symm)
  refine ⟨one, fun f g => ?_⟩
  obtain ⟨i, j, k, l, n, m, rfl⟩ := two_exchanges f g
  rw [h k l m, h i j n, one k l m, one i j n, one_mul, one_mul]

/-- **A chance that is kept is `1/6`.** -/
theorem equal_chance (p : Half → ℝ) (h : ∀ i j, i ≠ j → ∀ f, p (exchange i j f) = p f) (one : ∑ f, p f = 1) (f : Half) : 6 * p f = 1 := by
  have e : ∀ g, p g = p f := fun g => by
    obtain ⟨i, j, k, l, n, m, rfl⟩ := two_exchanges f g
    rw [h k l m, h i j n]
  rw [← one, sum_congr rfl fun g _ => e g, sum_const, card_univ, six_halves, nsmul_eq_mul]; norm_num

/-- **In space the six are one picture.** -/
theorem one_picture : ∀ L ∈ frames, L.map place = corners := by decide +kernel

/-! ## The channels -/

/-- The four numbers of a tick in the spacetime D₄. -/
def coords (r : V) : Fin 4 → ℤ := ![place r 0, place r 1, place r 2, pairing r RestTicks.rest]

/-- **A corner tick has a carrier of the machine.** The label `+` is in one spinor class and the label `-` in the other. -/
theorem channel : ∀ k, ∀ r ∈ at_corner k, (pairing r ClockPlane.cu = 1 ∧ ∃ v : CarrierEvents.Carrier 2, CarrierEvents.vector v = coords r) ∨ (pairing r ClockPlane.cu = -1 ∧ ∃ v : CarrierEvents.Carrier 1, CarrierEvents.vector v = coords r) := by decide +kernel

/-- **One label, one register**: the four carriers are at right angles. -/
theorem one_register : ∀ r ∈ Volume.four, ∀ s ∈ Volume.four, r ≠ s → coords r ⬝ᵥ coords s = 0 := by decide +kernel

theorem two_registers : ∀ L ∈ frames, L.sum = seed → plus L = 2 := by decide +kernel

/-- **The internal part is the same** for ticks of one label: they do not differ for any root of the internal D₄. -/
theorem same_inside : ∀ r ∈ Volume.four, ∀ s ∈ Volume.four, ∀ d ∈ internalRoots, pairing r d = pairing s d := by decide +kernel

/-- **The routing.** Each carrier goes along its own place. -/
def own_step {X : Type*} [AddCommGroup X] (c : Fin 3) (go : (Fin 4 → ℤ) → X) : Equiv.Perm (X × CarrierEvents.Carrier c) where
  toFun p := (p.1 + go (CarrierEvents.vector p.2), p.2)
  invFun p := (p.1 - go (CarrierEvents.vector p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- It brings four channels at one site to four sites in one tick, for each readout of the place that tells the four corners apart. -/
theorem own_step_opens {X : Type*} [AddCommGroup X] (go : (Fin 4 → ℤ) → X) (x : X) (v : Fin 4 → CarrierEvents.Carrier 2) (h : Function.Injective fun k => go (CarrierEvents.vector (v k))) :
    Function.Injective fun k => (own_step 2 go (x, v k)).1 := fun _ _ e => h (add_left_cancel e)

end E8Transitions.Opening
