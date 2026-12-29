import PMCosmology.Sky.CoherentOpening
import PersistenceMechanics.CausalityReadings

/-!
# Does a closed E8 world have to grow?

**No. PM on E8 admits closed worlds that grow and closed worlds that do not.** This module says which start leaves a choice and which does not.

**What the state is.** Four carriers are at one site. Then all differences of place are zero.
* `zero_stays`: a rule that reads the differences of place alone, and does not know the nodes by name, keeps them at zero. **So the differences of place do not hold the opening.** The carriers do. They are a part of the state (Map).
* `World`: the state is a place and a carrier for each node. `move`: each node takes its carrier as its step. It is one rule for all ticks and needs no program from outside. `turn`: the same, and then each carrier is reflected in the clock root `cu`.
* `move_injective`, `turn_injective`: neither merges two states. So by `CausalityReadings.once_is_always` a world that changes once changes at each tick.

**A world that does not grow, with every rule kept.** `small_world`: two carriers that stand still in space, with the two labels, at one site, under `turn`.
* It has two states and takes them in turn. The sum of the carriers is kept. Each carrier is a forward tick at each tick.
* No slice reflection changes the pair of carriers (`small_symmetric`). So the state and the rule prefer no direction.
* It is smaller than each start that grows: two carriers, not four. Each tick has two steps, not four. `one_is_static`: one carrier cannot do it, if the sum is kept.

**Four carriers to the corners.** Let the parts stay forward roots and let their sum be kept.
* `labels_can`: a rule that prefers no corner leaves the labels as they are, or it turns all four. It can turn them only if two are `+` and two are `-`.
* `mixed_waits`: those four can wait. The reflection in `cu` keeps the sum, the places and the clock, and it changes the state at each tick.
* `odd_hides`: with labels of both kinds there is a second way. The two kinds take the two still ticks. Then they part in E8 and not in space.
* `uniform_must_open`: **with one label there is no way to wait. If anything changes, each carrier goes to its own corner.** This is a closed world of four carriers with a symmetric rule, forward roots and a kept sum. Nothing is said of the differences of place alone.

| What is used in `uniform_must_open` | Source |
| --- | --- |
| Something changes | The paper: not static. For one tick it is enough (`once_is_always`) |
| No corner is preferred by the rule | Closure |
| The carriers stay forward roots, and their sum is kept | The premise of a meeting (SCOPE). PM does not give it |
| Nothing else is in the world | Closed, by definition |
| Four carriers of one label at one site | The start. **Not derived** |

**What separates the two kinds of world** is the start, and for lasting growth it is one relative step in space (`Still.lasting_iff`). Cost does not prefer growth: the small world has fewer carriers and fewer steps for each tick.

**Which event does `turn`?** `PMCosmology.OwnTurn`: no event inside one sector. Three root events do, with the two carriers of the small world as their roots. The four carriers of `mixed_waits` cannot do it with their own roots.
-/

noncomputable section
open Matrix Finset
namespace PMCosmology.ClosedStart
open E8Transitions
open E8Substrate E8Substrate.Lattices E8Action.ClockRing E8Action.ClockAlignment TickCount TickSpeeds Space Seed Opening OwnRoute CoherentOpening PersistenceMechanics
open Volume (mirror)

/-! ## The state -/

/-- **Differences of place alone cannot open.** `rule` gives the next places. `named` says that it does not know the nodes by name. -/
theorem zero_stays {ι : Type*} [DecidableEq ι] {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] (rule : (ι → ι → G) → ι → ι → G) (anti : ∀ d i j, rule d i j = -rule d j i)
    (named : ∀ d (σ : Equiv.Perm ι), rule (fun i j => d (σ i) (σ j)) = fun i j => rule d (σ i) (σ j)) : rule 0 = 0 := by
  funext i j
  have e := congrFun (congrFun (named 0 (Equiv.swap i j)) i) j
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at e
  change rule 0 i j = rule 0 j i at e
  have a := anti 0 i j
  rw [← e] at a
  exact self_eq_neg.1 a

/-- A place and a carrier for each node. -/
abbrev World (ι : Type*) := (ι → V) × (ι → V)

variable {ι : Type*}

/-- Each node takes its carrier as its step. -/
def move (w : World ι) : World ι := (w.1 + w.2, w.2)

/-- The same, and then each carrier is reflected in the clock root. -/
def turn (w : World ι) : World ι := (w.1 + w.2, fun i => mirror ClockPlane.cu (w.2 i))

theorem move_injective : Function.Injective (move (ι := ι)) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  subst h2
  exact Prod.ext (add_right_cancel h1) rfl

theorem mirror_twice (v : V) : mirror ClockPlane.cu (mirror ClockPlane.cu v) = v := E8Substrate.Splitting.flip_twice (by decide +kernel) v

theorem turn_injective : Function.Injective (turn (ι := ι)) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e : c = d := funext fun i => by rw [← mirror_twice (c i), ← mirror_twice (d i)]; exact congrArg _ (congrFun h2 i)
  subst e
  exact Prod.ext (add_right_cancel h1) rfl

/-! ## The small world -/

/-- The two ticks that stand still in space. -/
def pair : Fin 2 → V := ![RestTicks.stillTick, RestTicks.stillTick - ClockPlane.cu]

/-- What a closed world can read: differences of place, and the carriers. -/
def seen (w : World (Fin 2)) : V × (Fin 2 → V) := (w.1 1 - w.1 0, w.2)

theorem pair_facts : (∀ i, pair i ∈ ticks) ∧ (∀ i, place (pair i) = 0) ∧ (∀ i, mirror ClockPlane.cu (pair i) = pair (1 - i)) ∧ ClockPlane.cu ≠ 0 ∧ pair 1 - pair 0 = -ClockPlane.cu ∧ pair 0 - pair 1 = ClockPlane.cu := by decide +kernel

/-- **No slice reflection changes the two carriers.** -/
theorem small_symmetric : ∀ a ∈ sliceRoots, ∀ i, mirror a (pair i) = pair i := by decide +kernel

/-- **A closed world that does not grow.** After `n` ticks from one site: two states in turn, forward carriers, the sum kept, and no difference in space. -/
theorem small_world (x : V) (n : ℕ) :
    seen (turn^[n] (fun _ => x, pair)) = (if Even n then (0, pair) else (-ClockPlane.cu, fun i => pair (1 - i))) ∧
      (∀ i, (turn^[n] (fun _ => x, pair)).2 i ∈ ticks) ∧ ∑ i, (turn^[n] (fun _ => x, pair)).2 i = ∑ i, pair i ∧
      place ((turn^[n] (fun _ => x, pair)).1 1) = place ((turn^[n] (fun _ => x, pair)).1 0) := by
  obtain ⟨t, p, m, -, d, d'⟩ := pair_facts
  have key : seen (turn^[n] (fun _ => x, pair)) = (if Even n then (0, pair) else (-ClockPlane.cu, fun i => pair (1 - i))) := by
    induction n with
    | zero => simp [seen]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set w := turn^[n] (fun _ => x, pair) with hw
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      by_cases e : Even n
      · rw [ite_eq_left e] at h1 h2
        change w.1 1 - w.1 0 = 0 at h1
        change w.2 = pair at h2
        rw [ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 e)]
        refine Prod.ext ?_ (funext fun i => ?_)
        · change (w.1 1 + w.2 1) - (w.1 0 + w.2 0) = _
          rw [add_sub_add_comm, h1, h2, zero_add]; exact d
        · change mirror ClockPlane.cu (w.2 i) = _; rw [h2]; exact m i
      · rw [ite_eq_right e] at h1 h2
        change w.1 1 - w.1 0 = -ClockPlane.cu at h1
        change w.2 = fun i => pair (1 - i) at h2
        rw [ite_eq_left (by rw [Nat.even_add_one]; exact e)]
        refine Prod.ext ?_ (funext fun i => ?_)
        · change (w.1 1 + w.2 1) - (w.1 0 + w.2 0) = 0
          rw [add_sub_add_comm, h1, h2]
          change -ClockPlane.cu + (pair 0 - pair 1) = 0
          rw [d', neg_add_cancel]
        · change mirror ClockPlane.cu (w.2 i) = _
          rw [h2]; change mirror ClockPlane.cu (pair (1 - i)) = _; rw [m]
          congr 1; revert i; decide
  have c : (turn^[n] (fun _ => x, pair)).2 = pair ∨ (turn^[n] (fun _ => x, pair)).2 = fun i => pair (1 - i) := by
    have := congrArg Prod.snd key
    by_cases e : Even n
    · rw [ite_eq_left e] at this; exact .inl this
    · rw [ite_eq_right e] at this; exact .inr this
  refine ⟨key, fun i => ?_, ?_, ?_⟩
  · rcases c with c | c <;> rw [c] <;> exact t _
  · rcases c with c | c <;> rw [c]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]; rfl
  · have := congrArg Prod.fst key
    rw [← sub_eq_zero, ← place_sub]
    change place (seen (turn^[n] (fun _ => x, pair))).1 = 0
    by_cases e : Even n
    · rw [key, ite_eq_left e]; exact (by decide +kernel : place 0 = 0)
    · rw [key, ite_eq_right e]; exact (by decide +kernel : place (-ClockPlane.cu) = 0)

/-- **What can be read changes at each tick.** -/
theorem small_changes (x : V) (n : ℕ) : seen (turn^[n + 1] (fun _ => x, pair)) ≠ seen (turn^[n] (fun _ => x, pair)) := by
  rw [(small_world x _).1, (small_world x _).1]
  have c := pair_facts.2.2.2.1
  by_cases e : Even n
  · rw [ite_eq_left e, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 e)]
    exact fun h => c (neg_eq_zero.1 (congrArg Prod.fst h))
  · rw [ite_eq_right e, ite_eq_left (by rw [Nat.even_add_one]; exact e)]
    exact fun h => c (neg_eq_zero.1 (congrArg Prod.fst h).symm)

/-- **One carrier alone is static**, if the sum of the carriers is kept: no difference of place, and the same carrier. -/
theorem one_is_static (x y c d : Fin 1 → V) (kept : ∑ i, d i = ∑ i, c i) : (∀ i j, y i - y j = x i - x j) ∧ d = c := by
  refine ⟨fun i j => by rw [Subsingleton.elim i j, sub_self, sub_self], funext fun i => ?_⟩
  rw [Subsingleton.elim i 0]; simpa using kept

/-! ## Four carriers to the corners -/

/-- The carrier to the corner `k` with a label. -/
def carrier (f : Fin 4 → Bool) (k : Fin 4) : V := if f k then own k else own k - ClockPlane.cu

def plusses (f : Fin 4 → Bool) : ℕ := (univ.filter fun k => f k = true).card

/-- **The sum of the carriers counts the labels.** -/
theorem sum_counts : ∀ f g : Fin 4 → Bool, ∑ k, carrier f k = ∑ k, carrier g k ↔ plusses f = plusses g := by decide +kernel

/-- **What a symmetric rule can do with the labels**, if the sum is kept. `g` is what comes out. It has each symmetry of the corners that `f` has. -/
theorem labels_can : ∀ f g : Fin 4 → Bool, plusses f = plusses g → (∀ i j, f ∘ Equiv.swap i j = f → g ∘ Equiv.swap i j = g) → g = f ∨ (plusses f = 2 ∧ g = fun k => !f k) := by decide +kernel

/-- **Two of each label can wait.** The reflection in the clock root keeps the sum and the places, changes the labels, and is back after two ticks. -/
theorem mixed_waits : ∀ f : Fin 4 → Bool, plusses f = 2 → (∀ k, mirror ClockPlane.cu (carrier f k) = carrier (fun k => !f k) k) ∧ ∑ k, carrier (fun k => !f k) k = ∑ k, carrier f k ∧
    (∀ k, place (carrier (fun k => !f k) k) = place (carrier f k)) ∧ (∀ k, carrier (fun k => !f k) k ∈ ticks) ∧ (fun k => !f k) ≠ f := by decide +kernel

/-- The reflection in the clock root commutes with all slice reflections, so it prefers no direction. -/
theorem flip_symmetric : ∀ r ∈ ticks, ∀ a ∈ sliceRoots, mirror ClockPlane.cu (mirror a r) = mirror a (mirror ClockPlane.cu r) := by decide +kernel

/-- Each label takes the still tick with that label. -/
def stillBy (r : V) : V := if pairing r ClockPlane.cu = 1 then RestTicks.stillTick else RestTicks.stillTick - ClockPlane.cu

/-- **Labels of both kinds can part in E8 and not in space**, by a symmetric rule. -/
theorem odd_hides : (∀ r ∈ ticks, stillBy r ∈ ticks ∧ place (stillBy r) = 0 ∧ ∀ a ∈ sliceRoots, stillBy (mirror a r) = mirror a (stillBy r)) ∧
    ∀ f : Fin 4 → Bool, plusses f ≠ 0 → plusses f ≠ 4 → ∃ i j, stillBy (carrier f i) - stillBy (carrier f j) ≠ 0 := by decide +kernel

/-- **With one label there is no way to wait.** `T` is the step of each carrier and `c` what the carriers become. The world is the places and the unnamed carriers. If any of it changes, each carrier goes to its own corner. -/
theorem uniform_must_open {T : V → V} (h : Same T) {c : Fin 4 → V} (fwd : ∀ i, Forward (c i)) (kept : ∑ i, c i = ∑ i, own i)
    (change : ¬ ((List.ofFn c).Perm (List.ofFn own) ∧ ∀ i j, T (own i) - T (own j) = 0)) : (∀ i, place (T (own i)) = corner i) ∧ (List.ofFn c).Perm (List.ofFn own) := by
  have p : (List.ofFn c).Perm (List.ofFn own) := by
    rw [own_facts.1]
    refine one_way _ (fun r hr => ?_) ?_
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hr; exact fwd i
    · rw [List.sum_ofFn, kept, ← List.sum_ofFn, own_facts.1]
  refine ⟨?_, p⟩
  have low : ∀ i, place (own i - ClockPlane.cu) = corner i := by decide +kernel
  rcases rules h with ⟨z, -, -, e⟩ | e | e
  · exact absurd ⟨p, fun i j => by rw [e, e, sub_self]⟩ change
  · exact fun i => by rw [e, own_facts.2.2.1]
  · exact fun i => by rw [e, low]

/-- **The world of four carriers of one label grows** under `move`: after `n` ticks each difference is `n` times that of the first step. -/
theorem uniform_grows (x : V) (n : ℕ) (i j : Fin 4) : (move^[n] (fun _ => x, own)).2 = own ∧ place ((move^[n] (fun _ => x, own)).1 i - (move^[n] (fun _ => x, own)).1 j) = (n : ℤ) • (corner i - corner j) := by
  induction n with
  | zero => exact ⟨rfl, by simp only [Function.iterate_zero, id]; rw [sub_self, Nat.cast_zero, zero_smul]; exact (by decide +kernel : place 0 = 0)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    change place ((_ + (move^[n] (fun _ => x, own)).2 i) - (_ + (move^[n] (fun _ => x, own)).2 j)) = _
    rw [ih.1, add_sub_add_comm, place_add, ih.2, place_sub, own_facts.2.2.1, own_facts.2.2.1]
    push_cast; rw [add_smul, one_smul]

end PMCosmology.ClosedStart
