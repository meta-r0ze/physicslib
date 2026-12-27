import E8Action.JointStep
import E8Action.Machine.CarrierEvents
import PersistenceMechanics.ReversibleEncoding
import PersistenceMechanics.Requirements

/-!
# What a charge must hold when it hops

`JointStep` puts the direction in the node by hand. Is it forced, is it there already, and how small can it be?

**1. Six histories end alike** (`met`, `met_law`, `met_apart`). Take a place and a state of all links. For each of the six ways there is exactly one state before the hop that ends there: the charge one hop back, and its unit not yet written. All six obey one law of Gauss. After the hop the place, all links and the charge are the same for all six. `only_six`: there is no seventh.
* `field_blind`: so **no reading of the place and the links tells the way.** To infer the way from the field fails for each state of the field, also if all links in the world are read.
* `levels`: by Reversible Encoding what is held next to them has at least **six levels**. `machine_levels`: the same for each rule that loses nothing, has one register, and uses the six ways at one place. `six_do`: six are enough.

**2. Six levels or six dimensions?** Two amplitudes can differ and still overlap, so levels alone say nothing on dimensions. `record_forces` says it: if the hop writes its unit and the norm is kept, **the parts of any two ways are orthogonal**. No phase on a square is used, and no law for the field. The parts may read the place and the numbers on all links. So `Spin` is out also for these. `amplitude_levels`: so the register has six dimensions or more. `arrival_read`: and the way that was used can be read from it with certainty after the hop. So the register is the direction, up to a unitary at the place.

**What this uses.** One hop for each tick and no stay. One unit written on the link that was used, and the links kept. The norm. The parts change no other number on the links. Each of the six ways is used to come to one place with one state of the links. This last point is a premise and not a result: a rule in which all charges always go the same way merges nothing and needs no register.

**3. It is one end of a link** (`ends`, `dart`). A place and a way are the same as a link and one of its two ends. `swap_ends`: in these terms the hop of `JointStep` is **the charge goes to the other end of its link, and the number on this link changes by one.** It reads and writes one link and nothing else. Its inverse is the same act. So no store next to the link is needed, if a link can hold at which end the charge is.
* `link_gate`: the gate of one link with two ends and one number, as in `PersistenceMechanics.Execution.CompositeExecution.Link` (two ports and one shared register).
* `one_axis_two_ends`: a node owns three links, and each has two ends. This is where six comes from.

**It is not the sign of the number on the link.** `field_blind` says that no function of the numbers does it.

**Is it in the hardware?** `port_carrier`: the vector channel of a D₄ sector has eight addresses, and six of them are the six ways. The opposite address is the opposite way. The other two are the axis of rest, which no rule can move (`E8Transitions.AllAxes.rest_stays`). `ports_fit`: arrivals and departures together are twelve services, and one sector has sixteen. So **the addresses are there.** What is not there is a rule that says a charged record is on such an address. The repo moves carriers by them (`E8Transitions.AllAxes.three_axes`, `E8Action.NativeCarrierProtocol`), and in all of these the carrier is the reference and not the charge. It can also not be the address that carries the generation: only the vector class has the six ways (`E8Transitions.OwnRoute.relabel_breaks_clock`), and the generations use all three classes. So a charged record needs a second address.

**4. The count** (`counts`, `part_rank`).

| Space | Complex dimensions | Six orthogonal ways? |
| --- | --- | --- |
| `Spin` | 4 | No |
| The two walls, `Sites` | 8 | Room for six, not for six alike (`JointStep.sixfold`) |
| The way alone | 6 | Yes, and it has the free waves without spin |
| Way × spin of two | 12 | Yes, and it can move the spin (`PortCoin.spin_turns`) |
| Way × side × `Spin` (`JointStep.carries`) | 48 | Yes. The side is not needed: at `μ = 0` it does nothing |
| Way × side × `Sites` (`JointStep.carries_mass`) | 96 | Yes. The side is not needed: the coin can hold the mass (`PortCoin.phase_is_mass`) |

These are dimensions of amplitudes. They are not channels: a channel is an address that is served once for each refresh. `counts` gives no price.

`part_rank`: each of the six parts of `ForwardStep.walk` has the rank two. So six such parts need twelve dimensions, and `Spin` has four.

**Premises.** Those of `WholeRate`: a hop writes one unit, and the number of a link is a record that is kept.
-/

noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace E8Action.PortRegister
open JointStep PersistenceMechanics

/-! ## Six histories, one end -/

section histories
variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

/-- One hop along `a`: the place and all links. -/
def go (a : Way) (s : X × (Fin 3 → X → ℤ)) : X × (Fin 3 → X → ℤ) := (s.1 + hop d a, writes d a s.1 s.2)

/-- The state from which the hop `a` ends in `s`. -/
def before (a : Way) (s : X × (Fin 3 → X → ℤ)) : X × (Fin 3 → X → ℤ) := go d (JointStep.flip a) s

/-- **For each way there is a history that ends in `s`.** -/
theorem met (a : Way) (s : X × (Fin 3 → X → ℤ)) : go d a (before d a s) = s := by
  obtain ⟨x, m⟩ := s
  have h := writes_back d (JointStep.flip a) x m
  rw [JointStep.flip_flip] at h
  rw [before, go, go, h, hop_flip, neg_add_cancel_right]

/-- **All obey one law of Gauss.** -/
theorem met_law (a : Way) (s : X × (Fin 3 → X → ℤ)) (y : X) :
    (WholeRate.out d (before d a s).2 y - if y = (before d a s).1 then 1 else 0) = WholeRate.out d s.2 y - if y = s.1 then 1 else 0 := by
  simp only [before, go, writes_gauss, hop_flip, neg_add_cancel_right]
  split_ifs <;> ring

/-- They start at six places. -/
theorem met_apart (inj : Function.Injective (hop d)) (s : X × (Fin 3 → X → ℤ)) : Function.Injective fun a => before d a s := fun a b h => by
  have := inj (add_left_cancel (congrArg Prod.fst h))
  rw [← JointStep.flip_flip a, this, JointStep.flip_flip]

/-- **There is no seventh.** -/
theorem only_six (a : Way) (s t : X × (Fin 3 → X → ℤ)) (h : go d a t = s) : t = before d a s := by
  subst h
  obtain ⟨x, m⟩ := t
  simp only [before, go, writes_back, hop_flip, add_neg_cancel_right]

/-- **The place and all links do not tell the way.** -/
theorem field_blind (s : X × (Fin 3 → X → ℤ)) : ¬∃ f : X × (Fin 3 → X → ℤ) → Way, ∀ a, f (go d a (before d a s)) = a := by
  rintro ⟨f, h⟩
  have h0 := h (0, true)
  have h1 := h (0, false)
  rw [met] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

/-- **Six levels**, by Reversible Encoding. `m` is all that is held next to the place and the links. -/
theorem levels {M : Type*} [Fintype M] (s : X × (Fin 3 → X → ℤ)) (m : Way → M) (keep : Function.Injective (ReversibleEncoding.encode (fun a => go d a (before d a s)) m)) : 6 ≤ Fintype.card M := by
  classical
  have := ReversibleEncoding.levels_needed (fun a => go d a (before d a s)) m s (fun a => met d a s) keep
  simpa using this

/-- Six are enough. -/
theorem six_do (s : X × (Fin 3 → X → ℤ)) : Function.Injective (ReversibleEncoding.encode (fun a => go d a (before d a s)) id) := fun _ _ h => congrArg Prod.snd h

/-- **The same for a rule.** `R` is a register at the charge. If the rule merges nothing and there is one place and one state of the links that is reached by each of the six ways, `R` has six levels. -/
theorem machine_levels {R : Type*} [Fintype R] (inj : Function.Injective (hop d)) (F : (X × (Fin 3 → X → ℤ)) × R → (X × (Fin 3 → X → ℤ)) × R) (keep : Function.Injective F) (s : X × (Fin 3 → X → ℤ))
    (all : ∀ a, ∃ r, (F (before d a s, r)).1 = s) : 6 ≤ Fintype.card R := by
  choose r hr using all
  have : Function.Injective fun a => (F (before d a s, r a)).2 := fun a b h => by
    have e : F (before d a s, r a) = F (before d b s, r b) := Prod.ext ((hr a).trans (hr b).symm) h
    exact met_apart d inj s (congrArg Prod.fst (keep e))
  simpa using Fintype.card_le_of_injective _ this

/-- **Such a rule exists**: go the way that is held, and hold the way back. -/
theorem machine_runs (s : X × (Fin 3 → X → ℤ)) : let F : (X × (Fin 3 → X → ℤ)) × Way → (X × (Fin 3 → X → ℤ)) × Way := fun t => (go d t.2 t.1, JointStep.flip t.2)
    Function.Involutive F ∧ ∀ a, (F (before d a s, a)).1 = s := by
  refine ⟨fun t => ?_, fun a => met d a s⟩
  obtain ⟨⟨x, m⟩, a⟩ := t
  simp only [go, JointStep.flip_flip, writes_back, hop_flip, add_neg_cancel_right]

/-! ## Amplitudes -/

variable [Fintype X] {n : Type*} [Fintype n] [DecidableEq n] (A : Way → Matrix n n ℂ)

omit [DecidableEq n] in
/-- Two of the six histories end alike by one pair of hops only. -/
theorem one_pair (W : Wide d) (s : X × (Fin 3 → X → ℤ)) {a b : Way} (ab : a ≠ b) (c f : Way) : go d c (before d a s) = go d f (before d b s) ↔ c = a ∧ f = b := by
  constructor
  · intro h
    have p : hop d c - hop d f = hop d a - hop d b := by
      have := congrArg Prod.fst h
      simp only [go, before, hop_flip] at this
      have e : hop d c - hop d f = (s.1 + -hop d a + hop d c) - (s.1 + -hop d b + hop d f) + (hop d a - hop d b) := by abel
      rw [e, this, sub_self, zero_add]
    rcases W.2 a b ab c f p with r | ⟨rfl, rfl⟩
    · exact r
    · by_cases same : b = JointStep.flip a
      · subst same; exact ⟨JointStep.flip_flip a, rfl⟩
      · exfalso
        obtain ⟨x, m⟩ := s
        have ne (j : Fin 3) : d j ≠ 0 := fun h0 => by
          have := W.1 (show hop d (j, true) = hop d (j, false) by simp [hop, h0])
          exact absurd this (by simp)
        have q := congrArg Prod.snd h
        obtain ⟨i, u⟩ := a
        obtain ⟨j, v⟩ := b
        have ij : i ≠ j := by
          rintro rfl
          cases u <;> cases v <;> simp [JointStep.flip] at ab same
        have sl : i ≠ j := ij
        have na : d i ≠ 0 := ne i
        have nb : d j ≠ 0 := ne j
        have z (e : X) (ne : e ≠ 0) : ¬x + e = x := fun h => ne (by simpa using h)
        cases u <;> cases v <;> simp only [go, before, JointStep.flip, writes, hop, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at q
        · have := congrFun (congrFun q i) x
          simp [WholeRate.carry, ij, na, nb] at this
        · have := congrFun (congrFun q i) x
          simp [WholeRate.carry, ij, na, nb] at this
        · have := congrFun (congrFun q i) (x - d i)
          simp [WholeRate.carry, ij, na, nb, sub_eq_iff_eq_add] at this
        · have := congrFun (congrFun q i) (x - d i)
          simp [WholeRate.carry, ij, na, nb, sub_eq_iff_eq_add] at this
  · rintro ⟨rfl, rfl⟩
    rw [met, met]

omit [DecidableEq n] in
/-- `JointStep.sent_overlap` for two sets of parts. -/
theorem sent_two (A B : Way → Matrix n n ℂ) (x z : X) (m m' : Fin 3 → X → ℤ) (v w : n → ℂ) : ∑' s, star (sent d A x m v s) ⬝ᵥ sent d B z m' w s =
    ∑ a, ∑ b, if (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m') then star v ⬝ᵥ (((A a)ᴴ * B b) *ᵥ w) else 0 := by
  have t (a b : Way) : HasSum (fun s : X × (Fin 3 → X → ℤ) => star (if s = (x + hop d a, writes d a x m) then A a *ᵥ v else 0) ⬝ᵥ (if s = (z + hop d b, writes d b z m') then B b *ᵥ w else 0))
      (if (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m') then star v ⬝ᵥ (((A a)ᴴ * B b) *ᵥ w) else 0) := by
    have h := hasSum_single (x + hop d a, writes d a x m) (f := fun s : X × (Fin 3 → X → ℤ) => star (if s = (x + hop d a, writes d a x m) then A a *ᵥ v else 0) ⬝ᵥ (if s = (z + hop d b, writes d b z m') then B b *ᵥ w else 0))
      (fun s h => by simp only [h, ite_false, star_zero, zero_dotProduct])
    simp only [ite_true] at h
    by_cases k : (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m')
    · rw [ite_eq_left k] at h ⊢
      rwa [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    · rw [ite_eq_right k] at h ⊢
      rwa [dotProduct_zero] at h
  have : HasSum (fun s => star (sent d A x m v s) ⬝ᵥ sent d B z m' w s) (∑ a, ∑ b, if (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m') then star v ⬝ᵥ (((A a)ᴴ * B b) *ᵥ w) else 0) := by
    convert hasSum_sum fun a (_ : a ∈ univ) => hasSum_sum fun b (_ : b ∈ univ) => t a b using 1
    funext s
    rw [sent, sent, star_sum, sum_dotProduct]
    exact sum_congr rfl fun a _ => dotProduct_sum _ _ _
  exact this.tsum_eq

/-- **The record on the link forces six orthogonal parts.** `keep` is the norm of matter and links together. No phase is needed. The parts `P` may be other ones at each place and for each state of the numbers on the links. -/
theorem record_forces (P : X × (Fin 3 → X → ℤ) → Way → Matrix n n ℂ) (W : Wide d) (s : X × (Fin 3 → X → ℤ)) (keep : ∀ (p q : X × (Fin 3 → X → ℤ)) (v w : n → ℂ), p ≠ q → ∑' t, star (sent d (P p) p.1 p.2 v t) ⬝ᵥ sent d (P q) q.1 q.2 w t = 0) {a b : Way} (ab : a ≠ b) : (P (before d a s) a)ᴴ * P (before d b s) b = 0 := by
  refine ext_dot fun v w => ?_
  have h := keep (before d a s) (before d b s) v w fun e => ab (met_apart d W.1 s e)
  rw [sent_two] at h
  have k (c f : Way) : ((before d a s).1 + hop d c, writes d c (before d a s).1 (before d a s).2) = ((before d b s).1 + hop d f, writes d f (before d b s).1 (before d b s).2) ↔ c = a ∧ f = b := one_pair d W s ab c f
  simp only [k] at h
  rw [sum_eq_single a (fun c _ h => by simp [h]) (by simp), sum_eq_single b (fun f _ h => by simp [h]) (by simp)] at h
  simpa using h

/-- **The premise can be met**: six orthogonal parts keep it, as `JointStep.sixPart` does. -/
theorem record_kept (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (p q : X × (Fin 3 → X → ℤ)) (v w : n → ℂ) (pq : p ≠ q) : ∑' t, star (sent d A p.1 p.2 v t) ⬝ᵥ sent d A q.1 q.2 w t = 0 := by
  rw [sent_overlap]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split_ifs with h
  · by_cases ab : a = b
    · subst ab
      exact absurd ((only_six d a _ p rfl).trans ((congrArg (before d a) h).trans (only_six d a _ q rfl).symm)) pq
    · rw [o a b ab, zero_mulVec, dotProduct_zero]
  · rfl

/-- **So the register has six dimensions or more**, if there is one place and one state of the links that is reached by all six ways. -/
theorem amplitude_levels (P : X × (Fin 3 → X → ℤ) → Way → Matrix n n ℂ) (W : Wide d) (s : X × (Fin 3 → X → ℤ)) (keep : ∀ (p q : X × (Fin 3 → X → ℤ)) (v w : n → ℂ), p ≠ q → ∑' t, star (sent d (P p) p.1 p.2 v t) ⬝ᵥ sent d (P q) q.1 q.2 w t = 0) (used : ∀ a, P (before d a s) a ≠ 0) : 6 ≤ Fintype.card n := by
  have := enough_room (fun a => P (before d a s) a) (fun a b ab => record_forces d P W s keep ab) used
  simpa using this

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- **The way can be read after the hop.** There are six exclusive projections, and the one of `a` says yes to what came by `a` and no to the rest. -/
theorem arrival_read (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (one : ∑ a, (A a)ᴴ * A a = 1) : ∃ E : Way → Matrix n n ℂ, (∀ a, (E a)ᴴ = E a) ∧ ∑ a, E a = 1 ∧ (∀ a b, E a * E b = if a = b then E a else 0) ∧ ∀ a b, E a * A b = if a = b then A b else 0 := by
  obtain ⟨-, back, her, sq, sum⟩ := coin_and_shift A o one
  refine ⟨fun a => A a * (∑ d, A d)ᴴ, her, sum, sq, fun a b => ?_⟩
  conv_lhs => rw [back b]
  rw [← Matrix.mul_assoc, sq]
  split_ifs with h
  · subst h; exact (back a).symm
  · exact Matrix.zero_mul _

end histories

/-! ## One end of a link -/

section ends
variable {X : Type*} [AddCommGroup X] (d : Fin 3 → X)

/-- A place and a way: the link of the axis, and `false` for its start and `true` for its end. -/
def ends : X × Way ≃ (Fin 3 × X) × Bool where
  toFun s := if s.2.2 then ((s.2.1, s.1), false) else ((s.2.1, s.1 - d s.2.1), true)
  invFun l := if l.2 then (l.1.2 + d l.1.1, (l.1.1, false)) else (l.1.2, (l.1.1, true))
  left_inv s := by obtain ⟨x, j, b⟩ := s; cases b <;> simp
  right_inv l := by obtain ⟨⟨j, x⟩, b⟩ := l; cases b <;> simp

/-- **The hop is a change of the end**, on one link. -/
theorem swap_ends [DecidableEq X] {I : Type*} (s : All X I) : ends d ((swap d s).1.1, (swap d s).2.1) = ((ends d (s.1.1, s.2.1)).1, !(ends d (s.1.1, s.2.1)).2) ∧
    ∀ j y, (swap d s).1.2 j y = s.1.2 j y + if (j, y) = (ends d (s.1.1, s.2.1)).1 then (if (ends d (s.1.1, s.2.1)).2 then 1 else -1) else 0 := by
  obtain ⟨⟨x, m⟩, ⟨i, b⟩, c⟩ := s
  constructor
  · cases b <;> simp [ends, swap, JointStep.flip, hop, sub_eq_add_neg]
  · intro j y
    cases b <;> simp only [ends, swap, writes, WholeRate.carry, Equiv.coe_fn_mk, ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq]
    split_ifs <;> ring

/-- Two places that are one hop apart, in order. -/
def Dart := {p : X × X // ∃ a, p.2 = p.1 + hop d a}

/-- **The same as an ordered pair of neighbours**, if the six neighbours are six places. -/
def dart (inj : Function.Injective (hop d)) : X × Way ≃ Dart d :=
  Equiv.ofBijective (fun s => ⟨(s.1, s.1 + hop d s.2), s.2, rfl⟩) (by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      obtain ⟨p, q⟩ := Prod.mk.inj (congrArg Subtype.val h)
      simp only at p q
      subst p
      rw [inj (add_left_cancel q)]
    · rintro ⟨⟨x, y⟩, a, h⟩
      exact ⟨(x, a), Subtype.ext (Prod.ext rfl h.symm)⟩)

/-- The hop turns the pair round. -/
theorem dart_turns (inj : Function.Injective (hop d)) (x : X) (a : Way) : (dart d inj (x + hop d a, JointStep.flip a)).val = ((dart d inj (x, a)).val.2, (dart d inj (x, a)).val.1) := by
  change (x + hop d a, x + hop d a + hop d (JointStep.flip a)) = (x + hop d a, x)
  rw [hop_flip, add_neg_cancel_right]

/-- The gate of one link: a charge or none at each end, and the number between them. -/
def linkGate (s : Bool × ℤ × Bool) : Bool × ℤ × Bool := (s.2.2, s.2.1 - (if s.1 then 1 else 0) + (if s.2.2 then 1 else 0), s.1)

/-- **It is its own inverse**, it does nothing to an empty link, and for one charge it is the hop. -/
theorem link_gate : Function.Involutive linkGate ∧ (∀ n, linkGate (false, n, false) = (false, n, false)) ∧ (∀ n, linkGate (true, n, false) = (false, n - 1, true)) ∧ ∀ n, linkGate (false, n, true) = (true, n + 1, false) := by
  refine ⟨fun ⟨l, n, r⟩ => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> [skip; simp [linkGate]; simp [linkGate]; simp [linkGate]]
  cases l <;> cases r <;> simp [linkGate]

end ends

theorem one_axis_two_ends : Fintype.card Way = Fintype.card (Fin 3) * 2 := by decide

/-! ## The addresses of a channel -/

open CarrierEvents in
/-- The address of a way in the vector channel. -/
def portVector (a : Way) : Fin 4 → ℤ := Pi.single a.1.castSucc (if a.2 then 2 else -2)

open CarrierEvents in
/-- **Six of the eight vector addresses are the six ways**: the ones that are not on the axis of rest. -/
theorem port_carrier : (∀ a : Way, ∃ v : Carrier 0, vector v = portVector a) ∧ (∀ v : Carrier 0, vector v 3 = 0 ↔ ∃ a : Way, vector v = portVector a) ∧ ∀ a : Way, portVector (JointStep.flip a) = -portVector a := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Arrivals and departures fit in the two channels of one sector. This is a count and not an allocation. -/
theorem ports_fit : Fintype.card (Way × Bool) = 12 ∧ 12 ≤ E8Substrate.Channels.nu := by
  rw [E8Substrate.Channels.nu_eq]; decide

/-! ## The count -/

theorem counts : Fintype.card (Fin 4) = 4 ∧ Fintype.card ConcreteFermion.Sites = 8 ∧ Fintype.card Way = 6 ∧ Fintype.card (Way × Fin 2) = 12 ∧ Fintype.card ((Way × Fin 2) × Fin 4) = 48 ∧ Fintype.card ((Way × Fin 2) × ConcreteFermion.Sites) = 96 := by decide

open ConcreteFermion ForwardStep in
set_option maxHeartbeats 6400000 in
/-- `3 AᴴA` is a projection with the trace two. -/
theorem part_square (a : Way) : ((3 : ℂ) • ((walkPart a)ᴴ * walkPart a)) * ((3 : ℂ) • ((walkPart a)ᴴ * walkPart a)) = (3 : ℂ) • ((walkPart a)ᴴ * walkPart a) ∧ ((3 : ℂ) • ((walkPart a)ᴴ * walkPart a)).trace = 2 := by
  have a2 : ((√3 : ℝ) : ℂ)⁻¹ ^ 2 = 3⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b2 : ((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have cb : (starRingEnd ℂ) ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have ca : (starRingEnd ℂ) ((√3 : ℝ) : ℂ)⁻¹ = ((√3 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have c3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ 3
  have a3 : ((√3 : ℝ) : ℂ)⁻¹ ^ 3 = 3⁻¹ * ((√3 : ℝ) : ℂ)⁻¹ := by rw [pow_succ, a2]
  have a4 : ((√3 : ℝ) : ℂ)⁻¹ ^ 4 = 9⁻¹ := by rw [show 4 = 2 * 2 from rfl, pow_mul, a2]; norm_num
  have b3 : ((√2 : ℝ) : ℂ)⁻¹ ^ 3 = 2⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ := by rw [pow_succ, b2]
  have b4 : ((√2 : ℝ) : ℂ)⁻¹ ^ 4 = 4⁻¹ := by rw [show 4 = 2 * 2 from rfl, pow_mul, b2]; norm_num
  have I5 : Complex.I ^ 5 = Complex.I := by rw [show 5 = 4 + 1 from rfl, pow_succ, Complex.I_pow_four, one_mul]
  have I6 : Complex.I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]
  have I8 : Complex.I ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  obtain ⟨j, b⟩ := a
  have q (M : Spin) (h : M * Mᴴ * M = (1 / 3 : ℂ) • M) : ((3 : ℂ) • (Mᴴ * M)) * ((3 : ℂ) • (Mᴴ * M)) = (3 : ℂ) • (Mᴴ * M) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show Mᴴ * M * (Mᴴ * M) = Mᴴ * (M * Mᴴ * M) by simp only [Matrix.mul_assoc], h, Matrix.mul_smul, smul_smul]
    norm_num
  constructor
  · apply q
    simp only [walkPart, forward, back, mul_inv]
    generalize ((√3 : ℝ) : ℂ)⁻¹ = r at a2 a3 a4 ca ⊢
    generalize ((√2 : ℝ) : ℂ)⁻¹ = c at b2 b3 b4 cb ⊢
    fin_cases j <;> cases b <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_four, side, alpha, beta, gamma, ca, cb, c2, c3] <;> ring_nf <;>
      (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, I5, I6, I8, a2, b2, a3, b3, a4, b4]) <;> (try ring_nf) <;> (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, I5, I6, I8, a2, b2, a3, b3, a4, b4]) <;> (try ring)
  · simp only [walkPart, forward, back, mul_inv]
    generalize ((√3 : ℝ) : ℂ)⁻¹ = r at a2 a3 a4 ca ⊢
    generalize ((√2 : ℝ) : ℂ)⁻¹ = c at b2 b3 b4 cb ⊢
    fin_cases j <;> cases b <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, side, alpha, beta, gamma, ca, cb, c2, c3] <;> ring_nf <;>
      (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, I5, I6, I8, a2, b2, a3, b3, a4, b4]) <;> (try ring)

/-- **Each part of the walk has the rank two.** -/
theorem part_rank (a : Way) : (walkPart a).rank = 2 := by
  obtain ⟨sq, tr⟩ := part_square a
  have i : IsIdempotentElem (toLin' ((3 : ℂ) • ((walkPart a)ᴴ * walkPart a))) := by
    change toLin' _ * toLin' _ = _
    rw [Module.End.mul_eq_comp, ← toLin'_mul, sq]
  have t := (LinearMap.IsIdempotentElem.isProj_range _ i).trace
  rw [Matrix.trace_toLin'_eq, tr] at t
  have r : ((3 : ℂ) • ((walkPart a)ᴴ * walkPart a)).rank = 2 := by
    rw [Matrix.rank, ← Matrix.toLin'_apply']; exact_mod_cast t.symm
  rw [← Matrix.rank_conjTranspose_mul_self, ← r, Matrix.rank, Matrix.rank, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply', map_smul, LinearMap.range_smul _ _ (by norm_num)]

end E8Action.PortRegister
