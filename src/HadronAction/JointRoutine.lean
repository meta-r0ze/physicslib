import ParticleAction.QuarkRoutine

/-!
# The parts of a whole on one clock

`ParticleAction.QuarkRoutine` counts the ticks of one quark. Here the parts of a whole go together.

* The clock is one. A joint step takes the time of its slowest part.
* Nothing is lost. A joint routine is a permutation of the joint states.
* **No push comes from outside**, so each step keeps the total of the whole (`Joint.kept`). A state is the part of the packet in spacetime (`at4`), and the total is the sum over the parts.

**1. u and d are mirror images in time** (`mirror`). Turn the time axis of u and run the step back: this is a step of d, with the same ticks. So each joint routine of the proton gives one of the neutron with the same ticks, and the reverse (`nucleon_ticks`).
**So no count of ticks over all states can tell the proton from the neutron.** For one total with a time part the two do not
have the same ticks (`tools/joint_routines.py`: `344` and `633`), and a whole keeps its total. But at rest the total is forced, and it is opposite for the two (`RestTotal.nucleon_rest`). So they are equal there too. Electricity does not make the difference: `ElectricSplit`.

**2. Light quarks are even and the strange quark is odd** (`even`, `odd`). Each part of a state of u or d along an axis is even, and of s it is odd.

| Whole | Its total | Theorem |
| --- | --- | --- |
| Pion | Can be zero | `pion_zero` |
| Kaon | **Never zero** | `kaon_not_zero` |
| Nucleon | Never zero | `nucleon_not_zero` |
| Λ | Never zero: odd along time | `lambda_odd` |

So a kaon is not a pion with a heavier part. A pion can close its total and a kaon can not. No price follows from this yet.

The least ticks for each whole are in `tools/joint_routines.py`.
-/

namespace HadronAction.JointRoutine
open ParticleAction ParticleAction.MassHop ParticleAction.StrangeLine E8Constants.PacketGaugeActions ParticleSubstrate.ClockSymmetry
open Finset

/-! ## The rule for any three parts -/

section general
variable {A : Type*} [AddCommGroup A] {S₁ S₂ S₃ T₁ T₂ T₃ : Set A} {R₁ R₂ R₃ Q₁ Q₂ Q₃ : A → A → ℕ → Prop}

/-- A joint routine of three parts on one clock. -/
structure Joint (S₁ S₂ S₃ : Set A) (R₁ R₂ R₃ : A → A → ℕ → Prop) where
  next : Equiv.Perm (S₁ × S₂ × S₃)
  time : S₁ × S₂ × S₃ → ℕ
  step : ∀ x, ∃ a b c, R₁ x.1 (next x).1 a ∧ R₂ x.2.1 (next x).2.1 b ∧ R₃ x.2.2 (next x).2.2 c ∧ time x = max a (max b c)
  kept : ∀ x, ((next x).1 + (next x).2.1 + (next x).2.2 : A) = x.1 + x.2.1 + x.2.2

/-- **All parts stay where they are.** This is a joint routine if each part can stay. -/
theorem Joint.stay (h₁ : ∀ x ∈ S₁, ∃ n, R₁ x x n) (h₂ : ∀ x ∈ S₂, ∃ n, R₂ x x n) (h₃ : ∀ x ∈ S₃, ∃ n, R₃ x x n) :
    Nonempty (Joint S₁ S₂ S₃ R₁ R₂ R₃) := by
  choose a ha using h₁
  choose b hb using h₂
  choose c hc using h₃
  exact ⟨⟨1, fun x => max (a _ x.1.2) (max (b _ x.2.1.2) (c _ x.2.2.2)),
    fun x => ⟨_, _, _, ha _ x.1.2, hb _ x.2.1.2, hc _ x.2.2.2, rfl⟩, fun _ => rfl⟩⟩

/-- `f` turns the steps of a part round. -/
def Turns (f : A ≃+ A) (S T : Set A) (R Q : A → A → ℕ → Prop) : Prop := (∀ x, x ∈ S ↔ f x ∈ T) ∧ ∀ x y n, R x y n → Q (f y) (f x) n

/-- **The mirror image of a joint routine**: the inverse update, with the same ticks. -/
def Joint.turn (J : Joint S₁ S₂ S₃ R₁ R₂ R₃) (f : A ≃+ A) (h₁ : Turns f S₁ T₁ R₁ Q₁) (h₂ : Turns f S₂ T₂ R₂ Q₂) (h₃ : Turns f S₃ T₃ R₃ Q₃) :
    Joint T₁ T₂ T₃ Q₁ Q₂ Q₃ :=
  let e : S₁ × S₂ × S₃ ≃ T₁ × T₂ × T₃ := (f.toEquiv.subtypeEquiv h₁.1).prodCongr ((f.toEquiv.subtypeEquiv h₂.1).prodCongr (f.toEquiv.subtypeEquiv h₃.1))
  { next := (e.symm.trans J.next.symm).trans e
    time := fun t => J.time (J.next.symm (e.symm t))
    step := by
      intro t
      obtain ⟨x, rfl⟩ := e.surjective t
      obtain ⟨y, rfl⟩ := J.next.surjective x
      obtain ⟨a, b, c, ha, hb, hc, ht⟩ := J.step y
      refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
      · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h₁.2 _ _ _ ha
      · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h₂.2 _ _ _ hb
      · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h₃.2 _ _ _ hc
      · simp only [Equiv.symm_apply_apply]; exact ht
    kept := by
      intro t
      obtain ⟨x, rfl⟩ := e.surjective t
      obtain ⟨y, rfl⟩ := J.next.surjective x
      have k := congrArg f (J.kept y)
      simp only [map_add] at k
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact k.symm }

/-- The total of the ticks does not change. -/
theorem Joint.turn_total [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype T₁] [Fintype T₂] [Fintype T₃] (J : Joint S₁ S₂ S₃ R₁ R₂ R₃) (f : A ≃+ A)
    (h₁ : Turns f S₁ T₁ R₁ Q₁) (h₂ : Turns f S₂ T₂ R₂ Q₂) (h₃ : Turns f S₃ T₃ R₃ Q₃) : ∑ t, (J.turn f h₁ h₂ h₃).time t = ∑ x, J.time x := by
  unfold Joint.turn
  exact (Equiv.sum_comp ((Equiv.symm _).trans J.next.symm) J.time)

end general

/-! ## The quarks -/

/-- The part of a packet in spacetime: time first. -/
def at4 (p : E8Action.ClockRing.V) : ℤ × ℤ × ℤ × ℤ := (chart p 0, chart p 1, chart p 2, chart p 3)

/-- The states of a left channel. -/
def states (g : Fin 3) (cL : Channels) : List (ℤ × ℤ × ℤ × ℤ) := (packets g cL).map at4

/-- All its steps: from, to, ticks. -/
def moves (g : Fin 3) (cL cR : Channels) : List ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) × ℕ) :=
  (packets g cL).flatMap fun p => (branchesC g cL cR p).flatMap fun r => ((linkRoots g cL cR).filter fun r' => p + r - r' ∈ packets g cL).map fun r' => (at4 p, at4 (p + r - r'), ticks r r')

/-- Turn the axis of time. -/
def turnTime : (ℤ × ℤ × ℤ × ℤ) ≃+ (ℤ × ℤ × ℤ × ℤ) := (AddEquiv.neg ℤ).prodCongr (AddEquiv.refl _)

abbrev upL (c : Fin 3) : Channels := .inl (c, 0)
abbrev upR (c : Fin 3) : Channels := .inr (.inl (c, 0))
abbrev downL (c : Fin 3) : Channels := .inl (c, 1)
abbrev downR (c : Fin 3) : Channels := .inr (.inl (c, 1))

theorem states_turn : ∀ c : Fin 3, (∀ x ∈ states 1 (upL c), (-x.1, x.2) ∈ states 1 (downL c)) ∧ ∀ x ∈ states 1 (downL c), (-x.1, x.2) ∈ states 1 (upL c) := by decide +kernel

/-- **u and d are mirror images in time.** -/
theorem mirror : ∀ c : Fin 3, (∀ m ∈ moves 1 (upL c) (upR c), ((-m.2.1.1, m.2.1.2), (-m.1.1, m.1.2), m.2.2) ∈ moves 1 (downL c) (downR c)) ∧
    ∀ m ∈ moves 1 (downL c) (downR c), ((-m.2.1.1, m.2.1.2), (-m.1.1, m.1.2), m.2.2) ∈ moves 1 (upL c) (upR c) := by decide +kernel

/-- The states of a light quark: `false` is u and `true` is d. -/
def light (d : Bool) (c : Fin 3) : Set (ℤ × ℤ × ℤ × ℤ) := {x | x ∈ states 1 (.inl (c, if d then 1 else 0))}

instance (d : Bool) (c : Fin 3) : DecidablePred (· ∈ light d c) := fun x => inferInstanceAs (Decidable (x ∈ states 1 _))
instance (d : Bool) (c : Fin 3) : Fintype (light d c) := Fintype.ofFinset (states 1 (.inl (c, if d then 1 else 0))).toFinset fun x => by simp [light]

def lightStep (d : Bool) (c : Fin 3) (x y : ℤ × ℤ × ℤ × ℤ) (n : ℕ) : Prop :=
  (x, y, n) ∈ moves 1 (.inl (c, if d then 1 else 0)) (.inr (.inl (c, if d then 1 else 0)))

theorem light_turns (d : Bool) (c : Fin 3) : Turns turnTime (light d c) (light (!d) c) (lightStep d c) (lightStep (!d) c) := by
  have e (x : ℤ × ℤ × ℤ × ℤ) : turnTime x = (-x.1, x.2) := rfl
  constructor
  · intro x
    rw [e]
    cases d
    · exact ⟨(states_turn c).1 x, fun h => by have k := (states_turn c).2 _ h; rwa [neg_neg] at k⟩
    · exact ⟨(states_turn c).2 x, fun h => by have k := (states_turn c).1 _ h; rwa [neg_neg] at k⟩
  · intro x y n h
    rw [e, e]
    cases d
    · exact (mirror c).1 _ h
    · exact (mirror c).2 _ h

/-- Three light quarks, one of each colour. -/
abbrev Light3 (a b c : Bool) := Joint (light a 0) (light b 1) (light c 2) (lightStep a 0) (lightStep b 1) (lightStep c 2)

theorem light_stays : ∀ c : Fin 3, ∀ s : Fin 2, ∀ x ∈ states 1 (.inl (c, s)),
    ∃ m ∈ moves 1 (.inl (c, s)) (.inr (.inl (c, s))), m.1 = x ∧ m.2.1 = x := by decide +kernel

/-- **Three light quarks do have a joint routine.** -/
theorem light_routine (a b c : Bool) : Nonempty (Light3 a b c) := by
  have k (d : Bool) (c : Fin 3) : ∀ x ∈ light d c, ∃ n, lightStep d c x x n := fun x hx => by
    obtain ⟨⟨u, v, n⟩, hm, a, b⟩ := light_stays c _ x hx
    obtain rfl : u = x := a
    obtain rfl : v = u := b
    exact ⟨n, hm⟩
  exact Joint.stay (k a 0) (k b 1) (k c 2)

/-- **No count of ticks over all states tells the proton (uud) from the neutron (ddu).** What one can do in `N` ticks in all, the other can too. -/
theorem nucleon_ticks (N : ℕ) : (∃ J : Light3 false false true, ∑ x, J.time x = N) ↔ ∃ J : Light3 true true false, ∑ x, J.time x = N := by
  constructor
  · rintro ⟨J, h⟩
    exact ⟨J.turn turnTime (light_turns false 0) (light_turns false 1) (light_turns true 2), (J.turn_total ..).trans h⟩
  · rintro ⟨J, h⟩
    exact ⟨J.turn turnTime (light_turns true 0) (light_turns true 1) (light_turns false 2), (J.turn_total ..).trans h⟩

/-! ## The total -/

/-- **Light quarks are even**, and half of the sum of the parts is odd. -/
theorem even : ∀ c : Fin 3, ∀ s : Fin 2, ∀ x ∈ states 1 (.inl (c, s)), x.1 % 2 = 0 ∧ (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 4 = 2 := by decide +kernel

/-- **The strange quark is odd** along each axis. -/
theorem odd : ∀ c : Fin 3, ∀ x ∈ states 0 (.inl (c, 1)), x.1 % 2 = 1 ∧ x.2.1 % 2 = 1 ∧ x.2.2.1 % 2 = 1 ∧ x.2.2.2 % 2 = 1 := by decide +kernel

/-- A pion can have the total zero. An antiquark has the opposite packets. -/
theorem pion_zero : ∀ c : Fin 3, ∃ x ∈ states 1 (upL c), ∃ y ∈ states 1 (downL c), x - y = 0 := by decide +kernel

/-- **A kaon can not.** -/
theorem kaon_not_zero (c c' : Fin 3) (s : Fin 2) {x y : ℤ × ℤ × ℤ × ℤ} (hx : x ∈ states 1 (.inl (c, s))) (hy : y ∈ states 0 (.inl (c', 1))) : x - y ≠ 0 := by
  intro h
  have a := (even c s x hx).1
  have b := (odd c' y hy).1
  rw [sub_eq_zero.1 h] at a
  omega

/-- Three light quarks can not. -/
theorem nucleon_not_zero (c : Fin 3 → Fin 3) (s : Fin 3 → Fin 2) {x y z : ℤ × ℤ × ℤ × ℤ} (hx : x ∈ states 1 (.inl (c 0, s 0))) (hy : y ∈ states 1 (.inl (c 1, s 1)))
    (hz : z ∈ states 1 (.inl (c 2, s 2))) : x + y + z ≠ 0 := by
  intro h
  have a := (even _ _ x hx).2
  have b := (even _ _ y hy).2
  have d := (even _ _ z hz).2
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h
  omega

/-- The total of Λ is odd along time. -/
theorem lambda_odd (c : Fin 3 → Fin 3) {x y z : ℤ × ℤ × ℤ × ℤ} (hx : x ∈ states 1 (upL (c 0))) (hy : y ∈ states 1 (downL (c 1))) (hz : z ∈ states 0 (.inl (c 2, 1))) :
    (x + y + z).1 % 2 = 1 := by
  have a := (even _ _ x hx).1
  have b := (even _ _ y hy).1
  have d := (odd _ z hz).1
  simp only [Prod.fst_add]
  omega

end HadronAction.JointRoutine
