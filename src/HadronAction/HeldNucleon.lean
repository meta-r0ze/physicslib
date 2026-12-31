import HadronAction.NucleonInterface
import E8Action.ColourSinglet
import PersistenceMechanics.HeldRecord

/-!
# The nucleon as a held record

`NucleonInterface` takes the record of a part, and that of the whole, as arguments. This module reads the test `PersistenceMechanics.HeldRecord.Held` on the states and the updates that are there.

**1. Each part is held** (`part_held`, `slot_held`). The state is the light mode of `MovingRecord`, with which each slot starts (`slot_state`). The update is its generator, and the pair is the two walls. What it needs is that the light mass is not zero.

**2. Side by side they are no whole** (`no_whole`). If each quark has its own colour, no exchange of colours turns this state at one rate. So three held parts do not make a held whole.

**3. The singlet is held, against each way to split it** (`singlet_held`). The update is the exchange of the colours of two quarks, summed over the three pairs. The singlet turns at the rate `−3`. Cut out any part of its six colour orders: what is left does not turn at one rate.

**4. The whole** (`nucleon_held`). Put the three parts and the colours in one update: the generators of the parts and the exchange with the strength `c`. **Then the nucleon is one held record**, with the rate `E₀ + E₁ + E₂ − 3c`. It is held as a whole by its colours, exactly if `c` is not zero (`needs_exchange`), and by the walls of each part. It is the same for the proton and the neutron.

**What is missing.** The strength `c` is put in. At one place it is the same rate for all states that are there (`HadronAction.CommonRate`). And `PairExchange` says that neither the cover nor the permutation of the colours supplies one. The price of a spin flip does not give it either (`HadronAction.ColourSpin`). So the rate is not the mass of the nucleon, and no row is read here.
-/

noncomputable section
namespace HadronAction.HeldNucleon
open Matrix PersistenceMechanics.HeldRecord E8Action.Execution.MovingRecord E8Action.ColourSinglet HadronSubstrate NucleonInterface

/-! ## 1. A part -/

/-- The first wall. -/
def firstWall (i : Fin 2) : Bool := decide (i = 0)

/-- **A light record passes the test**, if its mass is not zero. -/
theorem part_held (q : LightParams) : Held (recordGenerator q.ε q.m) (lightEnergy q.ε q.m) (lightMode q.ε q.m) firstWall where
  there := fun h => (lightMode_both q.ε q.m q.hm).1 (congrFun h 0)
  turns := light_mode q.ε q.m
  joined := fun h => by
    have := congrFun h 1
    simp [recordGenerator, PersistenceMechanics.UnitaryPillars.generator, cut, firstWall, lightMode, mulVec, dotProduct, q.hm] at this

/-- Each slot of the nucleon starts with this state. -/
theorem slot_state (n : Nucleon) (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ) (i : Fin 3) : (atTick n q τ hτ 0 i).2 = lightMode (q (n.content i)).ε (q (n.content i)).m := rfl

theorem slot_held (n : Nucleon) (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ) (i : Fin 3) :
    Held (recordGenerator (q (n.content i)).ε (q (n.content i)).m) (lightEnergy (q (n.content i)).ε (q (n.content i)).m) (atTick n q τ hτ 0 i).2 firstWall := part_held _

/-! ## 2. The colours -/

/-- The colours of the three quarks. -/
abbrev Colours := Fin 3 × Fin 3 × Fin 3

/-- **Two quarks exchange their colours**, for each of the three pairs. -/
def exchange : Matrix Colours Colours ℂ := of fun x y =>
  (if y = (x.2.1, x.1, x.2.2) then 1 else 0) + (if y = (x.1, x.2.2, x.2.1) then 1 else 0) + (if y = (x.2.2, x.2.1, x.1) then 1 else 0)

theorem exchange_apply (φ : Colours → ℂ) (a b c : Fin 3) : (exchange *ᵥ φ) (a, b, c) = φ (b, a, c) + φ (a, c, b) + φ (c, b, a) := by
  simp [exchange, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- The singlet. -/
def singlet : Colours → ℂ := fun x => eps3 x.1 x.2.1 x.2.2

theorem singlet_turns : exchange *ᵥ singlet = (-3 : ℂ) • singlet := by
  funext ⟨a, b, c⟩
  rw [exchange_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [singlet, eps3] <;> norm_num

/-- **The singlet is held against each split**: `s` is any set of colour orders with some of the singlet in it and some outside. -/
theorem singlet_held {s : Colours → Bool} (some_in : cut s singlet ≠ 0) (some_out : cut s singlet ≠ singlet) : Held exchange (-3) singlet s where
  there := fun h => some_in (by rw [h]; funext i; simp [cut])
  turns := singlet_turns
  joined := fun h => by
    have e := congrFun h (0, 1, 2)
    have b (x : Colours) : cut s singlet x = if s x then singlet x else 0 := rfl
    simp only [exchange_apply, Pi.smul_apply, smul_eq_mul, b, singlet, eps3] at e
    have all : s (1, 0, 2) = s (0, 1, 2) ∧ s (0, 2, 1) = s (0, 1, 2) ∧ s (2, 1, 0) = s (0, 1, 2) := by
      cases h0 : s (0, 1, 2) <;> cases h1 : s (1, 0, 2) <;> cases h2 : s (0, 2, 1) <;> cases h3 : s (2, 1, 0) <;> simp [h0, h1, h2, h3] at e ⊢ <;> norm_num at e
    have e' := congrFun h (1, 0, 2)
    simp only [exchange_apply, Pi.smul_apply, smul_eq_mul, b, singlet, eps3, all.1] at e'
    have more : s (1, 2, 0) = s (0, 1, 2) ∧ s (2, 0, 1) = s (0, 1, 2) := by
      cases h0 : s (0, 1, 2) <;> cases h1 : s (1, 2, 0) <;> cases h2 : s (2, 0, 1) <;> simp [h0, h1, h2] at e' ⊢ <;> norm_num at e'
    cases h0 : s (0, 1, 2)
    · refine some_in (funext fun x => ?_)
      obtain ⟨a, b, c⟩ := x
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cut, singlet, eps3, all, more, h0]
    · refine some_out (funext fun x => ?_)
      obtain ⟨a, b, c⟩ := x
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cut, singlet, eps3, all, more, h0]

/-- Each quark with a colour of its own. -/
def apart : Colours → ℂ := Pi.single (0, 1, 2) 1

/-- **Three quarks side by side are no whole.** The exchange does not turn them at one rate. -/
theorem no_whole (z : ℂ) (s : Colours → Bool) : ¬Held exchange z apart s := fun h => by
  have := congrFun h.turns (1, 0, 2)
  simp [exchange_apply, apart] at this

/-! ## 3. The whole -/

section whole
variable (n : Nucleon) (q : Quark → LightParams) (c : ℝ)

/-- The generator of the part in a slot, its state and its rate. -/
def gen (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := recordGenerator (q (n.content i)).ε (q (n.content i)).m
def mode (i : Fin 3) : Fin 2 → ℂ := lightMode (q (n.content i)).ε (q (n.content i)).m
def energy (i : Fin 3) : ℂ := lightEnergy (q (n.content i)).ε (q (n.content i)).m

/-- The walls of the three parts, and their colours. -/
abbrev Whole := Fin 2 × Fin 2 × Fin 2 × Colours

/-- The update of the whole, as a generator. -/
def total : Matrix Whole Whole ℂ := both (gen n q 0) (both (gen n q 1) (both (gen n q 2) ((c : ℂ) • exchange)))

/-- The nucleon. -/
def state : Whole → ℂ := pair (mode n q 0) (pair (mode n q 1) (pair (mode n q 2) singlet))

def rate : ℂ := energy n q 0 + (energy n q 1 + (energy n q 2 + c * -3))

theorem one_part (i : Fin 3) : Held (gen n q i) (energy n q i) (mode n q i) firstWall := part_held _

theorem coloured {c : ℝ} (hc : c ≠ 0) {s : Colours → Bool} (some_in : cut s singlet ≠ 0) (some_out : cut s singlet ≠ singlet) : Held ((c : ℂ) • exchange) (c * -3) singlet s where
  there := (singlet_held some_in some_out).there
  turns := by rw [smul_mulVec, singlet_turns, smul_smul]
  joined := fun h => (singlet_held some_in some_out).joined (by
    rw [smul_mulVec, ← smul_smul] at h
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hc) h)

/-- **The nucleon is one held record**, by its colours: any split of the singlet. -/
theorem nucleon_held (hc : c ≠ 0) {s : Colours → Bool} (some_in : cut s singlet ≠ 0) (some_out : cut s singlet ≠ singlet) : Held (total n q c) (rate n q c) (state n q) fun x => s x.2.2.2 := by
  have a := one_part n q
  exact (((coloured hc some_in some_out).right (a 2).there (a 2).turns).right (a 1).there (a 1).turns).right (a 0).there (a 0).turns

/-- There is such a split: does the first quark have the first colour? -/
theorem split : cut (fun x : Colours => decide (x.1 = 0)) singlet ≠ 0 ∧ cut (fun x : Colours => decide (x.1 = 0)) singlet ≠ singlet :=
  ⟨fun h => by have := congrFun h (0, 1, 2); simp [cut, singlet, eps3] at this, fun h => by have := congrFun h (1, 2, 0); simp [cut, singlet, eps3] at this⟩

/-- **Without the exchange the colours hold nothing.** -/
theorem needs_exchange (s : Colours → Bool) : ¬Held (total n q 0) (rate n q 0) (state n q) fun x => s x.2.2.2 := fun h => h.joined (by
  have a := one_part n q
  have k : cut (fun x : Whole => s x.2.2.2) (state n q) = pair (mode n q 0) (pair (mode n q 1) (pair (mode n q 2) (cut s singlet))) := by
    funext x; simp only [cut, state, pair]; split_ifs <;> simp
  rw [k, total, both_pair, both_pair, both_pair, (a 0).turns, (a 1).turns, (a 2).turns]
  funext x
  simp [pair, rate]; ring)

/-- And by the walls of the first part. The other two are the same. -/
theorem held_by_walls : Held (total n q c) (rate n q c) (state n q) fun x => firstWall x.1 := by
  have a := one_part n q
  have s0 : singlet ≠ 0 := fun h => split.1 (by rw [h]; funext i; simp [cut])
  have t : ((c : ℂ) • exchange) *ᵥ singlet = (c * -3 : ℂ) • singlet := by rw [smul_mulVec, singlet_turns, smul_smul]
  have h2 := (a 2).left s0 t
  have h1 := (a 1).left h2.there h2.turns
  exact (a 0).left h1.there h1.turns
end whole

end HadronAction.HeldNucleon
