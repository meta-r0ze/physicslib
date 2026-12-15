import ParticleSubstrate.ClassicalLimit
import E8Action.ClockAlignment

/-!
# What pairing and root reflections determine about collisions

Two fixed payloads have exactly two outgoing stream permutations: pass and
exchange. They have zero and two named stream reversals. They preserve the
payloads (including any carried channel labels), their total charge for ANY
charge readout, and commute with every simultaneous payload action, hence
with an admitted clock symmetry action. The one-packet phase gate extends
reversibly with either collision choice.

This is a complete enumeration only of FIXED-PAYLOAD TWO-PORT ROUTINGS.
It is not an enumeration of physical E8 collision successors. The tree has
no admitted map identifying the two native Boolean packets with two E8 roots,
their CarrierChannels labels and outgoing streams under root reflections.
The root reflections alone do not supply that admission or a collision cost.
SelectionSymmetry constrains an already supplied cost; it supplies neither
this cost nor a unique collision. Least reversal count would prefer pass,
but identifying that objective with collision Toll is not proved.

A norm-two root reflection explicitly realizes one exchange on an adjacent
root pair. Identity realizes pass. In contrast, reflecting each incoming
root in the other is NOT reversible: the ordered inputs (a,b) and (b,a)
collapse to the same pair. No native collision law is chosen here.
-/
noncomputable section
namespace ParticleAction.RootCollisionRoutes
open E8Action.ClockRing ParticleSubstrate.ClassicalLimit E8Action.ClockAlignment
open E8Action.SubstrateWeylRoots E8Substrate.Lattices

abbrev Ports (A : Type*) := Option A × Option A

def update {A : Type*} (exchangeCollision gate : Bool) (p : Ports A) : Ports A :=
  match p with
  | (some _,some _) => if exchangeCollision then (p.2,p.1) else p
  | (none,none) => p
  | _ => if gate then (p.2,p.1) else p

theorem update_involutive {A : Type*} (b g : Bool) : Function.Involutive (update (A := A) b g) := by
  rintro ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> cases g <;> rfl

def siteRule {A : Type*} (b g : Bool) : Equiv.Perm (Ports A) := (update_involutive (A := A) b g).toPerm _

/-- Include the existing marker dynamics: isolated packets flip the marker;
empty and double-occupied sites leave it unchanged. -/
def fullUpdate {A : Type*} (b g : Bool) (s : Ports A × Bool) : Ports A × Bool :=
  (update b g s.1,if s.1.1.isSome = s.1.2.isSome then s.2 else !s.2)

theorem full_involutive {A : Type*} (b g : Bool) : Function.Involutive (fullUpdate (A := A) b g) := by
  rintro ⟨⟨a,c⟩,m⟩
  cases a <;> cases c <;> cases b <;> cases g <;> cases m <;> rfl

def fullRule {A : Type*} (b g : Bool) : Equiv.Perm (Ports A × Bool) :=
  (full_involutive (A := A) b g).toPerm _

def erase {A : Type*} (s : Ports A × Bool) : ParticleSubstrate.ClassicalLimit.Site :=
  ((s.1.1.isSome,s.1.2.isSome),s.2)

/-- Both collision routings have EXACTLY the existing single-packet gate and
marker update, and project to the same native Boolean rule on every input. -/
theorem full_erases_native {A : Type*} (b g : Bool) (s : Ports A × Bool) :
    erase (fullUpdate b g s) =
      ParticleSubstrate.ClassicalLimit.explicitRule (if g then 4 else 1) false (erase s) := by
  rcases s with ⟨⟨a,c⟩,m⟩
  cases a <;> cases c <;> cases b <;> cases g <;> cases m <;> rfl

theorem stream_exchange_covariant {A : Type*} (b g : Bool) (p : Ports A) :
    update b g (p.2,p.1) = ((update b g p).2,(update b g p).1) := by
  rcases p with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> cases g <;> rfl

theorem single_reduction {A : Type*} (b g : Bool) (a : A) :
    update b g (some a,none) = if g then (none,some a) else (some a,none) := rfl

theorem payload_equivariant {A B : Type*} (w : A → B) (b g : Bool) (p : Ports A) :
    update b g (p.1.map w,p.2.map w) =
      ((update b g p).1.map w,(update b g p).2.map w) := by
  rcases p with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> cases g <;> rfl

/-- Instantiates with channel electric charge without importing ParticleAction upstream. -/
theorem charge_conserved {A : Type*} (q : A → ℚ) (b g : Bool) (p : Ports A) :
    ((update b g p).1.elim 0 q + (update b g p).2.elim 0 q) =
      p.1.elim 0 q + p.2.elim 0 q := by
  rcases p with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> cases g <;> simp [update,add_comm]

def exchangePorts : Equiv.Perm Bool := Equiv.swap false true

def reversals (r : Equiv.Perm Bool) : ℕ := ∑ d : Bool, if r d ≠ d then 1 else 0

theorem routing_complete : ∀ r : Equiv.Perm Bool, r = 1 ∨ r = exchangePorts := by decide +kernel

theorem routing_card : Fintype.card (Equiv.Perm Bool) = 2 := by decide +kernel

theorem routing_reversals : reversals 1 = 0 ∧ reversals exchangePorts = 2 := by decide +kernel

/-- A valid substrate reflection that swaps two distinct norm-two payloads. -/
theorem reflection_exchange_witness :
    pairing a a = 2 ∧ pairing (-b) (-b) = 2 ∧ pairing (a+b) (a+b) = 2 ∧
      reflectIn (a+b) a = -b ∧ reflectIn (a+b) (-b) = a := by decide +kernel

def mutualReflect (p : V × V) : V × V := (reflectIn p.2 p.1,reflectIn p.1 p.2)

theorem mutual_collision_collapse : a ≠ b ∧ mutualReflect (a,b) = mutualReflect (b,a) := by decide +kernel

theorem mutual_not_reversible : ¬ Function.Injective mutualReflect := by
  intro hi
  have he := congrArg Prod.fst (hi mutual_collision_collapse.2)
  exact mutual_collision_collapse.1 he

end ParticleAction.RootCollisionRoutes
