import E8Action.Link.PortCoin
import E8Action.Link.PortRegister
import E8Transitions.Space

/-!
# The six ways are the six forward roots

This is E8 geometry. It says which roots the six ways of `E8Action.JointStep` are, and nothing about a charge.

* `port_roots`: the six ways are the six forward roots in spacetime, one for one. `rootEdge`: a place and a forward root are the same as an ordered pair of neighbours.
* `port_reflections`: the twelve slice roots are six reflections of them, and they keep the clock and all internal roots. `port_gram`: their pairings are `PortCoin.gram`.
* `port_opposite`: two opposite ways add up to `RestTicks.rest`.
* `inversion_moves_labels`: no map of the addresses turns all ways round and keeps the internal roots. `inversion_is`: with other labels there is one.
-/

noncomputable section
open Finset Matrix
namespace E8Transitions.PortRoots
open E8Substrate E8Substrate.Lattices E8Action E8Action.ClockRing E8Action.ClockAlignment RestTicks Space
open E8Action.JointStep E8Action.PortCoin E8Action.PortRegister

/-! ## The six ports in E8 -/

/-- The forward root of a way. -/
def port : Way → V
  | (0, true) => ![2, 2, 3, 4, 3, 2, 2, 1]
  | (0, false) => ![0, -1, -1, -2, -2, -2, -2, -1]
  | (1, true) => ![2, 2, 3, 4, 3, 2, 1, 1]
  | (1, false) => ![0, -1, -1, -2, -2, -2, -1, -1]
  | (2, true) => ![2, 2, 3, 4, 3, 2, 1, 0]
  | (2, false) => ![0, -1, -1, -2, -2, -2, -1, 0]

/-- **The six ways are the six forward roots**, one for one, and each root hops its way. -/
theorem port_roots : Function.Injective port ∧ (∀ r, r ∈ spacetimeTicks ↔ ∃ a, port a = r) ∧ ∀ a j, Space.place (port a) j = if j = a.1 then (if a.2 then 2 else -2) else 0 := by
  have inj : ∀ a b : Way, port a = port b → a = b := by decide +kernel
  have onto : ∀ r ∈ spacetimeTicks, ∃ a, port a = r := by decide +kernel
  have into : ∀ a : Way, port a ∈ spacetimeTicks := by decide +kernel
  exact ⟨fun a b => inj a b, fun r => ⟨onto r, by rintro ⟨a, rfl⟩; exact into a⟩, by decide +kernel⟩

/-- **A place and a forward root are a directed link.** -/
def rootEdge {X : Type*} [AddCommGroup X] (d : Fin 3 → X) (inj : Function.Injective (hop d)) : X × {r : V // r ∈ spacetimeTicks} ≃ Dart d :=
  (Equiv.prodCongrRight fun _ => (Equiv.ofBijective (fun a => (⟨port a, (port_roots.2.1 _).2 ⟨a, rfl⟩⟩ : {r : V // r ∈ spacetimeTicks}))
    ⟨fun _ _ h => port_roots.1 (congrArg Subtype.val h), fun r => by obtain ⟨a, h⟩ := (port_roots.2.1 r.1).1 r.2; exact ⟨a, Subtype.ext h⟩⟩).symm).trans (dart d inj)

/-- Opposite ways add up to rest, and to no other pair. -/
theorem port_opposite : ∀ a b : Way, port a + port b = rest ↔ b = JointStep.flip a := by decide +kernel

/-- **The pairings of the six roots are `PortCoin.gram`.** -/
theorem port_gram (a b : Way) : ((pairing (port a) (port b) : ℤ) : ℂ) = PortCoin.gram a b := by
  have h : ∀ a b : Way, pairing (port a) (port b) = if a = b then 2 else if a = JointStep.flip b then 0 else 1 := by decide +kernel
  rw [h, PortCoin.gram]; split_ifs <;> norm_num

/-- **The twelve slice roots are the six reflections `mir`.** They move no internal root, so they keep the labels, and they keep the clock. -/
theorem port_reflections : (∀ r : Fin 3 × Bool, ∃ d ∈ sliceRoots, ∀ a, port (mir (some r) a) = port a - pairing (port a) d • d) ∧
    (∀ d ∈ sliceRoots, ∃ r : Fin 3 × Bool, ∀ a, port (mir (some r) a) = port a - pairing (port a) d • d) ∧
    (∀ d ∈ sliceRoots, clockReading d = 0 ∧ ∀ x ∈ internalRoots, pairing x d = 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The inversion moves labels.** No additive map of the E8 addresses turns each way to its opposite and keeps the internal roots. -/
theorem inversion_moves_labels (g : V →+ V) (turns : ∀ a, g (port a) = port (JointStep.flip a)) : ¬∀ x ∈ internalRoots, g x = x := by
  intro keep
  have e : (2 : ℕ) • (![1, 0, 1, 1, 1, 1, 0, 0] : V) = port (1, true) + port (2, true) - port (0, true) - (2 : ℕ) • ![0, 1, 0, 0, 0, 0, 0, 0] - ![0, 0, 1, 0, 0, 0, 0, 0] - (2 : ℕ) • ![0, 0, 0, 1, 0, 0, 0, 0] - ![0, 0, 0, 0, 1, 0, 0, 0] := by decide +kernel
  have h := congrArg g e
  simp only [map_nsmul, map_sub, map_add, turns] at h
  rw [keep ![0, 1, 0, 0, 0, 0, 0, 0] (by decide +kernel), keep ![0, 0, 1, 0, 0, 0, 0, 0] (by decide +kernel), keep ![0, 0, 0, 1, 0, 0, 0, 0] (by decide +kernel), keep ![0, 0, 0, 0, 1, 0, 0, 0] (by decide +kernel)] at h
  have c := congrFun h 1
  have v : (port (JointStep.flip (1, true)) + port (JointStep.flip (2, true)) - port (JointStep.flip (0, true)) - (2 : ℕ) • ![0, 1, 0, 0, 0, 0, 0, 0] - ![0, 0, 1, 0, 0, 0, 0, 0] - (2 : ℕ) • ![0, 0, 0, 1, 0, 0, 0, 0] - ![0, 0, 0, 0, 1, 0, 0, 0] : V) 1 = -3 := by decide +kernel
  rw [v, Pi.smul_apply, nsmul_eq_mul] at c
  push_cast at c; omega

/-- An inversion of space that is a symmetry of E8. -/
def inversion : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, 0, 0, -1, 0, 0; 1, 1, -1, 0, 0, -1, 0, 0; 2, 0, -1, 0, 0, -1, 0, 0; 2, 0, -2, 1, 0, -2, 0, 0; 1, 0, -1, 0, 1, -2, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1]

/-- **With other labels it is there.** It keeps all pairings and turns the six ways round. It keeps `12` of the `24` internal roots. -/
theorem inversion_is : inversionᵀ * Lattices.gram * inversion = Lattices.gram ∧ (∀ a, inversion *ᵥ port a = port (JointStep.flip a)) ∧ (internalRoots.filter fun x => inversion *ᵥ x = x).length = 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end E8Transitions.PortRoots
