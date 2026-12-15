import ParticleAction.Transfer.InCycleEvent
import ParticleAction.CompanionHeavyFlip
import PersistenceMechanics.Execution.InducedWhole

/-! Endpoint words on omitted classes 0 and 2. The controls and the
choice of whether to decode the companion are explicit inputs. -/
namespace ParticleAction.Transfer.FirstTransfer
open ControlledGluedRegister CompanionHeavyFlip InCycleEvent ProtocolInventory
open E8Action.GluedRegister E8Constants.PacketGaugeActions
open PersistenceMechanics.ReversibleEncoding

/-- The companion transport on a supplied diagonal glued pair. -/
theorem diagonal_shift (x : Fin 3) (k : Fin 8) :
    runGenerationShift (frame x k, frame x k) =
      (frame (x+1+1) k, frame (x+1+1) k) := by
  obtain ⟨i,hi⟩ := frame_carrier x k
  rw [hi, generation_word_glued, ← hi, frame_succ, frame_succ]

/-- One inverse triality step on each local record. -/
def shiftBoth (p : State) : State :=
  (runGenerationShift p.1, triality (triality p.2))

theorem shift_pack (g : Fin 3) (c : Channels) (a k : Fin 8) :
    shiftBoth (pack g c a k) = pack (g-1) c a k := by
  have h : ∀ i : Fin 3, ∀ b, wallClass i b + 1 + 1 = wallClass (i-1) b := by decide
  simp only [shiftBoth, pack, generation_shift_encode, frame_succ, h]

/-- The comparison path changes only the weak sign. -/
def stay (p : State) : State := (runLabelAntipode p.1, p.2)

theorem stay_pack (g : Fin 3) (c : Channels) (a k : Fin 8) (hc : active c = true) :
    stay (pack g c a k) = pack g (flipWeak c) a k := by
  simp only [stay, pack, label_word_active g c a hc, weak_active]

theorem endpoints (c : Channels) (a k : Fin 8) (hc : active c = true) :
    shiftBoth (stay (pack 0 c a k)) = pack 2 (flipWeak c) a k ∧
    shiftBoth (shiftBoth (stay (pack 2 c a k))) = pack 0 (flipWeak c) a k := by
  rw [stay_pack _ _ _ _ hc, stay_pack _ _ _ _ hc, shift_pack, shift_pack, shift_pack]
  exact ⟨rfl,rfl⟩

/-- Different companion classes have zero basis overlap for every pair of indices. -/
theorem raw (c : Channels) (a k l : Fin 8) (hc : active c = true) :
    (pack 0 c a k).2 ≠ (pack 2 c a l).2 := by
  simp only [pack, hc]
  intro e
  exact (by decide : wallClass 0 false ≠ wallClass 2 false)
    (frame_class_unique _ _ _ _ e)

/-- Local controlled return. Retain the live output. Only use on the
active pair, with no discarded copy of the control. -/
def decode (p : State) : State :=
  if onWall 0 true p.1 then (p.1, triality (triality p.2)) else p

theorem decoded (c : Channels) (a k : Fin 8) (hc : active c = true) :
    decode (pack 0 c a k) = (encode 0 c a, frame 0 k) ∧
    decode (pack 2 c a k) = (encode 2 c a, frame 0 k) := by
  have yes := (onWall_encode 0 c a true).mpr hc
  have no : onWall 0 true (encode 2 c a) ≠ true := by
    intro e
    simp only [onWall, ControlledGluedRegister.encode, hc, place, ↓reduceIte, decide_eq_true_eq] at e
    obtain ⟨i,h⟩ := e
    exact (by decide : wallClass 2 true ≠ wallClass 0 true)
      (frame_class_unique _ _ _ _ h)
  simp only [decode, pack, yes, no, hc, ↓reduceIte, frame_succ]
  exact ⟨rfl,rfl⟩

/-- On active inputs the two independently addressed class permutations
induce the first-pair exchange on the omitted label. -/
theorem local_classes : ∀ g : Fin 3,
    E8Action.GenerationHistory.third
      (Equiv.swap 2 1 (wallClass g true)) (Equiv.swap 1 0 (wallClass g false)) =
      Equiv.swap 0 2 g := by decide +kernel

/-- Completed word on a bank-tagged address. Static inputs are idle. -/
def tick (x : Fin 3 × Bool) : Fin 3 × Bool :=
  (if x.2 then Equiv.swap 0 2 x.1 else x.1, x.2)

theorem mixed_not_lumpable : ¬ Lumpable tick Prod.fst := by
  intro h
  exact (by decide : (tick (0,true)).1 ≠ (tick (0,false)).1)
    (h (0,true) (0,false) rfl)

theorem future_iff (x y : Fin 3 × Bool) :
    futureReadout tick Prod.fst x = futureReadout tick Prod.fst y ↔
      (x.1, (tick x).1) = (y.1, (tick y).1) := by
  constructor
  · intro e
    exact Prod.ext (congrFun e 0) (congrFun e 1)
  · intro e
    have h : Lumpable tick (fun z => (z.1, (tick z).1)) := by
      unfold Lumpable FiberConstant
      decide +kernel
    exact future_minimal tick Prod.fst _ h Prod.fst (fun _ => rfl) x y e

section Composite
open PersistenceMechanics PersistenceMechanics.Execution CompositeExecution PillarNecessity
open E8Action.GenerationHistory
variable {E : Type} [NormedAddCommGroup E] {P Q G : Type}
  (parts : Fin 2 → AdmittedExecution E P)
  (live : (parts 0).Sub → Fin 3) (tag : (parts 1).Sub → Fin 3)

/-- Algebraic extension of the omitted label to the product. Only the
active incidence slice represents the quark packets of this event. -/
def observe (x : JointState parts) := third (live (x 0)) (tag (x 1))

variable (hl : ∀ x, live ((parts 0).tick x) = Equiv.swap 2 1 (live x))
  (ht : ∀ x, tag ((parts 1).tick x) = Equiv.swap 1 0 (tag x))

include hl ht in
theorem active_lumpable : Lumpable (jointTick parts) (observe parts live tag) := by
  have law : ∀ a b : Fin 3, third (Equiv.swap 2 1 a) (Equiv.swap 1 0 b) =
      Equiv.swap 0 2 (third a b) := by decide +kernel
  intro x y e
  simp only [observe, jointTick, hl, ht, law]
  exact congrArg (Equiv.swap 0 2) e

/- No dynamics supplied by the whole. Physical admissions and trace
agreement are required separately from the finite word calculation. -/
include hl ht in
theorem linked (onto : Function.Surjective (observe parts live tag))
    (binding : Q) (port : Interface 2 G)
    (read : Fin 3 → PillarNecessity.State E) (model : Model E P)
    (trace : ∀ n, model.trace n =
      read (observe parts live tag ((jointTick parts)^[n] (jointStart parts)))) :
    (ofCoarse parts binding port (observe parts live tag) onto
      (active_lumpable parts live tag hl ht) read model trace).WholeLinked :=
  ofCoarse_linked _ _ _ _ _ _ _ _ _

end Composite
end ParticleAction.Transfer.FirstTransfer
