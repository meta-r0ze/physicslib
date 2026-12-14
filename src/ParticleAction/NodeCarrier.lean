import PersistenceMechanics.Execution.LocalSchedule
import ParticleAction.NodeDensity

/-! One locally scheduled cumulative register. Each column is a possible input,
not another paid copy. Slot operators are net maps, not primitive counts. -/
noncomputable section
namespace ParticleAction.NodeCarrier
open Matrix PersistenceMechanics PersistenceMechanics.Execution
open CompositeExecution ReversibleEncoding DensityGrain PillarNecessity MaximinRefresh

abbrev Register := Matrix (Fin 3) (Fin 3) ℂ
abbrev Program := Fin 32 → Register

/-- Active opportunities may also perform the identity. -/
def gate (p : Program) (t : Fin 43) : Register :=
  if h : (t : Fin 43) ∈ active then p (slotEquiv.symm ⟨t,h⟩) else 1

theorem at_service (p : Program) (i : Fin 32) : gate p (slot i) = p i := by
  have h : slot i ∈ active := (slotEquiv i).property
  unfold gate
  rw [dite_eq_left h]
  exact congrArg p (slotEquiv.symm_apply_apply i)

def tick (p : Program) := LocalSchedule.step (fun t : ZMod 43 => t+1)
  (fun t V => gate p t * V)

theorem closed (p : Program) : Lumpable (tick p) (Prod.map id columnRays) :=
  LocalSchedule.clocked _ _ _ (fun t => column_lumpable (gate p t))

/-- One visible service and one idle slot force a faithful independent cursor. -/
theorem cursor_needed {D : Type} (p : Program) (code : ZMod 43 → D)
    (h : Lumpable (tick p) (Prod.map code columnRays))
    (i : Fin 32) (V : Register) (visible : columnRays (p i * V) ≠ columnRays V) :
    Function.Injective code := by
  let _ : Fact (Nat.Prime 43) := ⟨by decide⟩
  have test := (LocalSchedule.compress_iff (fun t : ZMod 43 => t+1)
    (fun t W => gate p t * W) columnRays code (fun t => column_lumpable _)).mp h
  apply LocalSchedule.prime_clock code (fun t u e => (test t u e).1)
  refine ⟨slot i, 0, fun e => visible ?_⟩
  have eq := (test _ _ e).2 V
  have idle0 : gate p 0 = 1 := by
    have h : (0 : Fin 43) ∉ active := by decide +kernel
    simp [gate, h]
  change columnRays (gate p (slot i) * V) = columnRays (gate p (0 : Fin 43) * V) at eq
  rwa [at_service, idle0, one_mul] at eq

/-- Delete only identity maps. This is an operator word, never a paid inventory. -/
def word (p : Program) : ℕ → List Register
  | 0 => []
  | n+1 => by
    classical
    exact if gate p (n : ZMod 43) = 1 then word p n else word p n ++ [gate p (n : ZMod 43)]

theorem run (p : Program) (n : ℕ) :
    (tick p)^[n] (0,1) = ((n : ZMod 43), passageRecord (word p n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, word]
    change ((n : ZMod 43)+1, gate p (n : ZMod 43) * passageRecord (word p n)) = _
    split <;> simp_all only [Nat.cast_succ, one_mul, append_passage]

theorem service_gate (p : Program) (cycle : ℕ) (i : Fin 32) :
    gate p ((NodeLaws.serviceTime cycle i : ℕ) : ZMod 43) = p i := by
  unfold NodeLaws.serviceTime
  rw [E8Substrate.E8Values.Delta_eq, Nat.cast_add, Nat.cast_mul,
    show ((43 : ℕ) : ZMod 43) = 0 by decide, zero_mul, zero_add]
  exact (congrArg (fun t : ZMod 43 => gate p t)
    (ZMod.natCast_zmod_val (n := 43) (slot i))).trans (at_service p i)

variable {E : Type} [NormedAddCommGroup E] {P Q : Type}

/-- Only the physical pillar reading and its agreement with the run are inputs. -/
structure Reading (E P : Type) [NormedAddCommGroup E] (p : Program) where
  read : ZMod 43 × Register → State E
  model : Model E P
  trace : ∀ n, model.trace n = read ((tick p)^[n] (0,1))

variable {p : Program} (a : Reading E P p)

def part (_ : Fin 1) : AdmittedExecution E P :=
  ⟨ZMod 43 × Register, tick p, (0,1), a.read, a.model, a.trace⟩

def observe (x : JointState (part a)) := Prod.map id columnRays
  (show ZMod 43 × Register from x 0)

def coarse (x : JointState (part a)) : Set.range (observe a) := ⟨_, x, rfl⟩

theorem onto : Function.Surjective (coarse a) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem local_rule : Lumpable (jointTick (part a)) (coarse a) := by
  intro x y h
  exact Subtype.ext (closed p (x 0) (y 0) (congrArg Subtype.val h))

variable (binding : Q) (interface : Interface 1 (ZMod 3))
  (read : Set.range (observe a) → State E) (model : Model E P)
  (trace : ∀ n, model.trace n =
    read (coarse a ((jointTick (part a))^[n] (jointStart (part a)))))

include trace in
def node : WithStationaryParts E P Q 1 1 (ZMod 3) :=
  NodeLaws.withReference (ofCoarse (part a) binding interface (coarse a) (onto a)
    (local_rule a) read model trace)

include trace in
theorem linked : (node a binding interface read model trace).host.WholeLinked :=
  ofCoarse_linked (part a) binding interface (coarse a) (onto a)
    (local_rule a) read model trace

end ParticleAction.NodeCarrier

