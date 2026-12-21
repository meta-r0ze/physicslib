import PersistenceMechanics.Execution.InducedWhole

/-! # Applying a local interaction to a CompositeExecution

Paper III, §2 (draft), allows service across subsystems. It does not infer
a gate from a budget. A link is an instruction on the canonical composite,
with one shared register. First execute the intrinsic part ticks, then
apply the binding to the two outputs and the register. No whole value is
an input. A schedule may compose such instructions on disjoint time slots.
-/
noncomputable section
namespace PersistenceMechanics.Execution.CompositeExecution
open PillarNecessity ReversibleEncoding

variable {E : Type*} [NormedAddCommGroup E] {P Q G : Type*} {n : ℕ}
variable (c : CompositeExecution E P Q n G)

/-- The local alphabet may depend on the two ports. The binding selects
a reversible gate. Intrinsic ticks have their own conservation obligation. -/
structure Link where
  left : Fin n
  right : Fin n
  distinct : left ≠ right
  B : Type
  initial : B
  gate : Q → Equiv.Perm ((c.part left).Sub × B × (c.part right).Sub)

variable (b : c.Link)

/-- The independent tick is the first stage, also used without a link. -/
def coupledTick (s : c.Sub × b.B) : c.Sub × b.B :=
  let x := c.tick s.1
  let y := b.gate c.binding (x b.left, s.2, x b.right)
  (Function.update (Function.update x b.left y.1) b.right y.2.2, y.2.1)

def coupledStart : c.Sub × b.B := (c.start, b.initial)

/-- The link does not touch spectators. -/
theorem spectator (s : c.Sub × b.B) {k : Fin n} (hl : k ≠ b.left) (hr : k ≠ b.right) :
    (c.coupledTick b s).1 k = (c.part k).tick (s.1 k) := by
  simp [coupledTick, hr, hl, tick, jointTick]

theorem ports (s : c.Sub × b.B) :
    ((c.coupledTick b s).1 b.left, (c.coupledTick b s).2, (c.coupledTick b s).1 b.right) =
      b.gate c.binding (c.tick s.1 b.left, s.2, c.tick s.1 b.right) := by
  simp [coupledTick, b.distinct]

theorem coupled_injective (h : ∀ i, Function.Injective (c.part i).tick) :
    Function.Injective (c.coupledTick b) := by
  intro s t e
  have p := c.ports b s
  rw [e, c.ports b t] at p
  have a := (b.gate c.binding).injective p
  refine Prod.ext ?_ (congrArg (fun v => v.2.1) a.symm)
  funext i
  apply h i
  by_cases l : i = b.left
  · subst i
    exact congrArg Prod.fst a.symm
  by_cases r : i = b.right
  · subst i
    exact congrArg (fun v => v.2.2) a.symm
  rw [← c.spectator b s l r, ← c.spectator b t l r, e]

/-- Endpoint projection recovers the original tick even for a moving
register when the gate fixes both ports. -/
def Passive : Prop := ∀ x, (b.gate c.binding x).1 = x.1 ∧ (b.gate c.binding x).2.2 = x.2.2

theorem passive_tick (h : c.Passive b) (s : c.Sub × b.B) :
    (c.coupledTick b s).1 = jointTick c.part s.1 := by
  unfold coupledTick
  simp only [(h _).1, (h _).2, Function.update_eq_self]
  rfl

theorem passive_trace (h : c.Passive b) (t : ℕ) :
    ((c.coupledTick b)^[t] (c.coupledStart b)).1 = c.tick^[t] c.start := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', c.passive_tick b h, ih, Function.iterate_succ_apply']
    rfl

/-- The only data retained by the whole must factor through the actual
local dynamics. This certificate uses the same induced tick as ofCoarse. -/
structure Observation where
  coarse : c.Sub × b.B → c.whole.Sub
  onto : Function.Surjective coarse
  start : coarse (c.coupledStart b) = c.whole.start
  follows : ∀ s, c.whole.tick (coarse s) = coarse (c.coupledTick b s)

theorem Observation.induced (o : c.Observation b) :
    Lumpable (c.coupledTick b) o.coarse ∧
    c.whole.tick = inducedTick (c.coupledTick b) o.coarse o.onto := by
  have h : Lumpable (c.coupledTick b) o.coarse := by
    intro x y e
    dsimp only
    rw [← o.follows, ← o.follows, e]
  refine ⟨h, ?_⟩
  funext y
  obtain ⟨s,rfl⟩ := o.onto y
  exact (o.follows s).trans (induced_apply _ _ _ h s).symm

theorem passive_observation (h : c.Passive b) (hw : c.WholeLinked) :
    Nonempty (c.Observation b) := by
  obtain ⟨q,onto,hs,ht⟩ := hw
  refine ⟨⟨fun s => q s.1, fun y => ?_, hs, fun s => ?_⟩⟩
  · obtain ⟨x,rfl⟩ := onto y
    exact ⟨(x,b.initial),rfl⟩
  · simpa only [c.passive_tick b h] using
      (ht s.1).trans (congrArg q (c.passive_tick b h s).symm)

/-- In-context models must describe the actual coupled trajectory.
Extra intake comes from the interface. The same work demand and local
viability test are retained. A gate may restore a part which fails alone. -/
structure Service where
  model : Fin n → Model E P
  reads : ∀ i t, (model i).trace t =
    (c.part i).read (((c.coupledTick b)^[t] (c.coupledStart b)).1 i)
  sameWork : ∀ i, (model i).demand = (c.part i).model.demand
  sameTest : ∀ i, Viable (model i) = Viable (c.part i).model
  sameRadius : ∀ i, (model i).radius = (c.part i).model.radius
  extra : ∀ i, (c.part i).model.intake ≤ (model i).intake

def Service.draw (s : c.Service b) : ℝ :=
  ∑ i, ((s.model i).intake - (c.part i).model.intake)

/-- Unused part capacity may pay overhead exactly as in the independent
case. An extra unit transferred to an endpoint is subtracted from the
interface and added to that endpoint's intake, exactly once. -/
def inContext (s : c.Service b) : CompositeExecution E P Q n G where
  part := fun i => {
    Sub := c.Sub × b.B
    tick := c.coupledTick b
    start := c.coupledStart b
    read := fun x => (c.part i).read (x.1 i)
    model := s.model i
    reads_trace := s.reads i }
  binding := c.binding
  whole := c.whole
  interface := { c.interface with capacity := c.interface.capacity - s.draw }

/-- Persistence uses the canonical predicate on views of one orbit.
The product of those views is not used as a simulator. -/
def Supported [ProtocolReading P] [ProtocolReading Q] (s : c.Service b) : Prop :=
  (s.draw = 0 ∨ s.draw ≤ c.interface.capacity) ∧ (c.inContext b s).Persists

def standalone (h : c.Passive b) : c.Service b where
  model i := (c.part i).model
  reads i t := by rw [c.passive_trace b h, tick_iterate, (c.part i).reads_trace]
  sameWork _ := rfl
  sameTest _ := rfl
  sameRadius _ := rfl
  extra _ := le_rfl

variable [ProtocolReading P] [ProtocolReading Q]

theorem standalone_iff (h : c.Passive b) :
    c.Supported b (c.standalone b h) ↔ c.Persists := by
  simp [Supported, Persists, AdmittedExecution.Persists, inContext, standalone,
    Service.draw, slack]

theorem supported_budget (s : c.Service b) (hp : c.Supported b s) :
    c.interface.overhead + ∑ i, (c.part i).model.demand ≤
      c.interface.capacity + ∑ i, (c.part i).model.intake := by
  have h := (c.inContext b s).total_demand_le_capacity hp.2
  simp only [inContext, Service.draw, s.sameWork, Finset.sum_sub_distrib] at h
  linarith

theorem supported_viable (s : c.Service b) (hp : c.Supported b s) (i : Fin n) (t : ℕ) :
    Viable (c.part i).model ((c.part i).read (((c.coupledTick b)^[t] (c.coupledStart b)).1 i)) := by
  rw [← s.sameTest i, ← s.reads i t]
  exact viable_at (s.model i) (hp.2.1 i) t

/-- The link's own state reads the shared register on the same orbit.
Its restoration law, disturbance and feedback must be witnessed on this
trace. The service price is included in overhead. Toll bounds duration. -/
structure Maintenance where
  read : b.B → State E
  model : Model E Q
  reads : ∀ t, model.trace t = read (((c.coupledTick b)^[t] (c.coupledStart b)).2)
  protocol : model.protocol = c.binding
  funded : model.demand ≤ c.interface.overhead

def linkRecord (m : c.Maintenance b) : AdmittedExecution E Q where
  Sub := c.Sub × b.B
  tick := c.coupledTick b
  start := c.coupledStart b
  read x := m.read x.2
  model := m.model
  reads_trace := m.reads

/-- Application obligations for an interacting composite. A passive
readout, funded endpoints, and a maintained link are all required. -/
structure Coupled where
  observation : c.Observation b
  service : c.Service b
  supported : c.Supported b service
  maintenance : c.Maintenance b
  persists : (c.linkRecord b maintenance).Persists

theorem link_pillars (a : c.Coupled b) :
    let m := a.maintenance.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  (c.linkRecord b a.maintenance).six_pillars a.persists

open ImpedanceMatching in
theorem link_transfer (a : c.Coupled b) :
    let i := c.interface
    reflected i.incident i.source i.load ≤ i.reserve ∧
    reflected i.incident i.source i.load + transmitted i.incident i.source i.load = i.incident :=
  ⟨(c.inContext b a.service).transfer_admissible a.supported.2, ledger _ _ _⟩

end PersistenceMechanics.Execution.CompositeExecution
