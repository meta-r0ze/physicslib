import PersistenceMechanics.Execution.CompositeExecution
import PersistenceMechanics.OperationalBilling

/-!
# Whole dynamics induced by a joint readout

This extends the canonical CompositeExecution; it introduces no competing composite.
A surjective coarse readout (or its observed image) has a unique induced update exactly
when it is lumpable. Six-pillar readout fields and resource/cost identifications are separate
physical admissions. The constructor forces their trace to be this joint execution.

Operations may change both coarse state and metadata, or neither. The classifier partitions
coarse-changing versus coarse-preserving occurrences, not physical part versus whole owners.
-/
noncomputable section
attribute [local instance] Classical.propDecidable
namespace PersistenceMechanics.ReversibleEncoding
variable {X C A : Type*}

/-- A reading descends precisely when it is constant on coarse fibres. -/
def FiberConstant (coarse : X → C) (value : X → A) : Prop :=
  ∀ x y, coarse x = coarse y → value x = value y

def factor (coarse : X → C) (onto : Function.Surjective coarse) (value : X → A) (c : C) : A :=
  value (onto c).choose

theorem factor_apply (coarse : X → C) (onto : Function.Surjective coarse) (value : X → A)
    (h : FiberConstant coarse value) (x : X) : factor coarse onto value (coarse x) = value x :=
  h _ x (onto (coarse x)).choose_spec

/-- Surjectivity is essential for uniqueness on the entire declared coarse carrier.
Without it, use the observed image or require equations only there. Applies to costs too. -/
theorem factor_iff (coarse : X → C) (onto : Function.Surjective coarse) (value : X → A) :
    FiberConstant coarse value ↔ ∃! read : C → A, ∀ x, read (coarse x) = value x := by
  constructor
  · intro h
    refine ⟨factor coarse onto value, factor_apply coarse onto value h, ?_⟩
    intro read hr
    funext c
    obtain ⟨x, rfl⟩ := onto c
    rw [hr, factor_apply coarse onto value h]
  · rintro ⟨read, hr, _⟩ x y hxy
    rw [← hr x, ← hr y, hxy]

def Lumpable (step : X → X) (coarse : X → C) : Prop :=
  FiberConstant coarse (fun x => coarse (step x))

def inducedTick (step : X → X) (coarse : X → C) (onto : Function.Surjective coarse) : C → C :=
  factor coarse onto (fun x => coarse (step x))

theorem induced_apply (step : X → X) (coarse : X → C) (onto : Function.Surjective coarse)
    (h : Lumpable step coarse) (x : X) : inducedTick step coarse onto (coarse x) = coarse (step x) :=
  factor_apply coarse onto _ h x

theorem lumpable_iff_unique_update (step : X → X) (coarse : X → C)
    (onto : Function.Surjective coarse) :
    Lumpable step coarse ↔ ∃! update : C → C, ∀ x, update (coarse x) = coarse (step x) :=
  factor_iff coarse onto _

/-- Trace transport works for any intertwining map; surjectivity is not needed. -/
theorem readout_iterate (step : X → X) (coarse : X → C) (update : C → C)
    (h : ∀ x, update (coarse x) = coarse (step x)) (n : ℕ) (x : X) :
    update^[n] (coarse x) = coarse (step^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, h]

/-- Preserve all future observations. Its observed image is the coarsest autonomous
refinement of a specified coarse reading for this fixed joint update. -/
def futureReadout (step : X → X) (coarse : X → C) (x : X) : ℕ → C :=
  fun n => coarse (step^[n] x)

theorem future_lumpable (step : X → X) (coarse : X → C) :
    Lumpable step (futureReadout step coarse) := by
  intro x y h
  funext n
  have hn := congrFun h (n+1)
  simpa only [futureReadout, Function.iterate_succ_apply] using hn

/-- Every autonomous reading retaining the present observation also retains all future
observations. Together with future_lumpable and the n=0 reading this proves minimality,
up to factorization on observed images. It selects no physical operation family. -/
theorem future_minimal {D : Type*} (step : X → X) (coarse : X → C)
    (other : X → D) (hother : Lumpable step other) (observe : D → C)
    (hread : ∀ x, observe (other x) = coarse x) :
    FiberConstant other (futureReadout step coarse) := by
  intro x y hxy
  have hn : ∀ n : ℕ, other (step^[n] x) = other (step^[n] y) := by
    intro n
    induction n with
    | zero => exact hxy
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hother _ _ ih
  funext n
  exact (hread _).symm.trans ((congrArg observe (hn n)).trans (hread _))

/-- Full reversible encoding is always lumpable; its reachable code space retains the
metadata needed for dynamics. Injectivity alone does not make the coarse component lumpable. -/
theorem encoded_lumpable {M : Type*} (step : X → X) (coarse : X → C) (metadata : X → M)
    (h : Function.Injective (encode coarse metadata)) : Lumpable step (encode coarse metadata) := by
  intro x y he
  rw [h he]

end PersistenceMechanics.ReversibleEncoding

namespace PersistenceMechanics.Execution.CompositeExecution
open PersistenceMechanics ReversibleEncoding PillarNecessity
variable {E : Type*} [NormedAddCommGroup E] {P Q G : Type*} {n : ℕ}

/-- Locality is structural: changing every other part state cannot change this part's
next state. The coarse readout and the induced whole are never inputs to a local update. -/
theorem joint_tick_local (part : Fin n → AdmittedExecution E P) (x y : JointState part)
    (i : Fin n) (h : x i = y i) : jointTick part x i = jointTick part y i :=
  congrArg (part i).tick h

/-- A coupling certificate for the existing whole field. Legacy independent whole fields
are not silently claimed to be induced. -/
def WholeLinked (c : CompositeExecution E P Q n G) : Prop :=
  ∃ coarse : c.Sub → c.whole.Sub, Function.Surjective coarse ∧
    coarse c.start = c.whole.start ∧ ∀ x, c.whole.tick (coarse x) = coarse (c.tick x)

/-- Construct the same canonical composite from parts and a lumpable coarse readout.
The whole substrate/update/start are derived. Its physical read model and trace agreement
are still required; lumpability is not a recipe for numerical pillar fields or paid demand. -/
def ofCoarse {C : Type} (part : Fin n → AdmittedExecution E P) (binding : Q)
    (interface : Interface n G) (coarse : JointState part → C)
    (onto : Function.Surjective coarse) (h : Lumpable (jointTick part) coarse)
    (read : C → State E) (model : Model E P)
    (htrace : ∀ t, model.trace t = read (coarse ((jointTick part)^[t] (jointStart part)))) :
    CompositeExecution E P Q n G where
  part := part
  binding := binding
  interface := interface
  whole :=
    { Sub := C
      tick := inducedTick (jointTick part) coarse onto
      start := coarse (jointStart part)
      read := read
      model := model
      reads_trace := by
        intro t
        rw [htrace, readout_iterate (jointTick part) coarse _
          (induced_apply (jointTick part) coarse onto h)] }

theorem ofCoarse_linked {C : Type} (part : Fin n → AdmittedExecution E P) (binding : Q)
    (interface : Interface n G) (coarse : JointState part → C)
    (onto : Function.Surjective coarse) (h : Lumpable (jointTick part) coarse)
    (read : C → State E) (model : Model E P)
    (htrace : ∀ t, model.trace t = read (coarse ((jointTick part)^[t] (jointStart part)))) :
    (ofCoarse part binding interface coarse onto h read model htrace).WholeLinked := by
  exact ⟨coarse, onto, rfl, induced_apply (jointTick part) coarse onto h⟩

theorem linked_trace (c : CompositeExecution E P Q n G)
    (coarse : c.Sub → c.whole.Sub) (hstart : coarse c.start = c.whole.start)
    (hstep : ∀ x, c.whole.tick (coarse x) = coarse (c.tick x)) (t : ℕ) :
    c.whole.model.trace t = c.whole.read (coarse (c.tick^[t] c.start)) := by
  rw [c.whole.reads_trace, ← hstart, readout_iterate c.tick coarse c.whole.tick hstep]

/-- K2: a changed state that preserves coarse state must change metadata in a reversible
encoding. This does not say coarse-changing operations leave metadata alone. -/
theorem metadata_changes_of_coarse_preserved {X C M : Type*} (coarse : X → C) (metadata : X → M)
    (h : Function.Injective (ReversibleEncoding.encode coarse metadata)) (x y : X)
    (hc : coarse x = coarse y) (hne : x ≠ y) : metadata x ≠ metadata y := by
  intro hm
  exact hne (h (Prod.ext hc hm))

/-- Classify actual time-tagged operation occurrences, at their actual before-states.
The Bool owner is only a reporting tag on the original locally owned operations, never a
new controller or surcharge. The false tag includes inert/refresh operations, not only metadata
changes. Prices and
physical completeness are inherited admissions of the supplied inventory. -/
def classifiedCycle {Op Account X C : Type*} {period : ℕ}
    (B : OperationalBilling.Cycle Op Account period) (coarse : X → C)
    (before after : Op → X) : OperationalBilling.Cycle Op Bool period where
  slot := B.slot
  owner := fun op => if coarse (after op) = coarse (before op) then false else true
  price := B.price
  price_nonneg := B.price_nonneg

/-- K1: the chosen classifier gives disjoint accounts whose priced total is exactly the
inventory's total. It does not derive a physical owner map or free metadata/inert work. -/
theorem classified_partition {Op Account X C : Type*} [Fintype Op] {period : ℕ}
    (B : OperationalBilling.Cycle Op Account period) (coarse : X → C) (before after : Op → X) :
    let W := classifiedCycle B coarse before after
    Disjoint (W.accountOps true) (W.accountOps false) ∧
      (∑ a : Bool, W.accountWork a) = ∑ op, B.price op := by
  dsimp only
  exact ⟨(classifiedCycle B coarse before after).accounts_disjoint (by decide),
    (classifiedCycle B coarse before after).accounts_total⟩

/-- The whole's coarse-changing work is exactly the sum of the coarse-changing slices
of the original local owners. It is a reading of their bill, never an added whole bill.
Scalar total part demands alone do not supply these slices. -/
theorem coarse_work_by_local_owner {Op Account X C : Type*} [Fintype Op] [Fintype Account]
    [DecidableEq Account] {period : ℕ} (B : OperationalBilling.Cycle Op Account period)
    (coarse : X → C) (before after : Op → X) :
    (classifiedCycle B coarse before after).accountWork true =
      ∑ a : Account, ∑ op ∈ B.accountOps a,
        if coarse (after op) = coarse (before op) then 0 else B.price op := by
  simp only [OperationalBilling.Cycle.accountWork, OperationalBilling.Cycle.accountOps,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro op _
  by_cases h : coarse (after op) = coarse (before op)
  · simp [classifiedCycle, h]
  · simp [classifiedCycle, h]

end PersistenceMechanics.Execution.CompositeExecution
