import HadronSubstrate.Composite
import ParticleSubstrate.WallRestPhase
import PersistenceMechanics.Execution.InducedWhole
import PersistenceMechanics.PillarNecessity
import E8Action.Execution.MovingRecord
import E8Action.Execution.RestProtocol
import Mathlib.Analysis.Real.Pi.Bounds
import HadronAction.HadronForm
import HadronAction.NucleonInterface

/-!
π⁰ is the first open composite execution: two slot parts, an induced whole on their common clock
(`WholeLinked`), no interface line (its row fits the part slack, `MesonLines.pion0_lines`), and a
binding Protocol supplied as a coherent input.
The cover binding is excluded by `open_cover_not_coherent`.
Named premise: the meson binding Protocol.
-/

noncomputable section
namespace HadronAction.PionExecution

open PersistenceMechanics Execution
open PersistenceMechanics.Execution.CompositeExecution
open PersistenceMechanics.ReversibleEncoding
open PersistenceMechanics.PillarNecessity
open E8Action.Execution
open E8Action.Execution.MovingRecord
open HadronAction.HadronForm

/-! ## The open-cover obstruction -/

/-- An open composite's cover binding cannot be coherent: coherence needs a present marker,
while an open composite's cover binding is the empty marker. -/
theorem open_cover_not_coherent {x : HadronSubstrate.Composite}
    (h : ¬ HadronAction.HadronForm.Closes x) :
    ¬ (HadronAction.HadronForm.coverBinding x).Coherent := by
  intro hc
  exact ParticleSubstrate.WallRestPhase.stream_binding_necessary _ hc
    (HadronAction.HadronForm.coverBinding_open h)

/-- An open meson's binding Protocol cannot be its cover stream binding. It is a named premise
(the meson binding Protocol), as in HadronConstants `MesonLines.pion0_binding_holds`, which takes
a coherent binding `b` as input. -/
theorem pion0_cover_not_coherent :
    ¬ (HadronForm.coverBinding HadronSubstrate.Composite.pion0).Coherent :=
  open_cover_not_coherent HadronForm.pion0_open

/-! ## Two-part slots and the common clock -/

/-- The two actual mode records, in slot order. -/
def pairParts (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ)
    (i : Fin 2) := (q i).record τ hτ

abbrev PairSlots := Fin 2 → ℕ × (Fin 2 → ℂ)

/-- The last tick completed by both slots. Minimum is the symmetric extension to skew tuples used
here. On the orbit both projections agree. -/
def pairClock (x : PairSlots) : ℕ := min (x 0).1 (x 1).1

theorem pair_clock_onto : Function.Surjective pairClock := by
  intro t
  exact ⟨fun _ => (t, 0), by simp [pairClock]⟩

section
variable (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)

theorem pair_clock_step (x : PairSlots) :
    pairClock (jointTick (pairParts q τ hτ) x) = pairClock x + 1 := by
  change min ((x 0).1 + 1) ((x 1).1 + 1) = pairClock x + 1
  unfold pairClock
  omega

theorem pair_clock_lumpable : Lumpable (jointTick (pairParts q τ hτ)) pairClock := by
  intro x y he
  exact (pair_clock_step q τ hτ x).trans
    ((congrArg Nat.succ he).trans (pair_clock_step q τ hτ y).symm)

def pairAtTick (t : ℕ) : PairSlots :=
  (jointTick (pairParts q τ hτ))^[t] (jointStart (pairParts q τ hτ))

theorem pair_slot_time (t : ℕ) (i : Fin 2) : (pairAtTick q τ hτ t i).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold pairAtTick
    rw [Function.iterate_succ_apply']
    exact congrArg Nat.succ ih

theorem pair_clock_time (t : ℕ) : pairClock (pairAtTick q τ hτ t) = t := by
  simp [pairClock, pair_slot_time]

end

/-! ## The interface and the π⁰ execution -/

/-- π⁰ has no interface line: no own capacity, no incident flux. Same interface as
`ParticleConstants.RowRecord.linesComposite` with capacity `0`. -/
def pairInterface (ov : ℝ) (hov : 0 ≤ ov) :
    PersistenceMechanics.Execution.Interface 2 (Fin 2) :=
  { overhead := ov, overhead_nonneg := hov, capacity := 0, label := id, ref := 0,
    incident := 0, reserve := 0, source := 1, load := 1 }

/-- The π⁰ execution with an induced whole on the pair's common clock and a binding Protocol
supplied as a coherent input. -/
def pion0Execution {Q : Type*} (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  ofCoarse (pairParts q τ hτ) b (pairInterface ov hov) pairClock pair_clock_onto
    (pair_clock_lumpable q τ hτ) (RestExecution.trace θ)
    (RestExecution.model (RestProtocol.actualRestProtocol d hd) θ hθ)
    (fun t => congrArg (RestExecution.trace θ) (pair_clock_time q τ hτ t).symm)

theorem pion0_linked {Q : Type*} (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (pion0Execution q τ hτ b ov hov d hd θ hθ).WholeLinked :=
  ofCoarse_linked (pairParts q τ hτ) b (pairInterface ov hov) pairClock pair_clock_onto
    (pair_clock_lumpable q τ hτ) (RestExecution.trace θ)
    (RestExecution.model (RestProtocol.actualRestProtocol d hd) θ hθ)
    (fun t => congrArg (RestExecution.trace θ) (pair_clock_time q τ hτ t).symm)

theorem pion0_pillars {Q : Type*} (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (pion0Execution q τ hτ b ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  RestExecution.restExecution_six_pillars _ (RestProtocol.actualRestProtocol_coherent d hd) θ hθ hπ

/-! ## Persistence -/

/-- **The π⁰ execution persists** given a coherent meson binding Protocol, part phase bounds and
the fit of the binding overhead in the two parts' slack. -/
theorem pion0_persists {Q : Type*} [ProtocolReading Q]
    (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hb : ProtocolReading.Coherent b) (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ 2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ) :
    (pion0Execution q τ hτ b ov hov d hd θ hθ).Persists := by
  have hpart : ∀ i, ((pion0Execution q τ hτ b ov hov d hd θ hθ).part i).Persists := fun i =>
    RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _ (hq i)
  have hslack : (pion0Execution q τ hτ b ov hov d hd θ hθ).slack =
      2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ := by
    unfold CompositeExecution.slack
    rw [Finset.sum_sub_distrib]
    congr 1
    change (∑ _i : Fin 2, (Real.pi : ℝ)) = 2 * Real.pi
    simp
  refine ⟨hpart, hb, ?_, HadronAction.NucleonInterface.no_flux_admissible 0 1 1 le_rfl,
    RestProtocol.rest_record_persists d hd θ hθ hπ⟩
  rw [hslack]
  change ov ≤ 0 + (2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ)
  linarith

end HadronAction.PionExecution
