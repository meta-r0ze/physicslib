import HadronSubstrate.CausalCone
import E8Substrate.OccupancyCost
import ParticleConstants.LightPair
import ParticleAction.SharedUnits
import E8Constants.Values
import E8Substrate.PillarValues
import PersistenceMechanics.Execution.CompositeExecution
import E8Action.Execution.MovingRecord
import HadronSubstrate.Nucleon
import PersistenceMechanics.FluxShells
import Mathlib.Analysis.Real.Pi.Bounds
import HadronSubstrate.ChannelShares
import HadronSubstrate.Units
import HadronAction.HadronForm
import E8Action.Execution.RestProtocol

/-!
# The nucleon as a composite: its binding holds its own lines

The nucleon holds the `Delta^2` events of the causal cone (`CausalCone.causalCone_eq_sq`). In phase
per tick that is `Delta` (`nucleon_phase`: `massEvents Delta = Delta^2`, the electron's one event
being `1/Delta` per tick). Read the nucleon as a `PersistenceMechanics.Execution.CompositeExecution` of three
parts whose demands and additional interface overhead sum to that phase.

`nucleon_binding_capacity`: with one line per part (intake at most `pi` per tick), a persisting
nucleon's interface has capacity above `10 pi`. This is a necessary capacity bound, not an
occupation or a selected decomposition into fourteen independent records. The full mass
ledger and its relation to these admitted parts/whole remain application inputs.

Labels and boundary (below): a baryon's total colour triality is readable, a lone quark's is not
(`three_parts_total_readable`, `one_part_total_unreadable`); no colour flux crosses a singlet's
boundary (`no_flux_admissible`).

Readings: the cone supplies a total phase budget (`hphase`); each part has one line; colour
labels in the triality group `ZMod 3`. Paper III's three rules are the frame being tested here, not
an authority: the capacity term came from this instance, not from the paper.
-/

noncomputable section
open HadronSubstrate
namespace HadronAction.NucleonInterface
open E8Substrate.E8Values E8Substrate.OccupancyCost E8Action.Execution PersistenceMechanics.Execution
open PersistenceMechanics.PillarNecessity

/-- The cone's `Delta^2` events are a phase of `Delta` per tick. -/
theorem nucleon_phase : massEvents (Delta : ℝ) = (CausalCone.causalCone : ℝ) := by
  rw [massEvents_eq, CausalCone.causalCone_eq_sq]
  push_cast
  ring

/-- **The nucleon's binding holds more than ten lines of its own.** -/
theorem nucleon_binding_capacity {E : Type*} [NormedAddCommGroup E] {P Q G : Type*}
    [ProtocolReading P] [ProtocolReading Q] (c : CompositeExecution E P Q 3 G) (hp : c.Persists)
    (hphase : c.interface.overhead + ∑ i, (c.part i).model.demand = Delta)
    (hin : ∀ i, (c.part i).model.intake ≤ Real.pi) :
    10 * Real.pi < c.interface.capacity := by
  have h := c.total_demand_le_capacity hp
  rw [hphase, Delta_eq] at h
  norm_num at h
  have hi : ∑ i, (c.part i).model.intake ≤ 3 * Real.pi := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hin i)
  linarith [Real.pi_lt_d2]

/-! ## Labels and boundary

The composite reads its parts' labels up to one global shift (`CompositeExecution.reads_up_to_shift`).
Take colour labels in the triality group `ZMod 3` (D4's three carrier classes). The total label of
`n` parts moves by `n g` under a shift `g` (`total_shift`), so it is readable exactly when `n g = 0`
for every `g`: for three parts, every shift (`three_parts_total_readable`); for one part, no nonzero
shift (`one_part_total_unreadable`). A baryon's total colour is readable; a lone quark's is not.

Boundary: a colour singlet sends no mean colour flux across its boundary (E8Action `ColourSinglet`),
so the incident load is zero and the transfer is admissible for any nonnegative reserve
(`no_flux_admissible`). -/

/-- The total label moves by `n g` under a global shift `g`. -/
theorem total_shift {n : ℕ} (label : Fin n → ZMod 3) (g : ZMod 3) :
    ∑ i, (label i + g) = ∑ i, label i + n • g := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- **Three parts: the total colour is unchanged by every shift.** -/
theorem three_parts_total_readable (label : Fin 3 → ZMod 3) (g : ZMod 3) :
    ∑ i, (label i + g) = ∑ i, label i := by
  rw [total_shift]
  have : (3 : ℕ) • g = 0 := by
    rw [nsmul_eq_mul]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [h3, zero_mul]
  rw [this, add_zero]

/-- **One part: a nonzero shift changes the total**, so a lone label is not readable. -/
theorem one_part_total_unreadable (label : Fin 1 → ZMod 3) (g : ZMod 3) (hg : g ≠ 0) :
    ∑ i, (label i + g) ≠ ∑ i, label i := by
  rw [total_shift]
  intro h
  apply hg
  simpa using h


/-- **A quark–antiquark pair: the total colour is unchanged by every shift.** The antiquark's label
moves the opposite way (`-g`), so a meson's total label is readable for any colour group; a lone
quark's is not (`one_part_total_unreadable`). -/
theorem pair_total_readable {G : Type*} [AddCommGroup G] (a b g : G) : (a + g) + (b - g) = a + b := by
  abel

/-- **No colour flux out: the boundary transfer is admissible.** -/
theorem no_flux_admissible (reserve source load : ℝ) (hr : 0 ≤ reserve) :
    PersistenceMechanics.ImpedanceMatching.Admissible 0 reserve source load := by
  unfold PersistenceMechanics.ImpedanceMatching.Admissible
    PersistenceMechanics.ImpedanceMatching.reflected
  simpa using hr

/-! ## Absolute labels: charge and baryon number

Colour is read relative to a reference part, up to a global shift (`three_parts_total_readable`).
Charge and baryon number are not read that way. Each part carries them as an eigenvalue of an
operator with an absolute zero: the charge generator on the part's substrate channel
(`Nucleon.Q_slotChannel`; for a record, `ParticleSubstrate.RecordLabels.lifted_charge`) and the colour
axis's `1/3` (`Nucleon.baryon_from_three_colours`). So the whole's label is the sum of its parts'
eigenvalues, with no shift to quotient by, and a lone part's charge is readable too.

`nucleon_labels`: the nucleon's charge is the sum of its three substrate channel charges, `1` for the
proton and `0` for the neutron, and its baryon number is `1`.

Boundary. Unlike colour, electric flux crosses a charged nucleon's boundary: every shell around the
proton carries flux (`FluxShells.gauss_center`, centre charge `1`). The proton persists, so by
`FluxShells.persisting_source_no_floor` its electric flux has links as cheap as any `c > 0`
(`proton_flux_no_floor`), under the supplied shell and demand hypotheses. The proton's
persistence is an input; `Execution.HandoffUpdate.closed` is a weight-conservation example,
not its six-pillar instance. -/

/-- **The nucleon's absolute labels.** Charge is the sum of the three substrate channel charges;
it is `1` for the proton, `0` for the neutron; baryon number is `1`. -/
theorem nucleon_labels (n : Nucleon) :
    ((Nucleon.charge n : ℚ) : ℂ) =
        ∑ i : Fin 3, ParticleAction.ChargeProtocols.Q
          (Nucleon.slotChannel i (Nucleon.content n i)) ∧
      Nucleon.charge .proton = 1 ∧ Nucleon.charge .neutron = 0 ∧ Nucleon.baryon n = 1 := by
  refine ⟨?_, Nucleon.proton_charge, Nucleon.neutron_charge, Nucleon.baryon_one n⟩
  rw [← Nucleon.charge_eq_channels]
  simp [Nucleon.charge]

/-- **The proton's electric flux has no floor.** A persisting record that pays for every shell
around the proton's charge (each shell gauge-invariant: interior links cancel, `hinv`) has, for
every `c > 0`, a flux-carrying shell link costing less than `c`. -/
theorem proton_flux_no_floor {E : Type*} [NormedAddCommGroup E] {P : Type*}
    [ProtocolReading P] (m : Model E P) (hp : Persists m) {ι κ : Type*} [DecidableEq κ]
    (inner : ℕ → Finset ι) (shell : ℕ → Finset κ) (a : ι → ℚ) (bdry : κ → ℚ)
    (hinv : ∀ n, Nucleon.charge .proton + ∑ i ∈ inner n, (a i - a i) + ∑ l ∈ shell n, bdry l = 0)
    (hdisj : Pairwise (Function.onFun Disjoint shell)) (cost : κ → ℝ) (hnn : ∀ l, 0 ≤ cost l)
    (hdemand : ∀ N : ℕ, ∑ l ∈ (Finset.range N).biUnion shell, cost l ≤ m.demand) (c : ℝ)
    (hc : 0 < c) : ∃ l, bdry l ≠ 0 ∧ cost l < c := by
  have hsrc : Nucleon.charge .proton ≠ 0 := by rw [Nucleon.proton_charge]; norm_num
  exact PersistenceMechanics.FluxShells.persisting_source_no_floor m hp cost shell hdisj
    (fun l => bdry l ≠ 0)
    (fun n => PersistenceMechanics.FluxShells.gauss_center (inner n) (shell n) _ a bdry (hinv n) hsrc)
    hnn hdemand c hc

/-! ## The nucleon assembled

Three light records (`MovingRecord.LightParams.record`: light mass `m`, motion `epsilon`), a
binding Protocol `b`, and the interface: additional demand the unserved cone phase, capacity `cap`, colour
labels `0, 1, 2` relative to part `0`, no incident flux. `nucleon_persists`: with each part's
eigenphase within `pi`, a coherent binding, `Delta <= cap + 3 pi` and a nonnegative reserve, the nucleon
persists, given its whole (the record of its collective coordinates, `w`) persists. With `nucleon_binding_capacity` (any persisting nucleon has `cap > 10 pi`) this brackets
the binding's capacity. Inputs: the light masses (E8Action TODO, calibration chain), the binding
Protocol, the capacity value. -/

open E8Action.Execution.MovingRecord in
private theorem three_light_phase_le (q : Fin 3 → LightParams) (τ : ℝ)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi) :
    ∑ i, lightEnergy (q i).ε (q i).m * τ ≤ 3 * Real.pi := by
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hq i)

open E8Action.Execution.MovingRecord PersistenceMechanics.UnitaryPillars in
/-- A conditional nucleon cone allocation. The interface pays only the unmet part of the
cone phase; under the one-line part bounds this is exactly `Delta - sum demand`.
The whole record and the relation of this cone allocation to the full mass ledger are inputs. -/
def nucleon {Q : Type*} (q : Fin 3 → LightParams) (τ : ℝ) (hτ : 0 < τ) (b : Q) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) :
    CompositeExecution ℝ UnitaryProtocol Q 3 (ZMod 3) where
  part i := (q i).record τ hτ
  binding := b
  whole := w
  interface :=
    { overhead := max 0 ((Delta : ℝ) - ∑ i, lightEnergy (q i).ε (q i).m * τ)
      overhead_nonneg := le_max_left _ _
      capacity := cap
      label := ![0, 1, 2]
      ref := 0
      incident := 0
      reserve := reserve
      source := 1
      load := 1 }

open E8Action.Execution.MovingRecord PersistenceMechanics.UnitaryPillars in
/-- The parts and additional interface demand book the cone's total phase once. -/
theorem nucleon_phase_partition {Q : Type*} (q : Fin 3 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (b : Q) (cap reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi) :
    (nucleon q τ hτ b cap reserve w).interface.overhead +
      ∑ i, ((nucleon q τ hτ b cap reserve w).part i).model.demand = Delta := by
  have hs := three_light_phase_le q τ hq
  have hnonneg : 0 ≤ (Delta : ℝ) - ∑ i, lightEnergy (q i).ε (q i).m * τ := by
    norm_num only [Delta_eq, Nat.cast_ofNat]
    linarith [Real.pi_lt_d2]
  change max 0 ((Delta : ℝ) - ∑ i, lightEnergy (q i).ε (q i).m * τ) +
    (∑ i, lightEnergy (q i).ε (q i).m * τ) = Delta
  rw [max_eq_right hnonneg]
  ring

open E8Action.Execution.MovingRecord PersistenceMechanics.UnitaryPillars in
/-- **The nucleon persists** given its parts, a coherent binding and enough capacity. -/
theorem nucleon_persists {Q : Type*} [ProtocolReading Q] (q : Fin 3 → LightParams) (τ : ℝ)
    (hτ : 0 < τ) (b : Q) (cap reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol)
    (hw : w.Persists) (hb : ProtocolReading.Coherent b)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi) (hcap : (Delta : ℝ) ≤ cap + 3 * Real.pi)
    (hr : 0 ≤ reserve) : (nucleon q τ hτ b cap reserve w).Persists := by
  have hpart : ∀ i, ((nucleon q τ hτ b cap reserve w).part i).Persists := fun i =>
    E8Action.Execution.RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _ (hq i)
  have hphase := nucleon_phase_partition q τ hτ b cap reserve w hq
  refine ⟨hpart, hb, ?_, no_flux_admissible reserve 1 1 hr, hw⟩
  have hslack : (nucleon q τ hτ b cap reserve w).slack =
      3 * Real.pi - ∑ i, ((nucleon q τ hτ b cap reserve w).part i).model.demand := by
    rw [CompositeExecution.slack, Finset.sum_sub_distrib]
    congr 1
    change (∑ _i : Fin 3, (Real.pi : ℝ)) = 3 * Real.pi
    simp
  rw [hslack]
  change _ ≤ cap + _
  linarith

open E8Action.Execution.MovingRecord PersistenceMechanics.UnitaryPillars

/-- Closure reads exactly the three catalogue objects used by the slots,
including their colour indices. -/
theorem slot_catalogue (n : Nucleon) :
    List.ofFn (fun i => (n.content i).object i) = n.toComposite := by
  cases n <;> rfl

/-- The slot chooses the species and hence its mass and motion. The
binding sees the same slots by `slot_catalogue`. The general constructor
remains available for the pre-handoff allocation in NeutronTransition. -/
def slotNucleon (n : Nucleon) (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (cap reserve : ℝ) (w : AdmittedExecution ℝ UnitaryProtocol) :=
  nucleon (fun i => q (n.content i)) τ hτ (HadronForm.coverBinding n.toComposite) cap reserve w

theorem closed_nucleon_persists (n : Nucleon) (hc : HadronForm.Closes n.toComposite)
    (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (hw : w.Persists)
    (hq : ∀ k, lightEnergy (q k).ε (q k).m * τ ≤ Real.pi) (hcap : (Delta : ℝ) ≤ cap + 3 * Real.pi)
    (hr : 0 ≤ reserve) : (slotNucleon n q τ hτ cap reserve w).Persists :=
  nucleon_persists (fun i => q (n.content i)) τ hτ _ cap reserve w hw
    (HadronForm.coverBinding_coherent hc) (fun i => hq (n.content i)) hcap hr

/-- One up record and one down record parametrize both compositions. -/
theorem proton_neutron_bindings
    (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ) (cap reserve : ℝ)
    (w : AdmittedExecution ℝ UnitaryProtocol) (hw : w.Persists)
    (hq : ∀ k, lightEnergy (q k).ε (q k).m * τ ≤ Real.pi) (hcap : (Delta : ℝ) ≤ cap + 3 * Real.pi)
    (hr : 0 ≤ reserve) :
    (slotNucleon .proton q τ hτ cap reserve w).Persists ∧
      (slotNucleon .neutron q τ hτ cap reserve w).Persists :=
  ⟨closed_nucleon_persists .proton HadronForm.proton_closes q τ hτ cap reserve w hw hq hcap hr,
    closed_nucleon_persists .neutron HadronForm.neutron_closes q τ hτ cap reserve w hw hq hcap hr⟩

/-! ## The whole at rest

Reading (cited): a composite at rest has a collective record that sits on its site, a pure time
step with no motion. That is the rest execution every record at rest has (E8Action
`RestExecution`, `RestProtocol.rest_record_six_pillars`): Toll one tick, Governor gain one (the
update is unitary), Map tolerance π, Margin the site cell, Protocol the rest hop, Capacity π per
tick. Its eigenphase θ is not booked in the nucleon ledger: the parts and the interface book the
cone's Δ per tick (`nucleon_phase_partition`). So the whole is no longer an opaque input; its
remaining inputs are the rest detuning `d` and its own phase θ. -/

/-- The nucleon's whole at rest, as an admitted execution. -/
def wholeAtRest (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) : AdmittedExecution ℝ UnitaryProtocol :=
  RestExecution.restExecution (RestProtocol.actualRestProtocol d hd) θ hθ

/-- The whole at rest persists, so it has all six pillars (`AdmittedExecution.six_pillars`). -/
theorem wholeAtRest_persists (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    (wholeAtRest d hd θ hθ).Persists :=
  RestProtocol.rest_record_persists d hd θ hθ hπ

/-- **Both nucleons persist with a derived whole.** Parts from the slots, binding from closure,
whole at rest: no supplied execution remains. -/
theorem proton_neutron_persist_at_rest
    (q : Quark → LightParams) (τ : ℝ) (hτ : 0 < τ) (cap reserve : ℝ)
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi)
    (hq : ∀ k, lightEnergy (q k).ε (q k).m * τ ≤ Real.pi) (hcap : (Delta : ℝ) ≤ cap + 3 * Real.pi)
    (hr : 0 ≤ reserve) :
    (slotNucleon .proton q τ hτ cap reserve (wholeAtRest d hd θ hθ)).Persists ∧
      (slotNucleon .neutron q τ hτ cap reserve (wholeAtRest d hd θ hθ)).Persists :=
  proton_neutron_bindings q τ hτ cap reserve _ (wholeAtRest_persists d hd θ hθ hπ) hq hcap hr

end HadronAction.NucleonInterface
