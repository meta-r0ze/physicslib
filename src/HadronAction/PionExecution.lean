import HadronSubstrate.Composite
import HadronSubstrate.ChannelShares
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
binding Protocol derived from the pair's own exchange: `openPairBinding`.
The open pair's two cover orientations have opposite signs, so the drives are `+1`, `-1`; the
exchange that locks them is the single symmetric q↔q̄ flip over the 14 type-preserving quark
channels, whose share is `ChannelShares.unitShare = 1/14`. The coupling is that flip share, so it
is nonzero and the binding is coherent (`openPairBinding_coherent`). The same `unitShare` is the
pion content flip term (`CompositeTemplate.pion_content`): the content flip and the binding
coupling are one object; the binding overhead price remains the separate row term.
The cover binding is excluded by `open_cover_not_coherent`.
Named reading: PM-5's one symmetric flip per cycle (`pion_content`); if that reading is not used,
the narrower premise is that the q↔q̄ exchange is nonzero.
-/

noncomputable section
namespace HadronAction.PionExecution

open PersistenceMechanics Execution
open PersistenceMechanics.Execution.CompositeExecution
open PersistenceMechanics.ReversibleEncoding
open PersistenceMechanics.PillarNecessity
open PersistenceMechanics.UnitaryPillars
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

/-- An open meson's binding Protocol cannot be its cover stream binding; the cover binding has no
marker. The derived open-pair binding is `openPairBinding`, not the cover binding. -/
theorem pion0_cover_not_coherent :
    ¬ (HadronForm.coverBinding HadronSubstrate.Composite.pion0).Coherent :=
  open_cover_not_coherent HadronForm.pion0_open

/-! ## The open-pair binding Protocol -/

/-- The single symmetric q↔q̄ flip share over the 14 type-preserving quark channels is nonzero. -/
theorem unitShare_ne_zero : HadronSubstrate.ChannelShares.unitShare ≠ 0 := by
  unfold HadronSubstrate.ChannelShares.unitShare HadronSubstrate.ChannelShares.quarkChannels
  norm_num

/-- **The light open q q̄ binding.** The pair's two components are its opposite cover orientations
(`HadronForm.cover_u`: `u` covers one orientation with `+1`, `ubar` the reverse with `-1`), so the
drives are `+1` and `-1`. Their exchange is the single symmetric q↔q̄ flip over the 14
type-preserving quark channels, whose share is `ChannelShares.unitShare` (`unitShare_symmetric`,
the same flip as in HadronConstants `CompositeTemplate.pion_content`). The coupling is that flip
share; it is nonzero, so with the exchange the pair is a locked eigenmode and without it the
opposite drives wind apart (`unitary_protocol_necessary`, `movingProtocol_coherent`). -/
def openPairBinding : UnitaryProtocol :=
  movingProtocol 1 HadronSubstrate.ChannelShares.unitShare
    (lightEnergy 1 HadronSubstrate.ChannelShares.unitShare)
    (by norm_num)
    (lightMode 1 HadronSubstrate.ChannelShares.unitShare)
    (lightMode_both 1 HadronSubstrate.ChannelShares.unitShare unitShare_ne_zero)

/-- The binding's coupling is the symmetric flip share: the q↔q̄ flip is the coupling. -/
theorem openPairBinding_coupling :
    openPairBinding.J = (HadronSubstrate.ChannelShares.unitShare : ℂ) := rfl

theorem openPairBinding_ne_zero : openPairBinding.J ≠ 0 := by
  rw [openPairBinding_coupling]
  exact Complex.ofReal_ne_zero.mpr unitShare_ne_zero

/-- **The open light q q̄ binding is coherent.** -/
theorem openPairBinding_coherent : openPairBinding.Coherent :=
  movingProtocol_coherent 1 HadronSubstrate.ChannelShares.unitShare
    (lightEnergy 1 HadronSubstrate.ChannelShares.unitShare)
    (by norm_num)
    (lightMode 1 HadronSubstrate.ChannelShares.unitShare)
    (lightMode_both 1 HadronSubstrate.ChannelShares.unitShare unitShare_ne_zero)
    unitShare_ne_zero

/-! ## Two-part slots and the common clock -/

/-- The two actual mode records, in slot order. -/
def pairParts (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ)
    (i : Fin 2) := (q i).record τ hτ

abbrev PairSlots := Fin 2 → ℕ × (Fin 2 → ℂ)

/-- The last tick completed by both slots. Minimum is the symmetric extension to skew tuples used
here. On the orbit both projections agree. -/
def pairClock (x : PairSlots) : ℕ := min (x 0).1 (x 1).1

theorem pairParts_demand (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin 2) :
    (pairParts q τ hτ i).model.demand = lightEnergy (q i).ε (q i).m * τ := rfl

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

/-! ## The interface and the pair execution -/

/-- The pair interface: overhead `ov`, own capacity `cap`, no incident flux. -/
def pairInterfaceWithCapacity (ov : ℝ) (hov : 0 ≤ ov) (cap : ℝ) :
    PersistenceMechanics.Execution.Interface 2 (Fin 2) :=
  { overhead := ov, overhead_nonneg := hov, capacity := cap, label := id, ref := 0,
    incident := 0, reserve := 0, source := 1, load := 1 }

/-- π⁰ has no interface line: capacity `0`. -/
def pairInterface (ov : ℝ) (hov : 0 ≤ ov) :
    PersistenceMechanics.Execution.Interface 2 (Fin 2) :=
  pairInterfaceWithCapacity ov hov 0

/-- A two-part light-pair execution on the common clock: the derived open-pair binding
`openPairBinding`, the supplied interface and the rest whole. π⁰ and π⁺ share this construction. -/
def pairExecution (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  ofCoarse (pairParts q τ hτ) openPairBinding iface pairClock pair_clock_onto
    (pair_clock_lumpable q τ hτ) (RestExecution.trace θ)
    (RestExecution.model (RestProtocol.actualRestProtocol d hd) θ hθ)
    (fun t => congrArg (RestExecution.trace θ) (pair_clock_time q τ hτ t).symm)

/-- The π⁰ execution with an induced whole on the pair's common clock and no interface line. -/
def pion0Execution (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  pairExecution q τ hτ (pairInterface ov hov) d hd θ hθ

theorem pairExecution_linked (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (pairExecution q τ hτ iface d hd θ hθ).WholeLinked :=
  ofCoarse_linked (pairParts q τ hτ) openPairBinding iface pairClock
    pair_clock_onto (pair_clock_lumpable q τ hτ) (RestExecution.trace θ)
    (RestExecution.model (RestProtocol.actualRestProtocol d hd) θ hθ)
    (fun t => congrArg (RestExecution.trace θ) (pair_clock_time q τ hτ t).symm)

theorem pairExecution_pillars (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    let m := (pairExecution q τ hτ iface d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  RestExecution.restExecution_six_pillars _ (RestProtocol.actualRestProtocol_coherent d hd) θ hθ hπ

theorem pion0_linked (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (pion0Execution q τ hτ ov hov d hd θ hθ).WholeLinked :=
  pairExecution_linked q τ hτ (pairInterface ov hov) d hd θ hθ

theorem pion0_pillars (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (pion0Execution q τ hτ ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  pairExecution_pillars q τ hτ (pairInterface ov hov) d hd θ hθ hπ

/-! ## Persistence -/

/-- **A light-pair execution persists** with the derived open binding, given part phase bounds
and the fit of the interface overhead in capacity plus the two parts' slack. -/
theorem pairExecution_persists
    (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : iface.overhead ≤ iface.capacity +
      (2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ))
    (hinc : iface.incident = 0) (hres : iface.reserve = 0)
    (hsrc : iface.source = 1) (hload : iface.load = 1) :
    (pairExecution q τ hτ iface d hd θ hθ).Persists := by
  have hpart : ∀ i, ((pairExecution q τ hτ iface d hd θ hθ).part i).Persists := fun i =>
    RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _ (hq i)
  have hslack : (pairExecution q τ hτ iface d hd θ hθ).slack =
      2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ := by
    unfold CompositeExecution.slack
    rw [Finset.sum_sub_distrib]
    congr 1
    change (∑ _i : Fin 2, (Real.pi : ℝ)) = 2 * Real.pi
    simp
  refine ⟨hpart, openPairBinding_coherent, ?_, ?_,
    RestProtocol.rest_record_persists d hd θ hθ hπ⟩
  · rw [hslack]
    exact hfit
  · change ImpedanceMatching.Admissible iface.incident iface.reserve iface.source iface.load
    rw [hinc, hres, hsrc, hload]
    exact HadronAction.NucleonInterface.no_flux_admissible 0 1 1 le_rfl

/-- **The π⁰ execution persists** with its derived binding, given part phase bounds and the fit of
the binding overhead in the two parts' slack. No binding input remains. -/
theorem pion0_persists
    (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ 2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ) :
    (pion0Execution q τ hτ ov hov d hd θ hθ).Persists :=
  pairExecution_persists q τ hτ (pairInterface ov hov) d hd θ hθ hπ hq
    (by simpa [pairInterface, pairInterfaceWithCapacity] using hfit) rfl rfl rfl rfl

end HadronAction.PionExecution
