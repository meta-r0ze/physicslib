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

/-! ## Slots and the common clock for any number of parts -/

/-- The mode records of `n` line parts. -/
def lineParts {n : ℕ} (q : Fin n → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ)
    (hτ : 0 < τ) (i : Fin n) := (q i).record τ hτ

theorem lineParts_demand {n : ℕ} (q : Fin n → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin n) :
    (lineParts q τ hτ i).model.demand = lightEnergy (q i).ε (q i).m * τ := rfl

abbrev LineSlots (n : ℕ) := Fin n → ℕ × (Fin 2 → ℂ)

/-- The last tick completed by every slot: the minimum over the `n` slot clocks. On the orbit all
projections agree. -/
noncomputable def lineClock {n : ℕ} [NeZero n] (x : LineSlots n) : ℕ :=
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun i => (x i).1)

theorem lineClock_le {n : ℕ} [NeZero n] (x : LineSlots n) (i : Fin n) :
    lineClock x ≤ (x i).1 := by
  unfold lineClock
  exact Finset.inf'_le (fun j => (x j).1) (Finset.mem_univ i)

theorem lineClock_eq_const {n : ℕ} [NeZero n] (x : LineSlots n) (t : ℕ)
    (h : ∀ i, (x i).1 = t) : lineClock x = t := by
  unfold lineClock
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  apply le_antisymm
  · exact Finset.inf'_le (fun j => (x j).1) (Finset.mem_univ 0) |>.trans (le_of_eq (h 0))
  · exact Finset.le_inf' Finset.univ_nonempty (fun j => (x j).1)
      (fun j _ => by rw [h j])

theorem lineClock_onto {n : ℕ} [NeZero n] : Function.Surjective (lineClock (n := n)) := by
  intro t
  refine ⟨fun _ => (t, 0), ?_⟩
  exact lineClock_eq_const _ t (fun _ => rfl)

section
variable {n : ℕ} [NeZero n] (q : Fin n → LightParams) (τ : ℝ) (hτ : 0 < τ)

theorem lineClock_step (x : LineSlots n) :
    lineClock (jointTick (lineParts q τ hτ) x) = lineClock x + 1 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (f := fun j => (x j).1) Finset.univ_nonempty
  have hcoord (j : Fin n) :
      ((jointTick (lineParts q τ hτ) x) j).1 = (x j).1 + 1 := rfl
  unfold lineClock
  rw [show (fun j => ((jointTick (lineParts q τ hτ) x) j).1) =
      (fun j => (x j).1 + 1) by funext j; exact hcoord j]
  apply le_antisymm
  · have hle := Finset.inf'_le (fun j => (x j).1 + 1) (Finset.mem_univ i)
    rw [hmin]
    exact hle
  · rw [hmin]
    exact Finset.le_inf' Finset.univ_nonempty (fun j => (x j).1 + 1) (fun j _ => by
      have hj := Finset.inf'_le (fun j => (x j).1) (Finset.mem_univ j)
      rw [hmin] at hj
      exact Nat.succ_le_succ hj)

theorem lineClock_lumpable : Lumpable (jointTick (lineParts q τ hτ)) lineClock := by
  intro x y he
  exact (lineClock_step q τ hτ x).trans
    ((congrArg Nat.succ he).trans (lineClock_step q τ hτ y).symm)

def lineAtTick (t : ℕ) : LineSlots n :=
  (jointTick (lineParts q τ hτ))^[t] (jointStart (lineParts q τ hτ))

omit [NeZero n] in
theorem line_slot_time (t : ℕ) (i : Fin n) : (lineAtTick q τ hτ t i).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold lineAtTick
    rw [Function.iterate_succ_apply']
    exact congrArg Nat.succ ih

theorem line_clock_time (t : ℕ) : lineClock (lineAtTick q τ hτ t) = t :=
  lineClock_eq_const _ t (fun i => line_slot_time q τ hτ t i)

end

/-! ## The two-part specialization -/

/-- The two actual mode records, in slot order. -/
def pairParts (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ)
    (i : Fin 2) := lineParts q τ hτ i

abbrev PairSlots := LineSlots 2

/-- The last tick completed by both slots (the `n = 2` case of `lineClock`). -/
def pairClock (x : PairSlots) : ℕ := lineClock x

theorem pairClock_eq_min (x : PairSlots) : pairClock x = min (x 0).1 (x 1).1 := by
  let _ : Nonempty (Fin 2) := ⟨⟨0, by decide⟩⟩
  unfold pairClock lineClock
  apply le_antisymm
  · exact le_min (Finset.inf'_le (fun j => (x j).1) (Finset.mem_univ 0))
      (Finset.inf'_le (fun j => (x j).1) (Finset.mem_univ 1))
  · exact Finset.le_inf' Finset.univ_nonempty (fun i => (x i).1) (fun i _ => by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _)

theorem pairParts_demand (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (i : Fin 2) :
    (pairParts q τ hτ i).model.demand = lightEnergy (q i).ε (q i).m * τ := rfl

theorem pair_clock_onto : Function.Surjective pairClock := lineClock_onto

section
variable (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)

theorem pair_clock_step (x : PairSlots) :
    pairClock (jointTick (pairParts q τ hτ) x) = pairClock x + 1 :=
  lineClock_step q τ hτ x

theorem pair_clock_lumpable : Lumpable (jointTick (pairParts q τ hτ)) pairClock :=
  lineClock_lumpable q τ hτ

def pairAtTick (t : ℕ) : PairSlots := lineAtTick q τ hτ t

theorem pair_slot_time (t : ℕ) (i : Fin 2) : (pairAtTick q τ hτ t i).1 = t :=
  line_slot_time q τ hτ t i

theorem pair_clock_time (t : ℕ) : pairClock (pairAtTick q τ hτ t) = t :=
  line_clock_time q τ hτ t

end

/-! ## The interface and the n-part execution -/

/-- An `n`-part interface: overhead `ov`, own capacity `cap`, no incident flux. -/
def lineInterfaceWithCapacity {n : ℕ} [NeZero n] (ov : ℝ) (hov : 0 ≤ ov) (cap : ℝ) :
    PersistenceMechanics.Execution.Interface n (Fin n) :=
  { overhead := ov, overhead_nonneg := hov, capacity := cap, label := id, ref := 0,
    incident := 0, reserve := 0, source := 1, load := 1 }

/-- The pair interface: the `n = 2` case of `lineInterfaceWithCapacity`. -/
def pairInterfaceWithCapacity (ov : ℝ) (hov : 0 ≤ ov) (cap : ℝ) :
    PersistenceMechanics.Execution.Interface 2 (Fin 2) :=
  lineInterfaceWithCapacity ov hov cap

/-- π⁰ has no interface line: capacity `0`. -/
def pairInterface (ov : ℝ) (hov : 0 ≤ ov) :
    PersistenceMechanics.Execution.Interface 2 (Fin 2) :=
  pairInterfaceWithCapacity ov hov 0

/-- An `n`-part light-line execution on the common clock: `n` parts, the supplied binding, the
supplied interface and the rest whole. π (n = 2) and K (n = 7) share this construction. -/
def lineExecution {n : ℕ} [NeZero n] (q : Fin n → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (binding : UnitaryProtocol) (iface : PersistenceMechanics.Execution.Interface n (Fin n))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  ofCoarse (lineParts q τ hτ) binding iface lineClock lineClock_onto
    (lineClock_lumpable q τ hτ) (RestExecution.trace θ)
    (RestExecution.model (RestProtocol.actualRestProtocol d hd) θ hθ)
    (fun t => congrArg (RestExecution.trace θ) (line_clock_time q τ hτ t).symm)

/-- A two-part light-pair execution: the `n = 2` case with the derived open-pair binding. -/
def pairExecution (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  lineExecution q τ hτ openPairBinding iface d hd θ hθ

/-- The π⁰ execution with an induced whole on the pair's common clock and no interface line. -/
def pion0Execution (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  pairExecution q τ hτ (pairInterface ov hov) d hd θ hθ

theorem lineExecution_linked {n : ℕ} [NeZero n] (q : Fin n → LightParams) (τ : ℝ)
    (hτ : 0 < τ) (binding : UnitaryProtocol)
    (iface : PersistenceMechanics.Execution.Interface n (Fin n))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (lineExecution q τ hτ binding iface d hd θ hθ).WholeLinked :=
  ofCoarse_linked (lineParts q τ hτ) binding iface lineClock lineClock_onto
    (lineClock_lumpable q τ hτ) (RestExecution.trace θ)
    (RestExecution.model (RestProtocol.actualRestProtocol d hd) θ hθ)
    (fun t => congrArg (RestExecution.trace θ) (line_clock_time q τ hτ t).symm)

theorem pairExecution_linked (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (pairExecution q τ hτ iface d hd θ hθ).WholeLinked :=
  lineExecution_linked q τ hτ openPairBinding iface d hd θ hθ

theorem lineExecution_pillars {n : ℕ} [NeZero n] (q : Fin n → LightParams) (τ : ℝ)
    (hτ : 0 < τ) (binding : UnitaryProtocol)
    (iface : PersistenceMechanics.Execution.Interface n (Fin n))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    let m := (lineExecution q τ hτ binding iface d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  RestExecution.restExecution_six_pillars _ (RestProtocol.actualRestProtocol_coherent d hd) θ hθ hπ

theorem pairExecution_pillars (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (iface : PersistenceMechanics.Execution.Interface 2 (Fin 2))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    let m := (pairExecution q τ hτ iface d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  lineExecution_pillars q τ hτ openPairBinding iface d hd θ hθ hπ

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

/-- **An `n`-part line execution persists** with a coherent binding, given part phase bounds and
the fit of the interface overhead in capacity plus the `n` parts' slack. -/
theorem lineExecution_persists {n : ℕ} [NeZero n]
    (q : Fin n → LightParams) (τ : ℝ) (hτ : 0 < τ) (binding : UnitaryProtocol)
    (iface : PersistenceMechanics.Execution.Interface n (Fin n))
    (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hb : binding.Coherent) (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : iface.overhead ≤ iface.capacity +
      ((n : ℝ) * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ))
    (hinc : iface.incident = 0) (hres : iface.reserve = 0)
    (hsrc : iface.source = 1) (hload : iface.load = 1) :
    (lineExecution q τ hτ binding iface d hd θ hθ).Persists := by
  have hpart : ∀ i, ((lineExecution q τ hτ binding iface d hd θ hθ).part i).Persists := fun i =>
    RestExecution.restExecution_persists _
      (movingProtocol_coherent (q i).ε (q i).m _ (q i).hε _ _ (q i).hm) _ _ (hq i)
  have hslack : (lineExecution q τ hτ binding iface d hd θ hθ).slack =
      (n : ℝ) * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ := by
    unfold CompositeExecution.slack
    rw [Finset.sum_sub_distrib]
    change (∑ _i : Fin n, (Real.pi : ℝ)) -
        (∑ i : Fin n, lightEnergy (q i).ε (q i).m * τ) =
      (n : ℝ) * Real.pi - ∑ i : Fin n, lightEnergy (q i).ε (q i).m * τ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hpart, hb, ?_, ?_,
    RestProtocol.rest_record_persists d hd θ hθ hπ⟩
  · rw [hslack]
    exact hfit
  · change ImpedanceMatching.Admissible iface.incident iface.reserve iface.source iface.load
    rw [hinc, hres, hsrc, hload]
    exact HadronAction.NucleonInterface.no_flux_admissible 0 1 1 le_rfl

/-- **A light-pair execution persists** with the derived open binding. -/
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
  have hfit2 : iface.overhead ≤ iface.capacity +
      (((2 : ℕ) : ℝ) * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ) := by
    simpa using hfit
  exact lineExecution_persists q τ hτ openPairBinding iface d hd θ hθ
    openPairBinding_coherent hπ hq hfit2 hinc hres hsrc hload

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
    (by simpa [pairInterface, pairInterfaceWithCapacity, lineInterfaceWithCapacity] using hfit)
    rfl rfl rfl rfl

end HadronAction.PionExecution
