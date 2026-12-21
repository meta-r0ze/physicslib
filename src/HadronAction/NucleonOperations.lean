import E8Action.PairSubRecord
import HadronAction.ClosedHold
import HadronAction.InterfaceBilling
import HadronAction.NucleonContent
import HadronSubstrate.SingletReference
import ParticleConstants.UnitSubsumption
import PersistenceMechanics.TickRegistration

/-! # Local work and counterfactual credits on the nucleon clock -/
noncomputable section
namespace HadronAction.NucleonInventory
open PersistenceMechanics OperationalBilling HadronSubstrate E8Substrate.E8Values
open ParticleConstants.BoundaryInterface

/-- The local partition used by inventory exhausts even a signed adjustment.
Subsumption can prevent an extra bill. To subtract a unit one must identify
an occurrence present in a different, gross inventory. -/
theorem no_whole_offset {X : Type} [Fintype X] (B : Cycle X Owner 43) (δ : ℝ) :
    (∑ a, B.accountWork a) + δ = (∑ t, B.workAt t) ↔ δ = 0 := by
  rw [B.accounts_total, B.workAt_total, add_eq_left]

/-- Even granting the fermion convention on cover returns, both closed
records have the same zero additional existence bill. -/
theorem cover_existence {x : Composite} (hx : HadronForm.Closes x)
    {u : ℕ → ℝ} (hu : ParticleConstants.UnitSubsumption.ConfigurationImpliesExistence u) :
    u (HadronForm.coverReturns x).card = 0 := by
  rw [HadronForm.closed_cover_returns hx]
  exact hu.2 2 (by decide)

/-- A singlet has one valid held return but no off-refresh colour landing.
Identifying its electric re-establishment with the refresh event would
require the same owner, state update and paid tick in the gross bill. -/
theorem singlet_landings {T : Type} [DecidableEq T]
    (r : Fin 3 × Fin 3 × Fin 3) (hr : r ∈ E8Action.PairSubRecord.baryonColours)
    (w : List (TickRegistration.Step T (Fin 3 × Fin 3 × Fin 3)))
    (hw : ∀ s ∈ w, s.2 ∈ E8Action.PairSubRecord.baryonColours) :
    TickRegistration.registered r w = ∅ := by
  have hc := E8Action.PairSubRecord.baryonColours_card.trans
    E8Action.PairSubRecord.baryonColourStates_eq
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
  apply TickRegistration.return_free
  intro s hs
  have h := hw s hs
  rw [hx, Finset.mem_singleton] at hr h
  exact h.trans hr.symm

/-- A proposed funding event at the interface. Its occurrence in the gross
baseline, and transitivity on four claimants, require an actual service. -/
def referenceVisit (t : Fin 43) : Cycle Unit Owner 43 :=
  ⟨fun _ => t, fun _ => .inr true, fun _ => 1, fun _ => zero_le_one⟩

theorem reference_funding (t : Fin 43) (f : Fin D → ℝ)
    (hs : ∀ σ : Equiv.Perm (Fin D), ∀ i, f (σ i) = f i) :
    (∑ i, f i) = (∑ s, (referenceVisit t).workAt s) ↔
      ∀ i, -f i = Units.inverseD := by
  rw [Cycle.workAt_total, show (∑ x, (referenceVisit t).price x) = 1 by simp [referenceVisit]]
  constructor
  · intro h i
    rw [CapacityPartitioning.symmetric_share SingletReference.D_pos f 1 hs h i]
    rfl
  · intro h
    have he (i : Fin D) : f i = 1 / (D : ℝ) := neg_injective (h i)
    simp_rw [he]
    norm_num [D_eq]

/-- Two traversals of both orientation streams (HadronForm.residual_is_pair_run).
The times remain free. This is the proposed independent binding work before reuse. -/
def independentCover (atSlot : Bool × Stream → Fin 43) : Cycle (Bool × Stream) Owner 43 :=
  ⟨atSlot, fun _ => .inr false, fun p => streamPrice p.2, fun _ => Real.pi_pos.le⟩

/-- Removing those visits saves πD on the same refresh, irrespective of
placement. The one-marker word alone does not establish baseline duplication. -/
theorem covering_removed {X : Type} [Fintype X] (B : Cycle X Owner 43)
    (s : Bool × Stream → Fin 43) :
    (∑ t, B.workAt t) - (∑ t, (B.append (independentCover s)).workAt t) =
      -Real.pi * (D : ℝ) := by
  rw [Cycle.workAt_total, Cycle.workAt_total, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Cycle.append, independentCover, ParticleConstants.BoundaryInterface.Stream, streamPrice, D_eq]
  ring

/-- At a saturated cone the marker update must reuse paid work.
This says nothing about a separately provisioned intake. -/
theorem binding_headroom (p : Fin 43 → ℝ) (hp : ∀ t, 0 ≤ p t) :
    (∀ t, (43 : ℝ) + p t ≤ 43) ↔ ∀ t, p t = 0 := by
  constructor
  · intro h t
    linarith [h t, hp t]
  · intro h t
    simp [h t]

open E8Action.Execution NucleonInterface
open ParticleSubstrate.WallRestPhase ParticleSubstrate.RestWorkload

/-- Local realization of a reserved visit. A scalar occupied mode of energy
43f rotates by f on the calibrated tick. The service generating this phase
is still free. No new particle or whole operation is introduced. -/
theorem local_line (f : ℝ) (hf : 0 ≤ f) (hp : f ≤ Real.pi) (z : Fin 1 → ℂ) (t : ℕ) :
    let H := ((43 * f : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let R := fun u => (RestExecution.trace f u).reserve
    (ModeRecord.modeUpdate H (1/43)).mulVec z =
      Complex.exp ((-f : ℂ) * Complex.I) • z ∧
    0 ≤ R (t+1) - R t ∧ Real.pi - (R (t+1) - R t) = f ∧
    0 ≤ f := by
  refine ⟨?_, ?_, ?_, hf⟩
  · rw [ModeRecord.modeUpdate_mode _ z (43*f) _ (by simp [Matrix.smul_mulVec])]
    rw [show 43*f*(1/43) = f by ring, Complex.ofReal_neg]
  · simp only [RestExecution.trace, Nat.cast_add, Nat.cast_one]
    linarith
  · simp only [RestExecution.trace, Nat.cast_add, Nat.cast_one]
    ring

/-- Demand minus occupied capacity, computed from the line reserves.
The stationary split discharges the entire tick with zero outstanding debt
even if unused reserve grows. -/
theorem line_debt {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i)
    (H : ℝ) (hs : ∑ i, f i = H) :
    let debt := fun t : ℕ => (t : ℝ)*H -
      ∑ i, ((t : ℝ)*Real.pi - (RestExecution.trace (f i) t).reserve)
    (∀ t, debt t = 0) ∧ ∀ t (s : Fin 43),
      debt (t+1) = debt t + H - (interfaceLines f hf).workAt s := by
  intro debt
  have h (t : ℕ) : debt t = 0 := by
    dsimp [debt, RestExecution.trace]
    simp_rw [show ∀ x : ℝ, (t : ℝ)*Real.pi - t*(Real.pi-x) = t*x by intro x; ring]
    rw [← Finset.mul_sum, hs, sub_self]
  exact ⟨h, fun t s => by rw [h, h, line_work, hs, zero_add, sub_self]⟩

/-- Sharing the same u and d phases between uud and udd bounds each
flavour individually. Neither line count selects the split. -/
theorem shared_part_floor {u d : ℝ} (hu : u ≤ Real.pi) (hd : d ≤ Real.pi)
    (p : 43 - 11*Real.pi ≤ 2*u+d) (n : 43 - 11*Real.pi ≤ u+2*d) :
    (43 - 12*Real.pi)/2 ≤ u ∧ (43 - 12*Real.pi)/2 ≤ d ∧
    |u-d| ≤ (14*Real.pi-43)/2 := by
  rw [abs_le]
  constructor
  · linarith
  exact ⟨by linarith, by constructor <;> linarith⟩

open ParticleConstants.SupportDimension ParticleConstants.RegulationForcing ClosedHold

set_option maxHeartbeats 800000 in
/-- Check coverage for the specified closed displacement family. Neither
the support cutoff nor the genus of surfaceOf follows from this check. -/
theorem closed_coverage {x : Composite} (h : HadronForm.Closes x) :
    TierPersistence channels (regulates x) (admitted x) := by
  intro n
  rw [restores_iff_coverage]
  by_cases hn : n ≤ 2
  · unfold regulates
    simp only [admitted, topTier, h, ↓reduceIte, and_true]
    interval_cases n <;> decide +kernel
  · simp [admitted, topTier, h, hn]

/-- The binding word from cover_word, read once per refresh. Keeping
the direction distinguishes the final port from the initial one. Erasing
it makes just the last landing free. Neither projection counts wire legs. -/
theorem cover_registrations (n : Nucleon) (hc : HadronForm.Closes n.toComposite) :
    let port := fun t => (arcState 43 (HadronForm.coverBinding n.toComposite).marker t).1
    let word := (List.range 43).map fun t => (t, port (t+1))
    (TickRegistration.registered (port 0) word).card = 43 ∧
    (TickRegistration.registered (port 0).1 (word.map fun p => (p.1, p.2.1))).card = 42 := by
  simp only [HadronForm.coverBinding, hc, ↓reduceIte]
  decide +kernel

/-- On the induced unwrapped clock every successor differs from refresh.
This passive projection adds no paid whole operation. -/
theorem clock_registrations (n : Nucleon) (q : Quark → MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (start : ℕ) :
    let clock := fun t => commonClock (atTick n q τ hτ (start+t))
    let word := (List.range 43).map fun t => (t, clock (t+1))
    (TickRegistration.registered (clock 0) word).card = 43 := by
  intro clock word
  have h : TickRegistration.registered (clock 0) word = word.toFinset := by
    unfold TickRegistration.registered
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    simp [clock, clock_time]
  rw [h, List.toFinset_card_of_nodup]
  · simp [word]
  · exact List.nodup_range.map (f := fun t => (t, clock (t+1))) (by intro i j h; exact congrArg Prod.fst h)

/-- Two ports under the coherent cover retain exactly their relative
orientation. No reversal-equivariant observation distinguishes anything
else about the two directions. -/
theorem joint_held_iff {Y : Type} (g : Bool → Bool → Y) :
    (∀ a b, g (!a) (!b) = g a b) ↔
      ∃ h : Bool → Y, ∀ a b, g a b = h (Bool.xor a b) := by
  constructor
  · intro hg
    refine ⟨g false, ?_⟩
    rintro (_|_) (_|_)
    · rfl
    · rfl
    · exact hg false true
    · exact hg false false
  · rintro ⟨h, hh⟩ a b
    rw [hh, hh a b]
    cases a <;> cases b <;> rfl

/-- A unilateral error survives a common reversal. A local repair must
know the intended relative bit and which port it can write. -/
theorem relative_error (b : StreamBinding) (hb : b.Coherent) (p q : Ports) :
    Bool.xor ((step b.marker)^[43] (p.1,!p.2)).2 ((step b.marker)^[43] q).2 ≠
      Bool.xor p.2 q.2 := by
  rw [coherent_relative_held b hb]
  rcases p with ⟨_,a⟩
  rcases q with ⟨_,c⟩
  cases a <;> cases c <;> simp

/-- With the left port trusted, the unique right port restoring the held
bit is determined. The cover supplies neither that trust nor a syndrome. -/
theorem restore_right (left target right : Bool) :
    Bool.xor left right = target ↔ right = Bool.xor left target := by
  cases left <;> cases target <;> cases right <;> decide

/-- The rest cell excludes a displacement by a full link. Clock linkage
alone admits every position trace, hence supplies no collective motion law. -/
theorem rest_and_motion (n : Nucleon) (q : Quark → MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (x : ℕ → ℝ) (t : ℕ) :
    (RestExecution.trace (x t) t).position = 0 ∧
    x (commonClock (atTick n q τ hτ t)) = x t ∧
    (x t ∈ Set.Ioo (-(1:ℝ)/2) (1/2) → |x t| < 1) := by
  refine ⟨rfl, congrArg x (clock_time n q τ hτ t), ?_⟩
  rintro ⟨h,l⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end HadronAction.NucleonInventory
