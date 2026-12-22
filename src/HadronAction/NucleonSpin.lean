import HadronSubstrate.SpinFlavor
import E8Action.PairSubRecord
import PersistenceMechanics.OperationalBilling
import HadronAction.NucleonContent

/-! # Spin on the shared carrier state

In the symmetric spatial orbital of AxialCount the three part spin bits live
with their labels. A SpinFlavor exchange touches two ports of this same state.
The whole reads the sum of triplet projectors (I + swapSpin)/2. This is an
observable, not a tick. Neither an exchange schedule nor a separately held
link copy follows from the colour encoding bound. -/
namespace HadronAction.NucleonSpin
open HadronSubstrate.AxialCount HadronSubstrate.SpinFlavor
open E8Action PairSubRecord PersistenceMechanics.OperationalBilling

/-- Sum the three projectors before reading their eigenvalue. -/
def triplets (v : Vec) : Vec :=
  smul (1/2) (vadd (vadd (vadd (smul 3 v) (swapSpin 0 1 v) 1)
    (swapSpin 0 2 v) 1) (swapSpin 1 2 v) 1)

/-- The first two ports can exchange reversibly without a separate
spin register on the displayed states. This certifies a possible
operation, not that the binding schedules it. -/
theorem exchange_return :
    swapSpin 0 1 (swapSpin 0 1 proton) = proton ∧
    swapSpin 0 1 (swapSpin 0 1 neutron) = neutron := by
  unfold neutron
  rw [← protonLit_eq]
  decide +kernel

/-- The two exchange orders differ even on the occupied proton.
Updates on independent disjoint pair registers would commute. -/
theorem shared_endpoint :
    swapSpin 0 1 (swapSpin 1 2 proton) ≠ swapSpin 1 2 (swapSpin 0 1 proton) := by
  rw [← protonLit_eq]
  decide +kernel

/-- The same projector sum survives label lowering. No count of
simultaneously occupied independent binary links is involved. -/
theorem nucleon_reading :
    triplets proton = smul (PairSpin.alignedPairs 1 3) proton ∧
    triplets neutron = smul (PairSpin.alignedPairs 1 3) neutron := by
  unfold neutron
  rw [← protonLit_eq, PairSpin.nucleon_aligned]
  decide +kernel

theorem delta_reading :
    triplets (ket3 0 0 0) = smul (PairSpin.alignedPairs 3 3) (ket3 0 0 0) := by
  rw [PairSpin.delta_aligned]
  decide +kernel

/-- The light pair flip account in one refresh. A bijection with the
three colour returns is an execution requirement. Uniform work per return
leaves exactly one scalar free. For mixed carriers the borrowed product
law is equivalent to specifying that scalar, even after the bijection. -/
theorem flip_account {Op A : Type} [Fintype Op] [DecidableEq A]
    (B : Cycle Op A 43) (a : A)
    (visits : ↥(B.accountOps a) ≃ ↥quarkPairColours)
    (w line ri rj : ℝ) (flat : ∀ x ∈ B.accountOps a, B.price x = w) :
    B.accountWork a = 3 * w ∧
    (B.accountWork a = flipPrice quarkPairStates line ri rj ↔ w = line * ri * rj) ∧
    ((PairSpin.alignedPairs 3 3 - PairSpin.alignedPairs 1 3 : ℚ) : ℝ) *
      B.accountWork a = 9 / 2 * w := by
  have hc := Fintype.card_congr visits
  simp only [Fintype.card_coe, quarkPairColours_card, quarkPairStates_eq] at hc
  have hw : B.accountWork a = 3 * w := by
    unfold Cycle.accountWork
    rw [Finset.sum_congr rfl flat, Finset.sum_const, hc, nsmul_eq_mul]
    norm_num
  refine ⟨hw, ?_, ?_⟩
  · rw [hw, flipPrice, quarkPairStates_eq]
    push_cast
    constructor <;> intro h <;> linarith
  · rw [hw, PairSpin.delta_minus_nucleon]
    push_cast
    ring

/-- Even fixing all return identities, owners and ticks leaves the
per-return charge free in the inventory. This changes no mass definition
and asserts no execution at the repriced demand. -/
theorem same_visits {Op A : Type} [Fintype Op] [DecidableEq A]
    (B : Cycle Op A 43) (a : A)
    (visits : ↥(B.accountOps a) ≃ ↥quarkPairColours)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ C : Cycle Op A 43, C.slot = B.slot ∧ C.owner = B.owner ∧
      (∀ x, B.owner x ≠ a → C.price x = B.price x) ∧ C.accountWork a = 3 * w := by
  let C : Cycle Op A 43 := { B with
    price := fun x => if B.owner x = a then w else B.price x
    price_nonneg := fun x => by split <;> first | exact hw | exact B.price_nonneg x }
  refine ⟨C, rfl, rfl, fun x hx => ite_eq_right hx, ?_⟩
  apply (flip_account C a visits w 1 1 1 ?_).1
  intro x hx
  exact ite_eq_left (Finset.mem_filter.mp hx).2

/-- Both spin inputs permit label lowering, each with exactly one
output. Counting possible transitions and counting executions of the
extra stream are different operations. -/
theorem lowering_keeps_spin :
    ∀ s t : Fin 2, tauMinus (2 * t.val + 1) (2 * s.val) =
      if s = t then 1 else 0 := by decide +kernel

/-- A boundary service may distinguish the two spin inputs or use one
common landing. The account bills distinct service identities, once each.
Both branches use the same upstream price for the added stream. -/
theorem orientation_bill {Key : Type} [DecidableEq Key] (visit : Fin 2 → Key)
    (e : Bool ≃ ParticleConstants.BoundaryInterface.Stream) (c : Fin 3) :
    (∑ _k ∈ Finset.univ.image visit,
      ∑ s ∈ ParticleConstants.LightPair.runStreams e (.inl (c, 1)) (.inr (.inl (c, 1))) \
        ParticleConstants.LightPair.runStreams e (.inl (c, 0)) (.inr (.inl (c, 0))),
        ParticleConstants.BoundaryInterface.streamPrice s) =
      if visit 0 = visit 1 then Real.pi else 2 * Real.pi := by
  classical
  rw [NucleonContent.u_to_d_stream_cost, show (Finset.univ : Finset (Fin 2)) = {0,1} by decide]
  by_cases h : visit 0 = visit 1
  · simp [h]
  · simp [h, two_mul]

end HadronAction.NucleonSpin
