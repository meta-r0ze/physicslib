import PersistenceMechanics.ReversibleEncoding
import ParticleSubstrate.VertexTicks
import ParticleSubstrate.LineCount
import ParticleSubstrate.SpinRootFamily
import ParticleSubstrate.SectorToll
import PersistenceMechanics.EventCount

/-!
# Record cost and sampling on the aligned walk

The instruction word and the service alphabet support different trials.
The vacuum vertex price belongs to E8Substrate.
-/
noncomputable section
namespace ParticleSubstrate.RefreshCost
open Finset AlignedRootWalk SubstrateSchedule PersistenceMechanics
open E8Substrate E8Substrate.E8Values EventCount

/-- The weaker clock symmetry alone gives three orbit prices.
Both the ordered root total and the coin charge are independent
of the traffic convention. Uniform pricing is a special case. -/
theorem orbit_bill (w : Root → ℝ) (coin : ℝ)
    (inv : ∀ g r, w (rootAction g r) = w r) :
    (order.map w).sum + coin =
      6*w (seed 0) + 6*w (seed 1) + 12*w (seed 2) + coin := by
  have he : w = (fun r => w (seed (rootKind r))) := by
    funext r
    obtain ⟨g,hg⟩ := orbit_hit r
    exact (congrArg w hg.symm).trans (inv g _)
  conv_lhs => rw [he]
  exact congrArg (· + coin) (SpinRootFamily.rate_sum (fun i => w (seed i)))


/-- The 25 booked occurrences cannot replace the 32 leg labels:
any set closed under refresh reversal has even cardinality. -/
theorem word_not_closed (W : Finset Service) (hw : W.card = 25) :
    ∃ s ∈ W, VertexTicks.flipAddr s ∉ W := by
  by_contra! h
  have he : (W.filter fun s => s.2.1 ≠ 0) =
      (W.filter fun s => s.2.1 = 0).image VertexTicks.flipAddr := by
    ext ⟨a,i,k⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hs,hi⟩
      have hi' : i ≠ 0 := hi
      fin_cases i
      · contradiction
      · exact ⟨_,mem_filter.mpr ⟨h _ hs,rfl⟩,rfl⟩
    · rintro ⟨⟨b,j,l⟩,hx,hx'⟩
      obtain ⟨hm,hj⟩ := mem_filter.mp hx
      change j = 0 at hj
      subst j
      rw [← hx']
      exact ⟨h _ hm,by change (1 : Fin 2) ≠ 0; decide⟩
  have hi : Function.Injective VertexTicks.flipAddr := by
    have hh : Function.Involutive VertexTicks.flipAddr := by
      rintro ⟨s,i,c⟩
      simp [VertexTicks.flipAddr]
    exact hh.injective
  have hsum := card_filter_add_card_filter_not (s := W) (fun s => s.2.1 = 0)
  rw [he,card_image_of_injective _ hi] at hsum
  omega

/-- Testing the node-leg interpretation requires a calibrated current
for each direction. With that extra condition the sum prices 24
through trials, distinct from a single vertex keeping trial. -/
theorem calibrated_roots (w : Root → ℝ)
    (h : ∀ r nL nR, HandoffAdmittance.leftOutflow (w r) nL nR - nL =
      causalCoupling * (nR-nL)) :
    (order.map w).sum = 24 * causalCoupling := by
  have he : w = fun _ => causalCoupling := funext fun r =>
    (SectorToll.calibrated_leg_price _ (h r)).1
  rw [he]
  exact (SpinRootFamily.rate_sum (fun _ => causalCoupling)).trans (by ring)


/-- A root step starting in the nonzero reference class stays
eligible for the direct route. In every root orbit this is a
counterexample to inferring a mandatory node leg from the hop label. -/
theorem direct_at_reference (k : Glue) (hk : k ≠ 0) (r : Root) :
    E8Transfer.ReferenceRouting.Direct k (k + E8Action.ClockAlignment.glueKey r.val) := by
  rw [LineCount.update_preserves_key]
  exact (SectorToll.reference_routing k k hk hk).mpr rfl


private theorem root_count : Fintype.card Root = 24 := by
    rw [← card_univ, show (univ : Finset Root) = order.toFinset by
      ext r; simp [order_complete.2.2 r], List.toFinset_card_of_nodup order_complete.2.1,
      order_complete.1]

/-- Sampling uniformly before or after forgetting the auxiliary
label changes the silent frequency. Both events respect the clock.
Closure on a specified alphabet cannot choose the trial alphabet. -/
theorem silent_trials :
    (∀ g r, rootKind (rootAction g r) = rootKind r) ∧
    prob (univ.filter fun r : Root => rootKind r = 2) = 1/2 ∧
    prob ({2} : Finset (Fin 3)) = 1/3 := by
  refine ⟨root_kind_invariant, ?_, by norm_num [prob]⟩
  rw [prob, root_kind_counts, root_count]
  change (↑(12 : ℕ) : ℝ) / ↑(24 : ℕ) = _
  norm_num


/-- Uniform offers on the smallest rectangular direction register
leave one third invalid. Sampling the ordered roots instead never
offers an invalid code. Spare codes alone imply no repair charge. -/
theorem code_occupancy (aux : Root → Fin 12)
    (h : Function.Injective (ReversibleEncoding.encode rootKind aux)) :
    prob (univ.image (ReversibleEncoding.encode rootKind aux)) = 2/3 := by
  rw [prob, card_image_of_injective _ h, card_univ, root_count]
  norm_num [Fintype.card_prod]


end ParticleSubstrate.RefreshCost
