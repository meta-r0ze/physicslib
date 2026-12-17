import PersistenceMechanics.ReversibleEncoding
import E8Substrate.DefectDescription
import E8Substrate.PersistenceCounts
import E8Substrate.Descartes
import E8Substrate.NetCost
import ParticleSubstrate.VertexTicks
import ParticleSubstrate.LineCount
import ParticleSubstrate.SpinRootFamily
import ParticleSubstrate.SectorToll
import E8Substrate.PillarValues
import E8Substrate.ImpedanceTerms
import E8Substrate.ClosureSymmetry
import PersistenceMechanics.Requirements

/-!
# Price of a minimal record per refresh

Paper I System 2 uses the unconstrained vertex as the trial space.
VertexTicks gives a record on the active services with one held
reading up to reversal. Its price is meaningful for that record.
An ordered list of instructions is neither a trial space closed under
that reversal nor evidence that a different walk record has this law.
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

/-- One keeping trial on three independent active ticks and a local
direction. Pull the valid service vertices back along the actual
schedule. No independence of successive walk instructions is used. -/
theorem toll (R : Refresh) (r : VertexTicks.Vertex)
    (e : Fin E8Values.sigma → VertexTicks.Target) (he : Function.Injective e) :
    let T := VertexTicks.ActiveTick R
    let lift : VertexTicks.Vertex ≃ T × T × T × Fin E8Values.sigma :=
      R.label.prodCongr (R.label.prodCongr (R.label.prodCongr (Equiv.refl _)))
    prob ((VertexTicks.recordKeep r).map lift.toEmbedding) *
      prob (univ \ univ.image e) = tollTerm baseline := by
  dsimp only
  rw [VertexTicks.toll_from_update r e he]
  congr 1
  unfold prob
  rw [card_map,Fintype.card_congr
    (R.label.prodCongr (R.label.prodCongr (R.label.prodCongr (Equiv.refl (Fin E8Values.sigma))))).symm]

/-- One uniformly timed regulator trial. Homogeneity fixes the
density given its total. A unit lane bound supplies no such total.
For the two boundary turns the credit is the System 2 Governor. -/
theorem governor (g : ZMod Delta → ℝ) (h : ∀ i, g (i+1) = g i)
    (mass : ∑ i, g i = mapTerm baseline) (i : ZMod Delta) :
    -g i = governorTerm baseline := by
  rw [ImpedanceTerms.governor_uniform g _ h mass i]
  rfl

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


/-- The minimal spherical defect pays curvature in full turns.
The three orbit tags are a different code. -/
theorem boundary_map {V F E : ℕ} (T : Descartes.Triangulation V F)
    (hE : 3 * F = 2 * E) (hχ : (V : ℝ) - E + F = 2) :
    (∑ v, Descartes.defect T v) / (2 * Real.pi) = mapTerm baseline := by
  rw [Descartes.sphere_two_turns T hE hχ]
  norm_num [mapTerm, baseline]

/-- Coordination removes one residual target from the uncoordinated
baseline. A target lives on the boundary × time grid, so the three
unallocated service labels do not form the denominator. -/
theorem coordinated_successor (e : Fin E8Values.sigma → VertexTicks.Target)
    (he : Function.Injective e) (y : VertexTicks.Residual e)
    (B : Finset (VertexTicks.Residual e)) (hy : y ∈ B) :
    (NetCost.vacuumLedger {y} B).value = prob B + protocolTerm baseline := by
  have h : ({y} : Finset _) ⊆ B := singleton_subset_iff.mpr hy
  rw [NetCost.vacuum_ledger_value _ _ h, removal_subtracts _ _ h,
    ← VertexTicks.record_protocol e he (fun _ : Unit => y) ()]
  ring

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


/-- Closure's unit toll counts expected events even when the trials overlap. -/
theorem unit_events {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (E : Fin k → Finset Ω) :
    expectedCost (OccupancyCost.cost {events := 1}) E = ∑ i, prob (E i) := by
  rw [OccupancyCost.cost_oneEvent, expected_count_linear, one_mul]

/-- One fully provisioned line. Even allowing time-dependent unit
phases does not raise the stationary witness's price. -/
theorem capacity :
    IsGreatest {p : ℝ | ∃ z : Fin Delta → ℂ, (∀ t, z t * star (z t) = 1) ∧
      p = ∑ t, E8Action.AlignedRestPhase.eigenphase (z t)} (capacityTerm baseline) := by
  constructor
  · refine ⟨fun _ => -1, by simp, ?_⟩
    simp [E8Action.AlignedRestPhase.eigenphase, capacityTerm, Delta_eq]
    ring
  · rintro p ⟨z, _, rfl⟩
    exact LineCount.refresh_phase_le z

/-- A single vulnerable cell in the defect description × local star
× one-line causal cone. The star includes the centre. Uniformity is
on this product, stronger than invariance under aligned root rotations. -/
theorem margin {X : Type} [Fintype X] [DecidableEq X]
    (hc : Fintype.card X = Fintype.card (DefectDescription.Description baseline) *
      (1 + Fintype.card (Fin 3 ⊕ Fin 2)) *
      ∑ t ∈ range Delta, (Icc (-(t : ℤ)) t).card)
    (x : X) : prob ({x} : Finset X) = marginTerm baseline := by
  rw [prob, card_singleton, hc, DefectDescription.description_length.2.1,
    PersistenceCounts.causal_cone_card, marginTerm_val]
  norm_num [Delta_eq]

/-- One Paper I minimal vertex trial per refresh, with a single
provisioned line. This transport identity does not identify the
ordered spin walk's persistence observable with the vertex. -/
theorem vertex_price {V F E : ℕ} (T : Descartes.Triangulation V F)
    (hE : 3 * F = 2 * E) (hχ : (V : ℝ) - E + F = 2)
    (r : VertexTicks.Vertex) (e : Fin E8Values.sigma → VertexTicks.Target)
    (he : Function.Injective e) (y : VertexTicks.Residual e)
    (g : ZMod Delta → ℝ) (hg : ∀ i, g (i+1) = g i)
    (mass : ∑ i, g i = mapTerm baseline) (i : ZMod Delta) :
    Real.pi * (Delta : ℝ) + (∑ v, Descartes.defect T v) / (2 * Real.pi)
      - prob ({y} : Finset (VertexTicks.Residual e)) - g i
      + prob (VertexTicks.recordKeep r) * prob (univ \ univ.image e)
      + marginTerm baseline = geometricIndex := by
  have hcap : Real.pi * (Delta : ℝ) = capacityTerm baseline := by
    simp [capacityTerm, Delta_eq]
  rw [hcap, boundary_map T hE hχ, ← VertexTicks.record_protocol e he (fun _ : Unit => y) (),
    ← VertexTicks.toll_from_update r e he, sub_neg_eq_add, sub_eq_add_neg, governor g hg mass i]
  rfl


/-- Uniform offers on the smallest rectangular direction register
leave one third invalid. Sampling the ordered roots instead never
offers an invalid code. Spare codes alone imply no repair charge. -/
theorem code_occupancy (aux : Root → Fin 12)
    (h : Function.Injective (ReversibleEncoding.encode rootKind aux)) :
    prob (univ.image (ReversibleEncoding.encode rootKind aux)) = 2/3 := by
  rw [prob, card_image_of_injective _ h, card_univ, root_count]
  norm_num [Fintype.card_prod]

end ParticleSubstrate.RefreshCost
