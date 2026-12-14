import ParticleAction.NodeLaws
import PersistenceMechanics.FloorSelection

/-!
# Reference support selection under an explicit routed-work account

An exchange is indexed by the class opposite its two endpoints. Routing every edge touching
the support is the PersistenceSelections reading. Positive additive edge prices and an
admitted singleton suffice; equal prices are unnecessary. Physical completeness of this
account, competing programs and nonempty reference content remain admission premises.
StationaryNecessity has no Map slot and cannot exclude the empty amplitude by itself.
-/
noncomputable section
namespace ParticleAction.NodeReferenceSelection
open Matrix

/-- Paid suppression/routing work in the specified independent-edge account. This is not
an inferred implementation bill; baseline/shared/controller work must be identified before use. -/
def routingPrice (w : Fin 3 → ℝ) (support : Finset (Fin 3)) : ℝ :=
  ∑ e, if ∃ i ∈ support, i ≠ e then w e else 0

theorem singleton_price (w : Fin 3 → ℝ) (r : Fin 3) :
    routingPrice w {r} = (∑ e, w e) - w r := by
  fin_cases r <;> simp [routingPrice, Fin.sum_univ_three] <;> ring

private theorem large_support_touches : ∀ s : Finset (Fin 3), 2 ≤ s.card →
    ∀ e : Fin 3, ∃ i ∈ s, i ≠ e := by decide +kernel

theorem large_support_price (w : Fin 3 → ℝ) (s : Finset (Fin 3)) (hs : 2 ≤ s.card) :
    routingPrice w s = ∑ e, w e := by
  unfold routingPrice
  apply Finset.sum_congr rfl
  intro e _
  rw [if_pos (large_support_touches s hs e)]

/-- Any admitted singleton undercuts every larger support, for arbitrary positive edge prices. -/
theorem singleton_strictly_cheaper (w : Fin 3 → ℝ) (hw : ∀ e, 0 < w e)
    (s : Finset (Fin 3)) (hs : 2 ≤ s.card) (r : Fin 3) :
    routingPrice w {r} < routingPrice w s := by
  rw [singleton_price, large_support_price w s hs]
  linarith [hw r]

/-- Economy with the canonical Selected predicate. All physical admissions are visible:
nonempty content, an available singleton competitor, and the specified complete routing price. -/
theorem selected_support_singleton (admitted : Finset (Fin 3) → Prop)
    (hne : ∀ s, admitted s → s.Nonempty) (hcompetitor : ∃ r, admitted {r})
    (w : Fin 3 → ℝ) (hw : ∀ e, 0 < w e) (s : Finset (Fin 3))
    (hs : PersistenceMechanics.FloorSelection.Selected admitted (routingPrice w) s) :
    ∃ r, s = {r} := by
  have hpos : 0 < s.card := Finset.card_pos.mpr (hne s hs.1)
  have hle : s.card ≤ 1 := by
    by_contra h
    have hlarge : 2 ≤ s.card := by omega
    obtain ⟨r, hr⟩ := hcompetitor
    exact (not_lt_of_ge (hs.2 {r} hr)) (singleton_strictly_cheaper w hw s hlarge r)
  exact Finset.card_eq_one.mp (by omega)

/-- Singleton amplitude content differs from its basis representative only by a scalar. -/
theorem singleton_amplitude (u : Fin 3 → ℂ) (r : Fin 3)
    (hs : ∀ i, i ≠ r → u i = 0) : u = (u r) • Pi.single r 1 := by
  funext i
  by_cases hi : i = r
  · subst i; simp
  · simp [Pi.single_apply, hi, hs i hi, eq_comm]

/-- Exact stationarity survives changing the nonzero scalar representative. No chosen
normalization or global phase is needed to obtain the basis-fixing block law. A reference
fixed merely up to an eigenphase does not satisfy the exact hfix premise. -/
theorem fixed_singleton_one_class (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hu : U ∈ unitary _) (u : Fin 3 → ℂ) (hne : u ≠ 0) (r : Fin 3)
    (hs : ∀ i, i ≠ r → u i = 0) (hfix : U *ᵥ u = u) : NodeLaws.OneClassNode U r := by
  have hf := singleton_amplitude u r hs
  have hz : u r ≠ 0 := by
    intro h
    apply hne
    rw [hf, h]
    simp
  refine ⟨hu, ?_⟩
  have hh : U *ᵥ ((u r) • Pi.single r 1) = (u r) • Pi.single r 1 := by
    rw [← hf]
    exact hfix
  have hc := congrArg (fun v : Fin 3 → ℂ => (u r)⁻¹ • v) hh
  simpa [Matrix.mulVec_smul, smul_smul, hz] using hc

/-- Chronological positions map to reference classes. Forward transfer composition 0 before
2 corresponds to reference 2 before 0; it leaves three orders, without a handoff contract. -/
def forwardReferenceOrders : Finset (Equiv.Perm (Fin 3)) :=
  Finset.univ.filter fun p => p.symm 2 < p.symm 0

theorem forward_reference_order_count : forwardReferenceOrders.card = 3 := by decide +kernel

end ParticleAction.NodeReferenceSelection
