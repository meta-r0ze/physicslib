import E8Action.Machine.RefreshSchedule
import E8Constants.SectorObligations
import E8Constants.WeakLocality

/-!
# Capabilities used by the electroweak resource assignment

`clock_owner` assumes the assigned clock owner covers every reference
displacement. `WeakReach` uses site-fixed weak words after tick motion
and the uniform sign action. It tests possible weak jobs, without
assigning jobs to sectors. `TableConsequences.Premises` requires actual
weak bookings to pass this test. `FactorRepair` counts factor events
and carries no site or resource-ownership field.
-/

namespace E8Constants.WeakConfinement
open E8Constants GaugeLedgers RequirementRows WeakLocality

/-- What weak's own events can do for each resource. -/
def WeakReach : Res → Prop
  | .clock => WeakCovers 0
  | .space => ∃ μ : Fin 4, μ ≠ 0 ∧ WeakCovers μ
  | .wires => ∃ (r : Fin 4 → ℤ), (∃ i j, i ≠ j ∧ r i ≠ 0 ∧ r j ≠ 0) ∧
      ∃ (t : ℕ) (L : List (Fin 4 → ℤ)), (∀ d ∈ L, d = 0) ∧ (t : ℤ) • e 0 + L.sum = r
  | .payload _ => ∃ (n : ℕ) (ref : CarrierRepresentation.V),
      (CarrierActions.weak ^ n) (Sum.inl ref) = Sum.inl ref ∧ CarrierActions.weak ^ n ≠ 1

/-- **Weak can do something only for the clock.** -/
theorem weakReach_iff (r : Res) : WeakReach r ↔ r = .clock := by
  cases r with
  | clock => exact ⟨fun _ => rfl, fun _ => (weak_covers_iff 0).2 rfl⟩
  | space =>
    refine ⟨fun ⟨μ, hμ, h⟩ => absurd ((weak_covers_iff μ).1 h) hμ, fun h => ?_⟩
    cases h
  | wires =>
    refine ⟨fun ⟨r, hr, t, L, hL, h⟩ => absurd h (weak_misses_wires r hr t L hL), fun h => ?_⟩
    cases h
  | payload i =>
    refine ⟨fun ⟨n, ref, h, hn⟩ => absurd (reference_restores_all n ref h) hn, fun h => ?_⟩
    cases h

/-- The same label permutation admits a reversible lift with *any*
translation. The zero choice leaves sites fixed. CarrierActions and
factor counts alone cannot select that physical lift. -/
theorem lift_with_shift (d : Fin 4 → ℤ) :
    ∃ F : Equiv.Perm ((Fin 4 → ℤ) × CarrierActions.Packet),
      ∀ x v, F (x,v) = (x + d, CarrierActions.weak v) :=
  ⟨Equiv.prodCongr (Equiv.addRight d) CarrierActions.weak, fun _ _ => rfl⟩

/-- **An involutive lift moves no site.** A refresh event is the root reflection at its job's site
(`E8Action.RootMaintenance.event_is_root`), and a root reflection is an involution
(`CarrierWeyl.simple_twice`; `CarrierActions.weak` is one too, `WeakLocality.weak_sq`). For the lift
`x ↦ x + d` of `lift_with_shift`, applying it twice returns every site exactly when `d = 0`. So of
the lifts that `lift_with_shift` allows, only the zero shift is a refresh event, and weak's own
events have no spatial displacement: the hypothesis `hL` of `WeakLocality`. -/
theorem involutive_lift_iff (d : Fin 4 → ℤ) : (∀ x : Fin 4 → ℤ, x + d + d = x) ↔ d = 0 := by
  constructor
  · intro h
    have h0 := h 0
    funext i
    have := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply, zero_add] at this
    simp only [Pi.zero_apply]
    omega
  · rintro rfl x
    simp

/-- If the one assigned clock owner must cover every doublet
displacement, the weak assignment follows from the off-diagonal
displacement. This leaves the clock-to-repair identification explicit. -/
theorem clock_owner (owner : Sector)
    (h : SectorObligations.Covers
      {if owner = .weak then .weak else .hyper}) : owner = .weak := by
  have hw := SectorObligations.weak_mem_of_covers h
  cases owner <;> simp_all

/-- For the same local carrier job, Conservation allows the empty
transport word. If every additional hop is paid, Economy excludes
all of them, even cancelling pairs. This comparison fails when
transport is part of the required output or shares another job. -/
theorem least_transport (w : (Fin 4 → ℤ) → ℝ) (hw : ∀ d, 0 < w d)
    (L : List (Fin 4 → ℤ)) (base : ℝ)
    (h : base + E8Action.RefreshSchedule.cost w L ≤ base) :
    L = [] ∧ ∀ d ∈ L, d = 0 := by
  suffices he : L = [] by simp [he]
  by_contra hn
  have hs := E8Action.RefreshSchedule.strict_if_extra w hw ∅ L
    (by simp [E8Action.RefreshSchedule.admissible])
    (by simp [hn])
  simp only [Finset.sum_empty] at hs
  exact (not_lt_of_ge h) (lt_add_of_pos_right _ hs)

end E8Constants.WeakConfinement
