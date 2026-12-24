import E8Action.Machine.HomogeneousRouting
import E8Transitions.Capacity
import E8Transitions.Continuity

/-!
# What repair and records cost in sites

`PersistenceMechanics.Growth.repeat_or_grow` leaves two histories: exact return, or growth. Here is what
growth costs on a lattice.

* `sites_used`: a site kept exact forever against every disturbance uses one site never used before, every
  tick. After `t` ticks it has used exactly `t`.
* `no_free_site`: if every site already holds a record, the next record needs a new site.
* `steady_rate_iff`: if each event leaves the volume `c`, then `H = c/3` for all time, and conversely.

**Premise:** volume counts events (SCOPE), so `n` new sites are `n` units of new volume.
-/

noncomputable section
namespace E8Transitions.Record
open E8Action.HomogeneousRouting E8Action.RecordSupply

/-- **Exact repair forever uses one new site each tick.** After `t` ticks it has used `t` sites. -/
theorem sites_used {X A : Type*} [DecidableEq X] (o : X) (e : Equiv.Perm X) (r d : A) (hd : d ≠ r)
    (h : ∀ s : X → A × A, (∀ x, (s x).2 = r) → ∀ t, 1 ≤ t → (run o e t s o).1 = r) (t : ℕ) :
    ((Finset.range t).image fun m => (e ^ m) o).card = t := by
  have hopen := (forever_iff_open o e r d hd).mp h
  rw [Finset.card_image_of_injective, Finset.card_range]
  have key : ∀ m n, m < n → (e ^ m) o ≠ (e ^ n) o := fun m n hmn he => by
    refine hopen (n - m) (by omega) ((e ^ m).injective ?_)
    rw [← Equiv.Perm.mul_apply, ← pow_add, show m + (n - m) = n by omega, he]
  intro m n he
  rcases lt_trichotomy m n with hl | hl | hl
  · exact (key m n hl he).elim
  · exact hl
  · exact (key n m hl he.symm).elim

/-- **A full lattice has no free site.** `C` kept records and one more do not fit in `C` sites. -/
theorem no_free_site {C sites : ℕ} (place : Fin (C + 1) → Fin sites)
    (keep : Function.Injective place) : C < sites := by
  have := Fintype.card_le_of_injective place keep
  simpa using this

/-- **A steady record is a steady rate.** Volume counts events, so a volume `a³` holds `a³` events in a unit
of time. Each event leaves the volume `c` exactly when `a'/a = c/3`. -/
theorem steady_rate_iff {a : ℝ → ℝ} {a₁ t c : ℝ} (ha : HasDerivAt a a₁ t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => a s ^ 3) (c * a t ^ 3) t ↔ a₁ / a t = c / 3 := by
  have h : HasDerivAt (fun s => a s ^ 3) (3 * a t ^ 2 * a₁) t := by simpa using ha.fun_pow 3
  constructor
  · intro H
    have := h.unique H
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination this
  · intro H
    refine h.congr_deriv ?_
    have : a₁ = c / 3 * a t := by rw [← H]; field_simp
    rw [this]; ring

end E8Transitions.Record
