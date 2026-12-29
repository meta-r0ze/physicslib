import PMCosmology.Sky.OneLaw
import E8Action.CoulombKernel

/-!
# What pulls, and what pushes?

The load of the gravity law is the capacity that a site uses in a tick (`E8Action.CapacityMetric`). It is between zero and the full capacity `ν`.

**Can the cost of an arrangement be a load?** It grows as the square of the distance (`TwoAccounts.arrangement_work`), and such a load would push. But a site cannot carry it.
* `cost_overflows`: for each capacity `ν` there is a time at which the cost of one difference is more than `ν`. The clock of a node that has to pay it in each tick would stop. So **the cost of an arrangement is not a load.** A node pays for its tick, and that does not
  change with the distance.
* `push_needs_tension`: a load pushes only if its pressure is below `−ρ/3`. Services have none.

**Does an even load pull?** The field answers a source less its mean, because the lattice Laplacian adds up to zero (`CapacityMetric.closed_background`).
* `even_is_flat`: on a connected finite lattice an even load gives the same field at each site. So nothing is pulled. `only_differences`: two loads that differ by a constant pull alike.
* `balanced`: in the rule of a patch the mean is the constant `Λ = ρ/2`, and then `x'' = 0`. **An even load does not slow the growth, however large it is.**
* `partly_filled`: if the load fills only the share `f` of the sites, the pull is `1 − f` times the full one.

So the question is what the sites of the field are.

| The sites are | Then | Slowing |
| --- | --- | --- |
| All addresses. Most are empty, `f = 0` | Each load pulls | Half the share of the load (`OneLaw`) |
| The nodes and their relations. All are alike, `f = 1` | Only differences pull | None. The rate times the age is `1` |

**`Neighbours` rules the second out for nodes that move apart.** A link belongs to two sites one hop apart, so it does not go with the nodes. The rule for the pull of moving nodes is that of the static field, which is the premise of `OneLaw`.
-/

noncomputable section
open Filter Topology Finset
namespace PMCosmology.Pull
open E8Transitions
open E8Substrate E8Substrate.Lattices E8Action E8Action.ClockRing Differences

/-- **No site can carry it.** -/
theorem cost_overflows {u : V} (hu : u ≠ 0) (ν : ℕ) : ∃ n : ℕ, (ν : ℤ) < pairing (n • u) (n • u) := by
  refine ⟨ν + 1, ?_⟩
  have q : pairing ((ν + 1) • u) ((ν + 1) • u) = (ν + 1 : ℤ) ^ 2 * pairing u u := by
    change E8Substrate.E8Unique.B _ _ _ = _ * E8Substrate.E8Unique.B _ _ _
    rw [← natCast_zsmul, E8Substrate.E8Unique.B_smul_left, E8Substrate.E8Unique.B_smul_right]; push_cast; ring
  have l : 2 ≤ pairing u u := E8Substrate.Splitting.least E8Substrate.E8Unique.hyp_gram hu
  rw [q]
  nlinarith [sq_nonneg (ν : ℤ), (Nat.cast_nonneg ν : (0 : ℤ) ≤ ν)]

/-- **What pushes.** With `3H² = ρ` and `H' = −(ρ + p)/2` the growth `a''/a = H² + H'` speeds up exactly if the pressure is below `−ρ/3`. -/
theorem push_needs_tension {H ρ p : ℝ} (h : 3 * H ^ 2 = ρ) : 0 < H ^ 2 + -(ρ + p) / 2 ↔ p < -ρ / 3 := by
  constructor <;> intro _ <;> linarith

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- **An even load gives an even field.** -/
theorem even_is_flat (e : Fin 3 → Equiv.Perm X) (conn : CoulombKernel.Connected e) (φ : X → ℝ) (ρ b : ℝ) (h : ∀ x, ResponseLaw.lap e φ x = ρ - b) : ∀ x y, φ x = φ y := by
  have m := CapacityMetric.closed_background e φ (fun _ => ρ) b h
  have c : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ c] at m
  obtain ⟨k, hk⟩ := CoulombKernel.harmonic_const_of_connected conn φ fun x => by rw [h x, m, sub_self]
  exact fun x y => by rw [hk x, hk y]

/-- **Only differences pull.** Two loads that differ by a constant give the same field, up to a constant. -/
theorem only_differences (e : Fin 3 → Equiv.Perm X) (conn : CoulombKernel.Connected e) (φ ψ s : X → ℝ) (c b b' : ℝ)
    (h : ∀ x, ResponseLaw.lap e φ x = s x - b) (h' : ∀ x, ResponseLaw.lap e ψ x = s x + c - b') : ∀ x y, φ x - φ y = ψ x - ψ y := by
  have l (x : X) : ResponseLaw.lap e (fun x => ψ x - φ x) x = c - (b' - b) := by
    have : ResponseLaw.lap e (fun x => ψ x - φ x) x = ResponseLaw.lap e ψ x - ResponseLaw.lap e φ x := by
      simp only [ResponseLaw.lap, ResponseLaw.summand, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, h, h']; ring
  intro x y
  have := even_is_flat e conn _ c (b' - b) l x y
  linarith

/-- **The balance.** If the constant of the patch is the mean of an even load, `Λ = ρ/2`, nothing pulls. -/
theorem balanced {N x : ℝ} (hx : x ≠ 0) : patch (N / x ^ 3 / 2) N x = 0 := by
  unfold patch; field_simp; ring

/-- **In part.** If the mean is the share `f` of the load, the pull is `1 − f` times the full pull. -/
theorem partly_filled {N x : ℝ} (hx : x ≠ 0) (f : ℝ) : patch (f * (N / x ^ 3) / 2) N x = (1 - f) * patch 0 N x := by
  unfold patch; field_simp; ring

/-- **So an even load lets the nodes go on.** -/
theorem even_coasts {x v : ℝ → ℝ} {N t₀ : ℝ} (pos : ∀ t, t₀ < t → 0 < x t) (pulled : ∀ t, t₀ < t → HasDerivAt v (patch (N / x t ^ 3 / 2) N (x t)) t) :
    ∃ c, ∀ t, t₀ < t → v t = c :=
  OneLaw.const_after fun t ht => (pulled t ht).congr_deriv (balanced (pos t ht).ne')

end PMCosmology.Pull
