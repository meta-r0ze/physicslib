import E8Transitions.Pull
import E8Transitions.Ceiling

/-!
# Who are the neighbours of nodes that move apart?

`Pull`: if the field lives on the nodes and all are alike, an even load does not pull. If it lives on all addresses, it does. Can nodes that move apart stay neighbours?

**No.** A link of the field joins two sites that are one hop apart (`E8Action.ResponseLaw.Adj`: a site and its images under the three steps). The links belong to the sites and do not go with a node.
* `link_ends`: two nodes with different steps in space are more than one hop apart from some tick on, for ever. So a link between them breaks for good. What one does then reaches the other by the sites between them, one hop for each tick at most (`Space.reach`). The pull is another thing: it reads the kept load at each tick (`MovingPull.load_now`).

So the field lives on the sites between the nodes, and most of these have no node.

**Can the load be even on all sites, and the nodes move apart?** No.
* `even_is_fixed`: on a finite lattice a load of `N` that is the same at each site is `N` over the number of sites, at each time. So **a load that is even everywhere does not thin.** A load that thins has empty sites around it, and it pulls.

**The background of a closed lattice.** Let a ball of size `x` fill a part of a closed lattice of size `X`.
* `background_const`: the mean of the load acts in the ball as a constant, `Λ = N/(2X³)`. It is positive and does not change with time.
* `never_pushes`: but it only makes the pull weaker. It balances the pull at `x = X`, when the lattice is full, and there is no room to grow further.

**So with this field a load slows the growth, and nothing here speeds it up.** The rate times the age is below `1` by an amount that the load sets.
-/

noncomputable section
open Filter Topology Finset
namespace E8Transitions.Neighbours
open E8Substrate E8Substrate.Lattices E8Action.ClockRing Space Differences

/-- **A link ends.** `z` is the difference of the two places at the start and `w` the difference of the steps. -/
theorem link_ends (z : V) {w : V} (hw : place w ≠ 0) : ∃ N : ℕ, ∀ n, N ≤ n → 4 < far (z + n • w) := by
  set D := ∑ i, place z i * place w i
  refine ⟨D.natAbs + 2, fun n hn => ?_⟩
  have e : far (z + n • w) = far z + 2 * n * D + n ^ 2 * far w := by
    simp only [D, far, place_add, place_nsmul, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have g : 3 ≤ far w := (Space.grain w).resolve_left hw
  have p : 0 ≤ far z := far_nonneg z
  have a : (D.natAbs : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have b : -(D.natAbs : ℤ) ≤ D := by omega
  rw [e]
  have n0 : (2 : ℤ) ≤ n := by have := Int.natCast_nonneg D.natAbs; omega
  have h1 : (n : ℤ) ^ 2 * 3 ≤ n ^ 2 * far w := mul_le_mul_of_nonneg_left g (sq_nonneg _)
  have h2 : -(2 * n * (n - 2 : ℤ)) ≤ 2 * n * D := by nlinarith
  nlinarith

/-- **Nodes with different steps lose their link for good.** -/
theorem nodes_part (x y : V) {r s : V} (h : place r ≠ place s) : ∃ N : ℕ, ∀ n, N ≤ n → 4 < far (x + n • r - (y + n • s)) := by
  obtain ⟨N, hN⟩ := link_ends (x - y) (w := r - s) (by rw [place_sub]; exact sub_ne_zero.2 h)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rwa [show x - y + n • (r - s) = x + n • r - (y + n • s) by rw [smul_sub]; abel] at this

/-- **A load that is even everywhere does not thin.** `load t` puts each of the carriers at a site. -/
theorem even_is_fixed {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [Nonempty X] (load : ℕ → ι → X) {c : ℕ → ℕ}
    (even : ∀ t x, (univ.filter fun i => load t i = x).card = c t) (t s : ℕ) : c t = c s := by
  have n (t : ℕ) : Fintype.card X * c t = Fintype.card ι := by
    have := card_eq_sum_card_fiberwise (f := load t) (s := univ) (t := univ) fun _ _ => mem_univ _
    simp only [even, sum_const, smul_eq_mul, card_univ] at this
    exact this.symm
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((n t).trans (n s).symm)

/-- **The background is a constant.** The ball has the density `N/x³` and fills the share `(x/X)³`. -/
theorem background_const {N x X : ℝ} (hx : x ≠ 0) (hX : X ≠ 0) : (x / X) ^ 3 * (N / x ^ 3) / 2 = N / (2 * X ^ 3) := by
  field_simp

/-- **It never pushes.** -/
theorem never_pushes {N x X : ℝ} (hN : 0 < N) (hx : 0 < x) (h : x ≤ X) : patch (N / (2 * X ^ 3)) N x ≤ 0 ∧ (patch (N / (2 * X ^ 3)) N x = 0 ↔ x = X) := by
  have hX : 0 < X := hx.trans_le h
  have e : patch (N / (2 * X ^ 3)) N x = N * (x ^ 3 - X ^ 3) / (6 * x ^ 2 * X ^ 3) := by unfold patch; field_simp; ring
  have c : x ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hx.le h 3
  rw [e]
  refine ⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN.le (by linarith)) (by positivity), ?_⟩
  rw [div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero, or_iff_right hN.ne', sub_eq_zero]
  exact ⟨fun q => (pow_left_inj₀ hx.le hX.le three_ne_zero).1 q, fun q => by rw [q]⟩

end E8Transitions.Neighbours
