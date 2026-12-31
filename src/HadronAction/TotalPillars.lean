import HadronAction.CommonRate
import E8Action.Link.LinkPillars
import E8Transitions.RootHop

/-!
# The six pillars of the nucleon in its total

One pulse of one total: the hops of three quarks, and the price `s` for each link with colour. `links i` is the number of links with colour in the state `i`, and it is zero exactly if all three quarks are at one place. `M` is the hops.

| Pillar | What holds | Where |
| --- | --- | --- |
| Protocol | The three are held as one by their colours. And being together and being apart are one pair, joined by the hop | `HeldNucleon.nucleon_held`, `held_place` |
| Map | A quark that leaves writes on the links, and the bill of the links reads it. Together is `0`, and each other state has `s` or more | `read` |
| Margin | The mean number of links has a bound, and far is rare: `N` links have the chance `1.47/N` at most | `few_links`, `far_is_rare`, `start_small` |
| Toll | To leave costs `s` at least | `read` |
| Governor | **The bound holds at each step for all time**, with no top put in. What the links take, the hops have to give | `few_links` |
| Capacity | The room is finite, by the same bound. The zero of the total is free (`CommonRate.any_rate`). **If a closed whole holds its cone, this fixes the zero**, and there is such a total for each strength of the colours (`room_fixes_zero`, `CommonRate.closes`). So the book of the row and the total are one account | the cone is a premise. A whole that moves is the test (`zero_from_motion`) |

So the whole is held, read and brought back with one premise more than for a link: that the bill of the hops is not negative. The start with all three at one place has the bill `6.88` at most (`one_quark`, `start_small`).

**What this does not have.** The inertia of the whole, and `4` for the mass times the size. What a flip of the spin costs is not needed for the proton and the neutron: their rows are the least state.

**Premises.** A closed whole holds the cone of its boundary, `43` for each of `43` ticks (SCOPE). The price of a link is `s` for each link with colour, `4.7` for a step at the bill `1/2` (`E8Action.ColourLine`). The bill of the hops is not negative, as for the upper waves (`RootHop.rate`). Finitely many places. For the number `6.88`: the mass of a quark is zero, and the bill of a hop is at most the size of what it makes of the state.
-/

noncomputable section
namespace HadronAction.TotalPillars
open Matrix Finset PersistenceMechanics.HeldRecord E8Action.OnePulse E8Action.LinkPillars

variable {ι : Type} [Fintype ι]

/-- The price of the links. -/
def linkBill [DecidableEq ι] (s : ℝ) (links : ι → ℕ) : Matrix ι ι ℂ := diagonal fun i => ((s * links i : ℝ) : ℂ)

/-! ## Protocol -/

/-- **Together and apart are one pair.** If no state at one place turns at one rate, and the state is there at one place for a part, it is held against this cut. -/
theorem held_place {H : Matrix ι ι ℂ} {z : ℂ} {ψ : ι → ℂ} {here : ι → Bool} (turns : H *ᵥ ψ = z • ψ) (there : cut here ψ ≠ 0)
    (leaves : ∀ φ : ι → ℂ, cut here φ = φ → H *ᵥ φ = z • φ → φ = 0) : Held H z ψ here where
  there := fun h => there (by rw [h]; ext i; simp [cut])
  turns := turns
  joined := fun h => there (leaves _ (by ext i; simp only [cut]; split <;> rfl) h)

/-! ## Map and Toll -/

omit [Fintype ι] in
/-- **The bill reads a departure**: it is zero together, and `s` or more if a quark is away. -/
theorem read {s : ℝ} (hs : 0 < s) (links : ι → ℕ) (i : ι) : (s * links i = 0 ↔ links i = 0) ∧ (links i ≠ 0 → s ≤ s * links i) := by
  refine ⟨by simp [hs.ne'], fun h => ?_⟩
  have : (1 : ℝ) ≤ links i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  nlinarith

/-! ## Margin and Governor -/

/-- **The mean number of links has a bound that holds after each number of steps.** `b` is the bill at the start. -/
theorem few_links [DecidableEq ι] {M : Matrix ι ι ℂ} {s b : ℝ} (hs : 0 < s) (links : ι → ℕ) (h : (linkBill s links + M)ᴴ = linkBill s links + M) {ψ : ι → ℂ}
    (start : (mean (linkBill s links + M) ψ).re ≤ b) (hops : ∀ φ : ι → ℂ, 0 ≤ (mean M φ).re) (n : ℕ) :
    ∑ i, (links i : ℝ) * ‖((pulse (linkBill s links + M) ^ n) *ᵥ ψ) i‖ ^ 2 ≤ b / s := by
  have k := mean_kept h ψ n
  set φ := (pulse (linkBill s links + M) ^ n) *ᵥ ψ
  have e : mean (linkBill s links + M) φ = mean (linkBill s links) φ + mean M φ := by simp only [mean, add_mulVec, dotProduct_add]
  have p : (mean (linkBill s links) φ).re = ∑ i, s * links i * ‖φ i‖ ^ 2 := by
    unfold linkBill; rw [mean_price (fun i => s * links i) φ, Complex.ofReal_re]
  have t := congrArg Complex.re k
  rw [e, Complex.add_re, p] at t
  have m := hops φ
  rw [le_div_iff₀ hs, sum_mul]
  calc ∑ i, (links i : ℝ) * ‖φ i‖ ^ 2 * s = ∑ i, s * links i * ‖φ i‖ ^ 2 := sum_congr rfl fun i _ => by ring
    _ ≤ b := by linarith

/-- **Far is rare, at all times.** -/
theorem far_is_rare [DecidableEq ι] {M : Matrix ι ι ℂ} {s b : ℝ} (hs : 0 < s) (links : ι → ℕ) (h : (linkBill s links + M)ᴴ = linkBill s links + M) {ψ : ι → ℂ}
    (start : (mean (linkBill s links + M) ψ).re ≤ b) (hops : ∀ φ : ι → ℂ, 0 ≤ (mean M φ).re) (n : ℕ) {N : ℕ} (hN : 0 < N) :
    ∑ i with N ≤ links i, ‖((pulse (linkBill s links + M) ^ n) *ᵥ ψ) i‖ ^ 2 ≤ b / s / N := by
  have f := few_links hs links h start hops n
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ N0, sum_mul]
  refine le_trans ?_ f
  calc ∑ i with N ≤ links i, ‖((pulse (linkBill s links + M) ^ n) *ᵥ ψ) i‖ ^ 2 * N
      ≤ ∑ i with N ≤ links i, (links i : ℝ) * ‖((pulse (linkBill s links + M) ^ n) *ᵥ ψ) i‖ ^ 2 := sum_le_sum fun i hi => by
        have : (N : ℝ) ≤ links i := by exact_mod_cast (mem_filter.1 hi).2
        nlinarith [sq_nonneg ‖((pulse (linkBill s links + M) ^ n) *ᵥ ψ) i‖]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity

section quark
open E8Action.ClockAlignment (sliceRoots)
open E8Transitions E8Transitions.RootHop E8Action.ConcreteFermion E8Action.PinAction

theorem link_other (n : Fin 3 → ℝ) : (link 1 n)ᴴ = link 1 (-n) := by
  rw [link_back, link]
  simp [spatial, Finset.sum_neg_distrib]

/-- **What one step makes of a quark at one place** has the size `√168` prices of a hop: `12` from the even term, and `12 · 2` from the twelve ways out. -/
theorem one_quark (c : ℝ) : (((12 * c : ℝ) : ℂ) • beta)ᴴ * (((12 * c : ℝ) : ℂ) • beta) +
    ∑ r ∈ sliceRoots.toFinset, (((2 * c : ℝ) : ℂ) • link 1 (way r))ᴴ * (((2 * c : ℝ) : ℂ) • link 1 (way r)) = ((168 * c ^ 2 : ℝ) : ℂ) • (1 : Spin) := by
  have card : sliceRoots.toFinset.card = 12 := by decide +kernel
  have neg : ∀ r ∈ sliceRoots, -r ∈ sliceRoots := by decide +kernel
  have flip : ∑ r ∈ sliceRoots.toFinset, link 1 (way r) * (link 1 (way r))ᴴ = ∑ r ∈ sliceRoots.toFinset, (link 1 (way r))ᴴ * link 1 (way r) := by
    refine sum_nbij' (fun r => -r) (fun r => -r) (fun r hr => by simpa using neg r (by simpa using hr)) (fun r hr => by simpa using neg r (by simpa using hr))
      (by simp) (by simp) fun r hr => ?_
    rw [way_neg r (by simpa using hr), link_other, link_other, neg_neg]
  have two : ∑ r ∈ sliceRoots.toFinset, (link 1 (way r))ᴴ * link 1 (way r) = (6 : ℂ) • (1 : Spin) := by
    have a : ∑ r ∈ sliceRoots.toFinset, (link 1 (way r) * (link 1 (way r))ᴴ + (link 1 (way r))ᴴ * link 1 (way r)) = (12 : ℂ) • (1 : Spin) := by
      rw [sum_congr rfl fun r hr => link_whole (way_unit r (by simpa using hr)), sum_const, card, ← Nat.cast_smul_eq_nsmul ℂ]
      norm_num
    rw [sum_add_distrib, flip, ← two_smul ℂ] at a
    have b := congrArg (fun X => (1 / 2 : ℂ) • X) a
    simp only [smul_smul] at b
    norm_num at b
    exact b
  have sq : beta * beta = (1 : Spin) := beta_square
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, beta_hermitian.eq, sq, ← smul_sum, two, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

end quark

/-- **The start is small**: three quarks at one place have the bill `6.88` at most, and with `4.7` for a link the mean number of links is never over `1.47`. -/
theorem start_small : 3 * (√168 * (1 / (4 * √2))) < 6.88 ∧ (6.88 : ℝ) / 4.7 < 1.47 := by
  refine ⟨?_, by norm_num⟩
  have a : √168 < 12.962 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b : (1.4142 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have c : 1 / (4 * √2) < 1 / (4 * 1.4142) := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have d : (0 : ℝ) < 1 / (4 * √2) := by positivity
  nlinarith

/-! ## Capacity -/

/-- **The room fixes the zero.** If the whole takes `43` for each of the `43` ticks of a refresh, there is one zero of the total for it. -/
theorem room_fixes_zero (E : ℝ) : ∃! c : ℝ, 43 * (E + c) = 1849 := ⟨43 - E, by ring, fun c h => by linarith⟩

/-- **Motion fixes the zero.** The rate of a whole at rest is `E` up to a number that the total does not say. The inertia `m` is read from motion alone. One zero, and only one, makes the bill at rest equal to the inertia, as for each record that goes with the common speed. -/
theorem zero_from_motion (E m : ℝ) : ∃! c : ℝ, E + c = m := ⟨m - E, by ring, fun c h => by linarith⟩

end HadronAction.TotalPillars
