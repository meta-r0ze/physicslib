import Mathlib.Tactic

/-!
# Pair spin alignment: what a composite's spin pattern counts

A spin-half part carries one spin-half cover (FC `LightPair`: one degree-one cover per part). Two
covers with opposite orientation cancel: a spin-0 pair holds no net orientation. Two aligned covers
do not: a spin-1 pair holds one. So a composite's spin pattern is counted pair by pair, for any
pair, identical or not.

The count is the pair spin product `σᵢ·σⱼ`: `+1` for an aligned (spin-1) pair, `−3` for an
anti-aligned (spin-0) pair. For `n` spin-half parts of total spin `S = twoS/2`, `(Σ σᵢ)² = 4S(S+1)`
and `σᵢ² = 3` give `Σ_{i<j} σᵢ·σⱼ = 2S(S+1) − 3n/2` (`pairUnits`). Flipping one pair from spin 0 to
spin 1 adds `4` units (`flip_units`); the aligned-pair count is `(Σσᵢ·σⱼ + 3·C(n,2))/4`
(`alignedPairs`).

* Mesons (`n = 2`): π `−3`, ρ `+1` (`pion_units`, `rho_units`); ρ − π is one flip
  (`rho_minus_pion`).
* Baryons (`n = 3`): N `−3`, Δ `+3` (`nucleon_units`, `delta_units`); Δ − N is `3/2` flips
  (`delta_minus_nucleon`).

**Why not a distinction of identical carriers.** An earlier reading priced only coincidences of
identical carriers (the spin-1 pairs of a colour singlet). A quark and an antiquark are never
identical, so that reading gives ρ = π; data give ρ − π = 637 MeV, the largest spin step there is.
The count here is the same for baryons (the costly pairs were exactly `alignedPairs`) and also
covers mesons. Pauli coincidence of identical carriers is a separate count (`DistinctionEvents`).

**One flip's price is a pair property.** It scales with each part's own mass, not its share of the
whole: one light-pair flip is isolated by `Σ_Q − Λ_Q` (spin-averaged, so the heavy quark's spin terms
average out), `210` MeV for charm and `206` MeV for bottom, and lattice QCD gives `198(4)` MeV for
the bad − good `ud` diquark. A share-of-the-whole price would make `Σ_c − Λ_c` about 7× smaller.
The price is in `PairSubRecord`.
-/

namespace PMAction.PairSpin

/-- **The pair spin product summed over pairs**, `Σ_{i<j} σᵢ·σⱼ`, for `n` spin-half parts of total
spin `twoS/2`. -/
def pairUnits (twoS n : ℕ) : ℚ := (twoS : ℚ) * ((twoS : ℚ) + 2) / 2 - 3 * (n : ℚ) / 2

/-- One pair: spin 1 gives `+1`, spin 0 gives `−3`. -/
theorem pair_triplet : pairUnits 2 2 = 1 := by norm_num [pairUnits]
theorem pair_singlet : pairUnits 0 2 = -3 := by norm_num [pairUnits]

/-- **One flip is four units.** -/
theorem flip_units : pairUnits 2 2 - pairUnits 0 2 = 4 := by norm_num [pairUnits]

/-- **The aligned (spin-1) pairs**, `(Σσᵢ·σⱼ + 3·C(n,2))/4`. -/
def alignedPairs (twoS n : ℕ) : ℚ := (pairUnits twoS n + 3 * (n.choose 2 : ℚ)) / 4

theorem pion_units : pairUnits 0 2 = -3 := pair_singlet
theorem rho_units : pairUnits 2 2 = 1 := pair_triplet
theorem nucleon_units : pairUnits 1 3 = -3 := by norm_num [pairUnits]
theorem delta_units : pairUnits 3 3 = 3 := by norm_num [pairUnits]

theorem pion_aligned : alignedPairs 0 2 = 0 := by
  norm_num [alignedPairs, pairUnits, Nat.choose_two_right]
theorem rho_aligned : alignedPairs 2 2 = 1 := by
  norm_num [alignedPairs, pairUnits, Nat.choose_two_right]
theorem nucleon_aligned : alignedPairs 1 3 = 3 / 2 := by
  norm_num [alignedPairs, pairUnits, Nat.choose_two_right]
theorem delta_aligned : alignedPairs 3 3 = 3 := by
  norm_num [alignedPairs, pairUnits, Nat.choose_two_right]

/-- **Δ − N is `3/2` flips.** -/
theorem delta_minus_nucleon : alignedPairs 3 3 - alignedPairs 1 3 = 3 / 2 := by
  rw [delta_aligned, nucleon_aligned]; norm_num

/-- **ρ − π is one flip.** -/
theorem rho_minus_pion : alignedPairs 2 2 - alignedPairs 0 2 = 1 := by
  rw [rho_aligned, pion_aligned]; norm_num

end PMAction.PairSpin
