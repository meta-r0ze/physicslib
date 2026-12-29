import PMAtoms.Aufbau
import Mathlib.Tactic

/-!
# Hund's first rule from the persistence filter

Two electrons of the same spin can persist together only in a spatially antisymmetric state, so
they never share a point: same-spin pairs carry no coincidence events, and a configuration with
more same-spin pairs has fewer distinction events and persists better. This is the filter that
gives the nuclear like-pair weight (`AtomSubstrate.pair_dimensions`, read in `IsospinLedger`), applied to electrons.

Within a subshell of `m = 2ℓ+1` orbitals, `k` electrons split into `up` and `down` with
`up, down ≤ m` (Pauli; `spinStates = 2` from `PL.trace`). The same-spin pair count
`C(up,2) + C(down,2)` is largest for the most aligned split `up = min(k, m)`
(`hund_maximizes`), and only that split and its mirror reach it (`hund_unique`). Its spin is
`2S = min(k, 2m − k)` (`hundSpin2`). That is Hund's first rule, derived by counting.

The multiplicities are conditional on the supplied configurations.
The spin rule does not select the fill order.
-/

namespace PMAtoms.Hund
open PMAtoms.Aufbau

/-- Same-spin pairs of a spin split. -/
def sameSpinPairs (up down : ℕ) : ℕ := up.choose 2 + down.choose 2

/-- The most aligned split: as many up-spins as there are orbitals. -/
def hundUp (m k : ℕ) : ℕ := min k m

/-- `2S` of the most aligned split of `k` electrons in subshell `ℓ` (`m = 2ℓ+1` orbitals). -/
def hundSpin2 (l k : ℕ) : ℕ := hundUp (2 * l + 1) k - (k - hundUp (2 * l + 1) k)

/-- **The aligned split maximizes same-spin pairs** (`s, p, d, f` subshells, every Pauli-allowed
occupation and split). -/
theorem hund_maximizes :
    ∀ l < 4, ∀ k ≤ 2 * (2 * l + 1), ∀ up ≤ k, up ≤ 2 * l + 1 → k - up ≤ 2 * l + 1 →
      sameSpinPairs up (k - up) ≤
        sameSpinPairs (hundUp (2 * l + 1) k) (k - hundUp (2 * l + 1) k) := by
  decide +kernel

/-- **Only the aligned split and its mirror reach the maximum.** -/
theorem hund_unique :
    ∀ l ∈ List.range 4, ∀ k ∈ List.range (2 * (2 * l + 1) + 1), ∀ up ∈ List.range (k + 1),
      (up ≤ 2 * l + 1 ∧ k - up ≤ 2 * l + 1 ∧
        sameSpinPairs up (k - up) =
          sameSpinPairs (hundUp (2 * l + 1) k) (k - hundUp (2 * l + 1) k)) →
        up = hundUp (2 * l + 1) k ∨ k - up = hundUp (2 * l + 1) k := by
  decide +kernel

/-- `2S = min(k, 2m − k)`. -/
theorem hundSpin2_eq : ∀ l < 4, ∀ k ≤ 2 * (2 * l + 1),
    hundSpin2 l k = min k (2 * (2 * l + 1) - k) := by
  decide +kernel

/-- Ground-state `2S` of a configuration: each subshell aligned, and the subshells aligned with
each other (which also maximizes same-spin pairs). -/
def configSpin2 (c : List ((ℕ × ℕ) × ℕ)) : ℕ := (c.map fun p => hundSpin2 p.1.2 p.2).sum

/-- Ground-state multiplicity `2S+1` of the Aufbau configuration of `z` electrons. -/
def groundMultiplicity (z : ℕ) : ℕ := configSpin2 (configuration z) + 1

/-- Predicted multiplicities from the supplied fill order. -/
theorem groundMultiplicity_aufbau :
    (List.range 54).map (fun i => groundMultiplicity (i + 1)) =
      [2, 1, 2, 1, 2, 3, 4, 3, 2, 1,
       2, 1, 2, 3, 4, 3, 2, 1,
       2, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1,
       2, 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1] := by
  decide +kernel

end PMAtoms.Hund
