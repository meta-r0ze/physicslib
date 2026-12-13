import PMAtoms.E8AtomValues
import Mathlib.Tactic

/-!
# Nuclear magic numbers from E8

The standard spherical magic numbers and the actinide deformed closures all have
E8 expressions:

`2=χ`, `8=Dχ`, `20=Dσ`, `28=D(σ+χ)`, `50=χσ²`,
`82=2(Δ−χ)`, `126=(σ−χ)(Δ−1)`, `184=D(Δ+σ−χ)`.

The deformed actinide closures are `96=2(Δ+σ)` and
`152=(σ−χ)Δ+(ν+σ+χ)`.

This module records the ladder; the shell-correction energy is a separate model.
-/

namespace PMAtoms

/-- First nuclear magic number `2 = χ`. -/
def magic2 : Nat := χ
theorem magic2_eq : magic2 = 2 := by norm_num [magic2, χ, E8Substrate.baseline]

/-- `8 = Dχ`. -/
def magic8 : Nat := D * χ
theorem magic8_eq : magic8 = 8 := by norm_num [magic8, D, χ, E8Substrate.baseline]

/-- `20 = Dσ`. -/
def magic20 : Nat := D * σ
theorem magic20_eq : magic20 = 20 := by norm_num [magic20, D, σ, E8Substrate.baseline]

/-- `28 = D(σ+χ)`. -/
def magic28 : Nat := D * (σ + χ)
theorem magic28_eq : magic28 = 28 := by norm_num [magic28, D, σ, χ, E8Substrate.baseline]

/-- `50 = χσ²`. -/
def magic50 : Nat := χ * σ ^ 2
theorem magic50_eq : magic50 = 50 := by norm_num [magic50, χ, σ, E8Substrate.baseline]

/-- `82 = 2(Δ−χ)`. -/
def magic82 : Nat := 2 * (Δ - χ)
theorem magic82_eq : magic82 = 82 := by
  norm_num [magic82, Δ, χ, E8Substrate.baseline]

/-- `126 = (σ−χ)(Δ−1)`. -/
def magic126 : Nat := (σ - χ) * (Δ - 1)
theorem magic126_eq : magic126 = 126 := by
  norm_num [magic126, σ, χ, Δ, E8Substrate.baseline]

/-- Deformed proton closure `96 = 2(Δ+σ)`. -/
def magic96 : Nat := 2 * (Δ + σ)
theorem magic96_eq : magic96 = 96 := by
  norm_num [magic96, Δ, σ, E8Substrate.baseline]

/-- `184 = D(Δ+σ−χ)`. -/
def magic184 : Nat := D * (Δ + σ - χ)
theorem magic184_eq : magic184 = 184 := by
  norm_num [magic184, D, Δ, σ, χ, E8Substrate.baseline]

/-- The spherical and deformed nuclear closure ladder. -/
def nuclearMagic : List Nat :=
  [magic2, magic8, magic20, magic28, magic50, magic82, magic96, magic126, deformedNeutronShell, magic184]

theorem nuclearMagic_eq : nuclearMagic = [2, 8, 20, 28, 50, 82, 96, 126, 152, 184] := by
  simp [nuclearMagic, magic2_eq, magic8_eq, magic20_eq, magic28_eq, magic50_eq,
    magic82_eq, magic96_eq, magic126_eq, deformedNeutronShell_eq, magic184_eq]


/-- Nuclear shell occupations between the E8 closures. -/
def nuclearShellSizes : List Nat :=
  [magic2, magic8 - magic2, magic20 - magic8, magic28 - magic20,
   magic50 - magic28, magic82 - magic50, magic96 - magic82,
   magic126 - magic96, deformedNeutronShell - magic126, magic184 - deformedNeutronShell]

theorem nuclearShellSizes_eq :
    nuclearShellSizes = [2, 6, 12, 8, 22, 32, 14, 30, 26, 32] := by
  simp [nuclearShellSizes, magic2_eq, magic8_eq, magic20_eq, magic28_eq,
    magic50_eq, magic82_eq, magic96_eq, magic126_eq, deformedNeutronShell_eq, magic184_eq]

/-- E8 shell ladder used by the decay/level layer. -/
def e8ShellLadder : List Nat := nuclearMagic

/-- E8 shell occupations. -/
def e8ShellOccupations : List Nat := nuclearShellSizes

theorem e8ShellLadder_eq :
    e8ShellLadder = [2, 8, 20, 28, 50, 82, 96, 126, 152, 184] :=
  nuclearMagic_eq

theorem e8ShellOccupations_eq :
    e8ShellOccupations = [2, 6, 12, 8, 22, 32, 14, 30, 26, 32] :=
  nuclearShellSizes_eq

end PMAtoms
