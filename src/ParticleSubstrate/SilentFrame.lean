import ParticleSubstrate.GenerationClock

/-!
# Silent roots: what each generation key can move along within one clock phase

A silent root of a key has clock reading zero, so a move along it keeps the
clock phase. `GenerationClock.silent_tier_square` counts them (0, 2, 8 at the
reordered keys). This module states what they are.

| Key (tierKey) | Silent roots | Spacetime part |
| --- | --- | --- |
| (1,1) (`tierKey 0`) | none | none |
| (0,1) (`tierKey 1`) | the clock root, `+-cu` | the clock direction |
| (1,0) (`tierKey 2`) | `+-frame i`, i = 0..3 | four orthogonal unit vectors |

Each silent root splits as half spacetime, half internal (doubled vectors are
used so all coordinates are integers):

* `2 * frame i = T i + sign i * U`, with `T i` in the span of the aligned
  spacetime simple roots a, b, c, beta (`T_in_spacetime`) and `U` orthogonal to
  them (`U_internal`). The four `T i` are mutually orthogonal with norm 4
  (`T_orthonormal`): the spacetime parts form an orthonormal frame. All four
  share the one internal direction `U`, up to sign.
* `2 * cu = clockSpace + clockInternal`, with the same split (`clock_split`).
* Each frame vector has time component `+-1/2` along the clock's spacetime
  part (`time_components`), so their spatial parts form a regular tetrahedron.

The signed frame roots have mutual pairing 1 (`signed_frame_gram`), and their
differences are key-zero clock-silent roots (`signed_differences_silent`). So the span
at key (1,0) holds an `A4` (20 roots): a key-zero `A3` plus one node. At key (0,1) the
span holds only `+-cu` (an `A1`). The spans are empty, `A1`, `A4`.

What these roots are: every silent root of a nonzero key is a lepton mass-hop root, a root
whose internal part is the right-minus-left carrier difference of one generation (see
ParticleConstants `MassHop`; downstream, not imported here). The silent counts 2, 8, 0 are
that generation's in-phase hops over both signs. No lepton packet itself is silent; in the
aligned chart some colour-2 quark carriers coincide with these hop vectors.

These are finite lattice facts. They select no rate, occupied state, held
region or price.
-/
namespace ParticleSubstrate.SilentFrame
open E8Action.ClockRing E8Action.ClockAlignment GenerationClock E8Substrate

/-- Codes of the four silent basis roots at key (1,0), as in `silentBasisFour`. -/
def frameCode : Fin 4 → ℕ := ![334225949, 339885434, 402633951, 407460760]

/-- The four silent basis roots at key (1,0). -/
def frame (i : Fin 4) : V := ofCode (frameCode i)

theorem frame_is_silent_basis (i : Fin 4) :
    (fun j => (frame i j : ℚ)) = silentBasisFour i := rfl

/-- Shared internal direction (doubled). -/
def U : V := ![0, 0, 1, 0, -1, 0, 0, 0]

/-- Sign of the internal part of each frame root. -/
def sign : Fin 4 → ℤ := ![1, -1, -1, -1]

/-- Spacetime parts of the frame roots (doubled). -/
def T : Fin 4 → V :=
  ![![-2, -4, -5, -8, -7, -6, -4, -2],
    ![-2, -2, -3, -4, -3, -2, -2, -2],
    ![-2, -2, -3, -4, -3, -2, -2, 0],
    ![-2, -2, -3, -4, -3, -2, 0, 0]]

/-- Spacetime part of the clock root (doubled). -/
def clockSpace : V := ![2, 1, 2, 2, 1, 0, 0, 0]

/-- Internal part of the clock root (doubled). -/
def clockInternal : V := ![0, -1, -2, -2, -1, 0, 0, 0]

/-- Key (1,1) has no silent roots. -/
theorem electron_key_silent_none : silentVectors (tierKey 0) = [] := by
  decide +kernel

/-- The only silent roots at key (0,1) are the clock root and its negative. -/
theorem clock_key_silent_is_clock :
    silentVectors (tierKey 1) =
      [fun j => -(ClockPlane.cu j : ℚ), fun j => (ClockPlane.cu j : ℚ)] := by
  decide +kernel

/-- Each frame root is its spacetime part plus a signed shared internal part. -/
theorem frame_split : ∀ i : Fin 4, ∀ j : Fin 8,
    frame i j + frame i j = T i j + sign i * U j := by
  decide +kernel

/-- The spacetime parts are integer combinations of the aligned spacetime simple roots. -/
theorem T_in_spacetime :
    T 0 = a - beta ∧ T 1 = a + beta ∧ T 2 = a + b + b + beta ∧
      T 3 = a + b + b + c + c + beta := by
  decide +kernel

/-- The shared internal direction is orthogonal to the spacetime simple roots. -/
theorem U_internal :
    Lattices.pairing U a = 0 ∧ Lattices.pairing U b = 0 ∧
      Lattices.pairing U c = 0 ∧ Lattices.pairing U beta = 0 := by
  decide +kernel

/-- The spacetime parts are mutually orthogonal, each with doubled norm 4. -/
theorem T_orthonormal : ∀ i j : Fin 4,
    Lattices.pairing (T i) (T j) = if i = j then 4 else 0 := by
  decide +kernel

theorem U_norm : Lattices.pairing U U = 4 := by decide +kernel

/-- The clock root splits the same way. -/
theorem clock_split : ∀ j : Fin 8,
    ClockPlane.cu j + ClockPlane.cu j = clockSpace j + clockInternal j := by
  decide +kernel

theorem clockSpace_in_spacetime : clockSpace = -(a + b + b + c + beta + beta) := by
  decide +kernel

theorem clockInternal_internal :
    Lattices.pairing clockInternal a = 0 ∧ Lattices.pairing clockInternal b = 0 ∧
      Lattices.pairing clockInternal c = 0 ∧ Lattices.pairing clockInternal beta = 0 := by
  decide +kernel

theorem clock_norms :
    Lattices.pairing clockSpace clockSpace = 4 ∧
      Lattices.pairing clockInternal clockInternal = 4 := by
  decide +kernel

/-- Each frame vector's spacetime part has component sign i * 1/2 along the
clock's spacetime part (doubled: 2 * sign i). -/
theorem time_components : ∀ i : Fin 4,
    Lattices.pairing (T i) clockSpace = 2 * sign i := by
  decide +kernel

/-- The frame's internal direction and the clock's internal part overlap. -/
theorem shared_internal : Lattices.pairing U clockInternal = -2 := by
  decide +kernel

/-- The signed frame roots `sign i * frame i` have pairing 2 with themselves and 1 with
each other: the Gram matrix of the vectors `e0 - ei` of an `A4`. -/
theorem signed_frame_gram : ∀ i j : Fin 4,
    Lattices.pairing (sign i • frame i) (sign j • frame j) = if i = j then 2 else 1 := by
  decide +kernel

/-- **The silent span at key (1,0) contains an `A4`.** The differences of signed frame
roots are E8 roots of key zero with clock reading zero. With the eight frame roots they
give the twenty roots of an `A4`: a key-zero `A3` plus one extra node. The key-zero
part singles out a 3 + 1 split of the span. -/
theorem signed_differences_silent : ∀ i j : Fin 4, i ≠ j →
    (sign i • frame i - sign j • frame j) ∈ rootList ∧
    glueKey (sign i • frame i - sign j • frame j) = 0 ∧
    clockReading (sign i • frame i - sign j • frame j) = 0 := by
  decide +kernel

end ParticleSubstrate.SilentFrame
