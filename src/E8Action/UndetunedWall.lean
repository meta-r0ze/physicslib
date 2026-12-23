import E8Action.NodeAmplitude

/-!
# Degeneracy of the undetuned wall under swap symmetry

The retired light-wire factorization: the light mass is `D_R (δ_O + cyc κ_O)`. If the other wall were also at the
Wilson point (`δ_O = 0`, no departure from `r = 1`, `E8Action.ZeroModeCoupling`), it would be
`D_R · cyc κ_O`.

* `diag_cyc`: a diagonal matrix times a cyclic shift is a cyclic shift with entries
  `a_{h+1} c_h`, so (`CyclicSeesaw.gram_cyc`, `undetuned_gram`) the masses are
  `|a_{h+1} c_h|`.
* Bookkeeping: row `g` carries `κ_R(e g)`; the shift's entry at `(h + 1, h)` is the other wall's
  single-wall move between generations `h` and `h + 1`, of class `e h` (glue arithmetic,
  `ParticleConstants.GenerationDiagonal.single_wall_class`). `E8Action.DetunedWire` states this as a definition.
* With the swap × exchange symmetry (`κ_O(v) = κ_R(v) = K`, `κ_O(s) = κ_R(c)`, `κ_O(c) = κ_R(s)`,
  `|κ_R(s)| = |κ_R(c)| = k`) the shift is `(K, κ_R(c), κ_R(s))` and `undetuned_operator` gives entries
  `κ_R(s) K`, `κ_R(c)²`, `K κ_R(s)`: masses `(kK, k², kK)`.

(`undetuned_masses_matching`, with the shift `(κ_R(s), K, κ_R(c))`, belonged to a 2026-11 placement
that mixed two state spaces; withdrawn, E8Action OVERVIEW.)

The first and third masses coincide. This cannot reproduce three distinct
charged rows (`RowTemplate.row_e`, `muon_value`, `tau_value`). The obstruction
is conditional on the factorization and symmetry. It does not force detuning
over changing either assumption.
-/

noncomputable section
namespace E8Action.UndetunedWall
open Matrix E8Action.CyclicSeesaw

/-- **A diagonal times a cyclic shift is a cyclic shift.** -/
theorem diag_cyc (a c : Fin 3 → ℂ) :
    diagonal a * cyc c = cyc ![a 1 * c 0, a 2 * c 1, a 0 * c 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyc, Matrix.diagonal_mul]

/-- **Its Gram matrix is diagonal**, so its masses are the entries' moduli. -/
theorem undetuned_gram (a c : Fin 3 → ℂ) :
    (diagonal a * cyc c)ᴴ * (diagonal a * cyc c) =
      diagonal fun j => star (![a 1 * c 0, a 2 * c 1, a 0 * c 2] j) *
        ![a 1 * c 0, a 2 * c 1, a 0 * c 2] j := by
  rw [diag_cyc, gram_cyc]

/-- **With the symmetry the undetuned entries are `(κ_R(s) K, κ_R(c)², K κ_R(s))`.** Rows carry
`(K, κ_R(s), κ_R(c))`; the shift carries `(κ_O(v), κ_O(s), κ_O(c)) = (K, κ_R(c), κ_R(s))`. -/
theorem undetuned_operator (K ks kc : ℂ) :
    diagonal ![K, ks, kc] * cyc ![K, kc, ks] = cyc ![ks * K, kc * kc, K * ks] := by
  rw [diag_cyc]; rfl

end E8Action.UndetunedWall
