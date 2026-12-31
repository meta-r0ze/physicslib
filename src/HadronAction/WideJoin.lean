import HadronAction.PriceOut

/-!
# The join of a quark in a nucleon that is very many links wide

`E8Transitions.JoinSlope`: `g_A` waits on the join `J` of a quark. On links as long as a nucleon it is `0.96`. Here the other end is taken: links far smaller than the whole, with a line that costs `s` for a unit of length.

* `pure`: **then `J` is one number, the same for each price `s`.** If all is made wider by one factor, the join does not see it. So no price of a link can mend it.
* `no_flip`: **if a line reads only where the quarks are, a quark with its spin turned costs the same.** So such a bill has no price for a flip and no gap to the Δ.

**By number** (`tools/nucleon_wide.py`), with all filled waves at rest in their own bill, the turn of the walls kept, and one more wave for each colour:

| | `J` | `g_A` with no pairs |
| --- | --- | --- |
| The middle of the whole is held | `0.191` | `0.77` |
| The motion of the middle taken out, roughly | `0.25` | `0.84` |
| With an attraction `−Q/l` at short distance, `Q` up to one | `0.19` to `0.20` | the same |
| Each quark has a hold of `0.5` of its own, in units of `√s` | `0.62` | `1.24` |
| The same with `0.8` | `0.71` | `1.34` |

The digits do not change with the grid. **The measured `g_A` asks for `0.715`.** So one end is far too high and the other one far too low.

**What this says.** The wide end does not mend `g_A`, so the length of a link is not the only thing that is open. This bill gives a quark too little hold: about a half of `√s` is missing. The bill reads places and no spin, and so it has no price for a flip either.

**The write of the spin put in** (`E8Transitions.SpinWrite`, `nucleon_wide.py` with `write`). One hop reads what another one writes across the way, with the same strength `Q` as the pull at short distance. So one number has to give two: `J`, and the gap to the Δ. `r` is the size.

| The write gets there | `Q` | `J`, middle taken out | Gap to the Δ times `r` |
| --- | --- | --- | --- |
| | `0` | `0.25` | `0` |
| at once | `0.6` | `0.40` | `0.19` |
| at once | `1.0` | `0.70` | `0.21` |
| late | `1.3` | `0.37` | `0.42` |
| late | `2.5` | `0.70` | `0.50` |
| Asked for, by hand | | `0.715` | `1.4` |

* **It goes the right way in both.** The filled waves get far more hold from the write, and spins alike cost more.
* **The test fails.** Where `J` is right, the gap is three to seven times too small. More strength does not mend it, for the whole gets smaller too.
* The strength is not that of the readers. `2.13` sets give `Q = 0.1`, and one to two and a half are asked for. And `J` rises steeply there, so it is no sharp number.

**A line has no weight here**, and this is wrong for ends that move (`E8Action.LineWeight`). So the numbers above are for a bill that lacks a part.

**Limits.** The filled waves are at rest and do not answer the quark. On long links they answer by one part in a thousand (`VacuumRoom`). The line is straight and follows at once. The write is taken to second order in each reading, and `Q` is one number for all distances.
-/

namespace HadronAction.WideJoin

/-- **One join for all prices.** `K` are the hops, `L` the lines and `J` the join of a state, and `wide l` makes a state `l` times wider. -/
theorem pure {X : Type} (K L J : X → ℝ) (wide : ℝ → X → X) (hop : ∀ l x, 0 < l → K (wide l x) = K x / l) (line : ∀ l x, 0 < l → L (wide l x) = l * L x) (blind : ∀ l x, 0 < l → J (wide l x) = J x)
    {s c : ℝ} (hc : 0 < c) {x : X} (least : ∀ z, K x + s * L x ≤ K z + s * L z) :
    (∀ z, K (wide c⁻¹ x) + c ^ 2 * s * L (wide c⁻¹ x) ≤ K z + c ^ 2 * s * L z) ∧ J (wide c⁻¹ x) = J x := by
  have i : 0 < c⁻¹ := inv_pos.2 hc
  refine ⟨fun z => ?_, blind _ _ i⟩
  have h := least (wide c z)
  rw [hop c z hc, line c z hc] at h
  rw [hop _ x i, line _ x i]
  have m := mul_le_mul_of_nonneg_left h hc.le
  calc K x / c⁻¹ + c ^ 2 * s * (c⁻¹ * L x) = c * (K x + s * L x) := by field_simp
    _ ≤ c * (K z / c + s * (c * L z)) := m
    _ = _ := by field_simp

/-- The bill of three quarks: each hops by itself with the bill `k`, and a pair has a price by where the two are. -/
def bill {S P : Type} [Fintype P] (k : S → ℝ) (at' : S → P → ℝ) (V : P → P → ℝ) (q : Fin 3 → S) : ℝ :=
  ∑ i, k (q i) + ∑ i, ∑ j, if i < j then ∑ x, ∑ y, V x y * at' (q i) x * at' (q j) y else 0

/-- **To turn the spin of a quark costs nothing**, if the turn changes neither its hops nor where it is. -/
theorem no_flip {S P : Type} [Fintype P] (k : S → ℝ) (at' : S → P → ℝ) (V : P → P → ℝ) {turn : S → S} (hops : ∀ s, k (turn s) = k s) (place : ∀ s, at' (turn s) = at' s)
    (q : Fin 3 → S) (which : Fin 3 → Prop) [DecidablePred which] : bill k at' V (fun i => if which i then turn (q i) else q i) = bill k at' V q := by
  have a (i : Fin 3) : k (if which i then turn (q i) else q i) = k (q i) := by split_ifs <;> simp [hops]
  have b (i : Fin 3) : at' (if which i then turn (q i) else q i) = at' (q i) := by split_ifs <;> simp [place]
  simp only [bill, a, b]

end HadronAction.WideJoin
