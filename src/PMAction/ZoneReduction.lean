import PMAction.ShiftedZone

/-!
# The D₄ symbol is periodic, and every momentum reduces into the zone

The substrate's momenta are read modulo its reciprocal lattice. In units of `π/a` that lattice is
the integer vectors whose entries all have the same parity (`D4Star`; `ℤ⁴ ∪ (ℤ + ½)⁴` in units of
`2π/a`, the dual of the D₄ root lattice).

* `rk_even`: a root pairs every such vector to an even integer. A root has two nonzero entries
  `±1` (`dot = 2`), so its pairing with a same-parity vector is even.
* `symbol_periodic`: hence the symbol is unchanged by the shift `(π/a) m`. On the substrate two
  momenta that differ by a reciprocal vector are the same momentum (umklapp).
* `zone_reduce`: every momentum reduces into the zone (`ZoneBound.Zone`, the 24-cell). Round each
  coordinate to `[−π, π]` by an even vector; if the cross-polytope bound `Σ|xᵢ| ≤ 2π` fails, shift
  by the odd vector of signs, which maps `|xᵢ|` to `π − |xᵢ|`.
* `symbol_reduce`: so the symbol at any momentum is the symbol at a zone point, where the zone
  bound `symbol ≥ |k|²/π²` holds (`ZoneBound.symbol_zone_lower`).

`reisz_conditions` collects what the lattice power-counting theorem needs of a propagator: the
scaling form, periodicity, the lower bound on all of momentum space (no doublers) and the
continuum limit.

This is the periodic domination the zone-edge regime of a loop needs: a leg whose momentum leaves
the zone is bounded by its reduced momentum, not by `Δ` alone.
-/

noncomputable section
namespace PMAction.ZoneReduction
open Real PMAction.LeadingLog PMAction.ZoneBound PMAction.D4Gauge

/-- Same-parity integer vectors: the reciprocal lattice in units of `π/a`. -/
def D4Star (m : Fin 4 → ℤ) : Prop := ∀ i, Even (m i - m 0)

/-- **A root pairs a reciprocal vector to an even integer.** -/
lemma rk_even {r : Fin 4 → Fin 3} (hr : r ∈ roots) {m : Fin 4 → ℤ} (hm : D4Star m) :
    Even (∑ i, vec r i * m i) := by
  have hmi : ∀ i, (m i : ZMod 2) = (m 0 : ZMod 2) := fun i => by
    have h := hm i
    rw [even_iff_two_dvd] at h
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m i - m 0) 2).mpr (by exact_mod_cast h)
    push_cast at h2
    exact sub_eq_zero.mp h2
  have hdot : ∑ i, vec r i * vec r i = 2 := (Finset.mem_filter.mp hr).2
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  have hsum : (∑ i, (vec r i : ZMod 2)) = ((∑ i, vec r i * vec r i : ℤ) : ZMod 2) := by
    push_cast
    simp only [hsq]
  have key : ((∑ i, vec r i * m i : ℤ) : ZMod 2) = 0 := by
    push_cast
    simp only [hmi]
    rw [← Finset.sum_mul, hsum, hdot]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [even_iff_two_dvd]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp key

/-- **The symbol is periodic under the reciprocal lattice.** -/
theorem symbol_periodic {a : ℝ} (ha : a ≠ 0) (w : Fin 4 → ℝ) {m : Fin 4 → ℤ} (hm : D4Star m) :
    symbol a (fun i => w i + π / a * m i) = symbol a w := by
  unfold symbol
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨t, ht⟩ := rk_even hr hm
  have hd : a * rk r (fun i => π / a * (m i : ℝ)) = (t : ℝ) * (2 * π) := by
    unfold rk
    rw [Finset.mul_sum]
    have hs : ((∑ i, vec r i * m i : ℤ) : ℝ) = ((t + t : ℤ) : ℝ) := by rw [ht]
    push_cast at hs
    have hc : a * (π / a) = π := by field_simp
    calc ∑ i, a * ((vec r i : ℝ) * (π / a * (m i : ℝ)))
        = π * ∑ i, (vec r i : ℝ) * (m i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show a * ((vec r i : ℝ) * (π / a * (m i : ℝ))) =
            (a * (π / a)) * ((vec r i : ℝ) * (m i : ℝ)) by ring, hc]
      _ = (t : ℝ) * (2 * π) := by rw [hs]; ring
  rw [ShiftedZone.rk_add, mul_add, hd, Real.cos_add_int_mul_two_pi]

/-- **Every point reduces into the zone**, by a reciprocal vector with entries at most
`|xᵢ|/π + 2`. -/
theorem zone_reduce (x : Fin 4 → ℝ) :
    ∃ m : Fin 4 → ℤ, D4Star m ∧ (∀ i, |(m i : ℝ)| ≤ |x i| / π + 2) ∧
      Zone (fun i => x i - π * m i) := by
  have hπ : 0 < π := pi_pos
  set n : Fin 4 → ℤ := fun i => round (x i / (2 * π)) with hn
  have hr : ∀ i, |x i - 2 * π * n i| ≤ π := fun i => by
    have h := abs_sub_round (x i / (2 * π))
    have e : x i - 2 * π * n i = 2 * π * (x i / (2 * π) - round (x i / (2 * π))) := by
      simp only [hn]
      rw [mul_sub]
      congr 1
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hnb : ∀ i, |(n i : ℝ)| ≤ |x i| / (2 * π) + 1 / 2 := fun i => by
    have h := abs_sub_round (x i / (2 * π))
    have h2 : |(round (x i / (2 * π)) : ℝ)| ≤ |x i / (2 * π)| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (round (x i / (2 * π)) : ℝ) (x i / (2 * π))
      rw [abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h2
    simpa [hn] using h2
  set y : Fin 4 → ℝ := fun i => x i - 2 * π * n i with hy
  have hr' : ∀ i, |y i| ≤ π := fun i => hr i
  by_cases hsum : ∑ i, |y i| ≤ 2 * π
  · refine ⟨fun i => 2 * n i,
      fun i => ⟨n i - n 0, by show 2 * n i - 2 * n 0 = (n i - n 0) + (n i - n 0); ring⟩,
      fun i => ?_, ?_⟩
    · beta_reduce
      push_cast
      rw [abs_mul, abs_two]
      have := hnb i
      have h1 : 2 * (|x i| / (2 * π) + 1 / 2) = |x i| / π + 1 := by
        first | (field_simp; ring) | field_simp
      linarith
    · beta_reduce
      refine ⟨fun i => ?_, ?_⟩
      · have := hr i; push_cast; rwa [show x i - π * (2 * (n i : ℝ)) = x i - 2 * π * n i by ring]
      · have e : ∀ i, x i - π * ((2 * n i : ℤ) : ℝ) = y i := fun i => by
          simp only [hy]; push_cast; ring
        simp only [e]; exact hsum
  · set s : Fin 4 → ℤ := fun i => if 0 ≤ y i then 1 else -1 with hs
    have hsy : ∀ i, |y i - π * s i| = π - |y i| := fun i => by
      have hyi := hr' i
      simp only [hs]
      split_ifs with h
      · rw [abs_of_nonneg h] at hyi ⊢
        push_cast
        rw [abs_of_nonpos (by linarith)]; ring
      · push Not at h
        rw [abs_of_neg h] at hyi ⊢
        push_cast
        rw [abs_of_nonneg (by linarith)]; ring
    have hsodd : ∀ i, Odd (s i) := fun i => by
      simp only [hs]; split_ifs
      · exact odd_one
      · exact ⟨-1, by ring⟩
    refine ⟨fun i => 2 * n i + s i, fun i => ?_, fun i => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hsodd i
      obtain ⟨v, hv⟩ := hsodd 0
      refine ⟨n i - n 0 + u - v, ?_⟩
      show 2 * n i + s i - (2 * n 0 + s 0) = _
      rw [hu, hv]; ring
    · beta_reduce
      have hs1 : |(s i : ℝ)| ≤ 1 := by
        simp only [hs]; split_ifs <;> norm_num
      push_cast
      have h3 := abs_add_le (2 * (n i : ℝ)) (s i)
      rw [abs_mul, abs_two] at h3
      have := hnb i
      have h1 : 2 * (|x i| / (2 * π) + 1 / 2) = |x i| / π + 1 := by
        first | (field_simp; ring) | field_simp
      linarith
    · have e : ∀ i, x i - π * ((2 * n i + s i : ℤ) : ℝ) = y i - π * s i := fun i => by
        simp only [hy]; push_cast; ring
      beta_reduce
      refine ⟨fun i => ?_, ?_⟩
      · simp only [e, hsy]; linarith [abs_nonneg (y i)]
      · simp only [e, hsy]
        push Not at hsum
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
        push_cast
        linarith

/-- **The symbol at any momentum is the symbol at a zone point.** -/
theorem symbol_reduce {a : ℝ} (ha : 0 < a) (w : Fin 4 → ℝ) :
    ∃ m : Fin 4 → ℤ, D4Star m ∧ (∀ i, |(m i : ℝ)| ≤ a * |w i| / π + 2) ∧
      Zone (fun i => a * (w i - π / a * m i)) ∧
      symbol a w = symbol a (fun i => w i - π / a * m i) := by
  obtain ⟨m, hm, hb, hz⟩ := zone_reduce (fun i => a * w i)
  refine ⟨m, hm, fun i => ?_, ?_, ?_⟩
  · have := hb i
    beta_reduce at this
    rwa [abs_mul, abs_of_pos ha] at this
  · have hc : a * (π / a) = π := by field_simp
    have e : (fun i => a * (w i - π / a * m i)) = fun i => a * w i - π * m i := by
      funext i; rw [mul_sub, ← mul_assoc, hc]
    rw [e]; exact hz
  · have := symbol_periodic ha.ne' (fun i => w i - π / a * m i) hm
    rw [← this]
    congr 1
    funext i
    push_cast
    ring

/-- **The D₄ propagator meets the lattice power-counting conditions** (Reisz, Commun. Math. Phys.
116 (1988) 81): it is `1/a²` times a fixed trigonometric polynomial of `a k` (`scaling`); it is
periodic under the reciprocal lattice; on the whole momentum space it is bounded below by the
squared length of the reduced momentum (no zero but the lattice points: no doublers); and it is the
continuum's `|k|²` up to `a²|k|⁴/12`. -/
theorem reisz_conditions {a : ℝ} (ha : 0 < a) (w : Fin 4 → ℝ) :
    symbol a w = symbol 1 (fun i => a * w i) / a ^ 2 ∧
      (∀ m : Fin 4 → ℤ, D4Star m → symbol a (fun i => w i + π / a * m i) = symbol a w) ∧
      (∃ m : Fin 4 → ℤ, D4Star m ∧ Zone (fun i => a * (w i - π / a * m i)) ∧
        kappa / 6 * sq4 (fun i => w i - π / a * m i) ≤ symbol a w) ∧
      |symbol a w - sq4 w| ≤ a ^ 2 / 12 * sq4 w ^ 2 := by
  refine ⟨?_, fun m hm => symbol_periodic ha.ne' w hm, ?_, ?_⟩
  · unfold symbol
    have hrk : ∀ r, 1 * rk r (fun i => a * w i) = a * rk r w := fun r => by
      unfold rk
      rw [one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hrk]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    field_simp
  · obtain ⟨m, hm, _, hz, heq⟩ := symbol_reduce ha w
    refine ⟨m, hm, hz, ?_⟩
    rw [heq]
    exact symbol_zone_lower ha hz
  · have h := symbol_gap ha w
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

end PMAction.ZoneReduction
