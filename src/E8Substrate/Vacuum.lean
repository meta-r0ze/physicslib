import E8Substrate.SelfReadable
import E8Substrate.OrthogonalExchange
import E8Substrate.ClaimBoundary
import E8Substrate.ClockPlane
import E8Substrate.Channels
import E8Substrate.DiscriminantGroup
import E8Substrate.Sectors

/-!
# The vacuum postulates and the main selection theorem

A *substrate* is an integral symmetric quadratic cost on the address lattice `ℤⁿ`.
Each postulate below is a formal reading of a Persistence Mechanics requirement
for a persisting closed system. They are stated as hypotheses; their PM
motivation is recorded in the docstrings and in the paper's postulate table.

Main results:

* `geometric_selects_e8`: the geometric postulates plus Economy force `E₈`.
* `e8_satisfies`: `E₈` satisfies every postulate (the set is consistent).
* `vacuum_selects`: adding the clock postulates also forces `Δ = 43`, and the
  six-term index then lies in `(137.035999212381397211, 137.035999212381397213)`.

Rank divisibility by eight, positivity, evenness and unimodularity are not
assumed: they are derived from the postulates.
-/

namespace E8Substrate.Vacuum
open Matrix

/-- A candidate substrate: integral symmetric configuration cost on `ℤⁿ`. -/
structure Substrate where
  n : ℕ
  A : Matrix (Fin n) (Fin n) ℤ
  symm : A.IsSymm

/-- The geometric postulates. -/
structure Geometric (s : Substrate) : Prop where
  /-- **Finiteness.** Every bounded-cost set of states is finite. -/
  finite : ∀ c : ℤ, {z : Fin s.n → ℤ | z ⬝ᵥ (s.A *ᵥ z) ≤ c}.Finite
  /-- **Conservation under Closure.** Every one-bit distinction of the closed substrate is
  detectable by a substrate probe at one-bit resolution. -/
  readable : SelfReadable.BitReadable s.A
  /-- **Map.** Addresses are bits: every glue element is its own inverse, `2Λ* ⊆ Λ`. -/
  bitAddressed : ∃ M : Matrix (Fin s.n) (Fin s.n) ℤ, s.A * M = (2 : ℤ) • 1
  /-- **Protocol / Causality.** A nontrivial exchange law exists that is alternating
  (operations commute with themselves) and local (zero-pairing operations commute). -/
  exchange : ∃ C : OrthogonalExchange.Exchange s.n, OrthogonalExchange.Alternating C ∧
    OrthogonalExchange.OrthogonalLocal s.A C ∧ C ≠ 0

/-- **Economy** (PM selection principle): no substrate meeting the geometric postulates
has smaller rank. -/
def Economical (s : Substrate) : Prop := ∀ t : Substrate, Geometric t → s.n ≤ t.n

/-- What the geometric postulates imply about the lattice. -/
theorem geometric_lattice {s : Substrate} (h : Geometric s) :
    (s.A.map (Int.cast : ℤ → ℝ)).PosDef ∧ (∀ z, Even (z ⬝ᵥ (s.A *ᵥ z))) ∧
      IsUnit s.A.det ∧ 0 < s.n := by
  obtain ⟨C, halt, hloc, hC⟩ := h.exchange
  obtain ⟨M, hM⟩ := h.bitAddressed
  refine ⟨(Translation.posDef_iff_finite_levels s.symm).mpr h.finite,
    OrthogonalExchange.orthogonal_nontrivial_exchange_forces_even s.A s.symm C halt hloc hC,
    SelfReadable.bitAddressed_bitReadable_unimodular s.A M hM h.readable, ?_⟩
  rcases Nat.eq_zero_or_pos s.n with h0 | h0
  · exfalso; apply hC
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    have hx : x = 0 := funext fun i => absurd i.2 (by omega)
    simp [hx]
  · exact h0

/-- **Every geometric substrate is unimodular: `det = 1`.** Positive-definiteness gives
`det > 0`; self-readability gives `IsUnit det` (`det = ±1`). Hence a *volume*-based economy
is **degenerate** over the geometric family — every candidate has unit covolume — and rank is
the only nondegenerate economy parameter, which is why `Economical` is selection by rank.
(Independence of that selection is `VacuumIndependence.economy_needed`: `E₈ ⊕ E₈` is
geometric with rank 16.) -/
theorem geometric_det_one {s : Substrate} (h : Geometric s) : s.A.det = 1 := by
  obtain ⟨hp, -, hd, -⟩ := geometric_lattice h
  rcases Int.isUnit_iff.mp hd with h1 | h1
  · exact h1
  · exfalso
    have hpos : (0 : ℝ) < (s.A.det : ℝ) := by
      have h := hp.det_pos
      rwa [← Int.cast_det] at h
    rw [h1] at hpos
    norm_num at hpos

/-- Volume cannot select: all geometric substrates share determinant `1`. -/
theorem geometric_det_degenerate {t u : Substrate} (ht : Geometric t) (hu : Geometric u) :
    t.A.det = u.A.det :=
  (geometric_det_one ht).trans (geometric_det_one hu).symm

/-- **Conservation → θ symmetries (S2). T law.** The state enumeration of a geometric substrate —
its theta series `θ_s(z) = Σ_z exp(−π z zᵀ A z)` — is invariant under the shift `z ↦ z − i`, and
this is *equivalent* to the substrate's **evenness** (`Translation.even_iff_T_invariant`), which the
Protocol / orthogonal-exchange postulate forces. So the `T` symmetry is not an extra input. -/
theorem state_sum_T {s : Substrate} (h : Geometric s) :
    ∀ z : ℂ, 0 < z.re →
      RankEight.theta (s.A.map (Int.cast : ℤ → ℝ)) (z - Complex.I) =
      RankEight.theta (s.A.map (Int.cast : ℤ → ℝ)) z :=
  (Translation.even_iff_T_invariant (geometric_lattice h).1).mp (geometric_lattice h).2.1

/-- **Conservation → θ symmetries (S2). S law.** The theta series of a geometric substrate is
covariant under inversion `z ↦ 1/z`, and this is *equivalent* to **unimodularity**
(`Translation.unimodular_iff_S_covariant`), forced by Map / Closure / self-readability. So the `S`
symmetry is not an extra input either: Conservation and Closure **force** both transformation laws
of the state sum. -/
theorem state_sum_S {s : Substrate} (h : Geometric s) :
    ∀ z : ℂ, 0 < z.re →
      RankEight.theta (s.A.map (Int.cast : ℤ → ℝ)) z =
      ((z ^ (1 / 2 : ℂ)) ^ s.n)⁻¹ *
      RankEight.theta (s.A.map (Int.cast : ℤ → ℝ)) z⁻¹ :=
  (Translation.unimodular_iff_S_covariant (geometric_lattice h).1).mp (geometric_lattice h).2.2.1

/-- Every substrate meeting the geometric postulates has rank at least eight. -/
theorem geometric_rank {s : Substrate} (h : Geometric s) : 8 ≤ s.n := by
  obtain ⟨hp, he, hd, hn⟩ := geometric_lattice h
  have := RankEight.rank_dvd_eight s.A hp he hd
  exact Nat.le_of_dvd hn this

/-- The `E₈` substrate. -/
def e8 : Substrate := ⟨8, Lattices.gram, Lattices.gram_symmetric⟩

theorem e8_geometric : Geometric e8 := by
  obtain ⟨hp, he, hd⟩ := RankEight.e8_even_unimodular
  refine ⟨(Translation.posDef_iff_finite_levels e8.symm).mp hp, ?_, ?_,
    OrthogonalExchange.e8_exchange_form_witness⟩
  · rw [SelfReadable.bitReadable_iff_odd]
    rcases Int.isUnit_iff.mp hd with h1 | h1 <;> change Odd Lattices.gram.det <;> rw [h1] <;> decide
  · refine ⟨(2 : ℤ) • Lattices.gramInverse, ?_⟩
    have h1 : Lattices.gram * Lattices.gramInverse = 1 :=
      mul_eq_one_comm.mp Lattices.gram_inverse
    change Lattices.gram * ((2 : ℤ) • Lattices.gramInverse) = (2 : ℤ) • 1
    rw [Matrix.mul_smul, h1]

theorem e8_economical : Economical e8 := fun _ ht => geometric_rank ht

/-- **Survival dilutes with rank.** If a substrate's `n` registers each survive a cycle
independently with probability `p ∈ (0,1)`, the whole reference survives with probability `p ^ n`,
strictly decreasing in the rank `n`. -/
theorem survival_dilutes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m n : ℕ} (h : m < n) :
    p ^ n < p ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt h)
  have hk : k ≠ 0 := by omega
  rw [pow_add]
  calc p ^ m * p ^ k < p ^ m * 1 :=
        mul_lt_mul_of_pos_left (pow_lt_one₀ hp0.le hp1 hk) (pow_pos hp0 m)
    _ = p ^ m := mul_one _

/-- **Persistence selects the least rank.** Under independent register survival at rate `p < 1`,
the most persistent geometric substrate is the one of least rank, and `geometric_rank` gives
`8 ≤ s.n` with `e8` attaining it. This *derives* the `Economical` cost from a survival mechanism
instead of postulating it: Economy reduces to "registers survive independently with `p < 1`". -/
theorem least_rank_most_persistent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : Substrate}
    (h : Geometric s) : p ^ s.n ≤ p ^ e8.n :=
  pow_le_pow_of_le_one hp0.le hp1.le (geometric_rank h)

/-- **Multiplicative survival is geometric.** A positive function `F` of the register count that
multiplies over independent registers is `F n = F 1 ^ n`. This is the discrete `HazardForm` form
(one currency + no memory of exposure), so the substrate's per-period survival is the *product* of
its per-register survivals `F 1`. -/
theorem survival_geometric (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n)
    (hmul : ∀ m n, F (m + n) = F m * F n) : ∀ n, F n = F 1 ^ n := by
  have h0 : F 0 = 1 := by
    have h := hmul 0 0
    simp only [add_zero] at h
    nlinarith [h, hpos 0]
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [hmul n 1, ih, pow_succ]

/-- **A positive per-register cost gives `p ∈ (0,1)`.** The exponential filter `p = exp(−x)` of a
strictly positive cost `x` lies in `(0,1)`. -/
theorem exp_survival_unit (x : ℝ) (hx : 0 < x) :
    0 < Real.exp (-x) ∧ Real.exp (-x) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- **Economy from the hazard form (S3 closed).** Suppose period survival is a positive
function `F` of the register count that multiplies over independent registers (HazardForm premises
1–2) and that a positive per-register cost makes it strictly shrink (`F 1 < 1`, e.g. `F 1 = exp(−x)`
with `x > 0` by `exp_survival_unit`). Then `F s.n = F 1 ^ s.n` is maximized at the least geometric
rank, so **`Economical` is a consequence of the hazard form plus a positive per-register cost** — not
an independent postulate. -/
theorem economy_from_hazard (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n)
    (hmul : ∀ m n, F (m + n) = F m * F n) (h1 : F 1 < 1) {s : Substrate} (h : Geometric s) :
    F s.n ≤ F e8.n := by
  rw [survival_geometric F hpos hmul s.n, survival_geometric F hpos hmul e8.n]
  exact pow_le_pow_of_le_one (hpos 1).le h1.le (geometric_rank h)


/-- **`Economical e8` from the supplied hazard package.** This closes the formal bridge from
`economy_from_hazard` to the `Economical` predicate used by the main theorem: with a common
positive multiplicative survival `F` and `F 1 < 1`, every geometric substrate has survival at
most `F e8.n`, so e8 has least rank. Independent-register hazard composition and equal exposure
remain the supplied premises (see `economy_from_hazard`). -/
theorem e8_economical_of_hazard (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n)
    (hmul : ∀ m n, F (m + n) = F m * F n) (h1 : F 1 < 1) :
    Economical e8 := by
  intro t ht
  have hle := economy_from_hazard F hpos hmul h1 ht
  have hpow := survival_geometric F hpos hmul
  rw [hpow t.n, hpow e8.n] at hle
  by_contra hlt
  have hlt' : t.n < e8.n := by omega
  have hstrict : F 1 ^ e8.n < F 1 ^ t.n :=
    pow_lt_pow_right_of_lt_one₀ (hpos 1) h1 hlt'
  linarith

/-- **Main lattice theorem.** The geometric postulates and Economy force `E₈`. -/
theorem geometric_selects_e8 {s : Substrate} (h : Geometric s) (hmin : Economical s) :
    ClaimBoundary.IsE8 s.A := by
  obtain ⟨hp, he, hd, hn⟩ := geometric_lattice h
  have hle : s.n ≤ 8 := hmin e8 e8_geometric
  obtain ⟨n, A, hs⟩ := s
  have h8 : n = 8 := RankEight.minimal_rank_eight_of_lattice A hp he hd hn hle
  subst h8
  obtain ⟨P, hP, hgram⟩ := E8Unique.e8_unique A hp he hd
  exact ⟨Equiv.refl _, P, hP, by simpa using hgram⟩

/-- The postulates are consistent and determine the substrate up to isometry. -/
theorem substrate_exists_unique :
    (∃ s, Geometric s ∧ Economical s) ∧
      ∀ s, Geometric s → Economical s → ClaimBoundary.IsE8 s.A :=
  ⟨⟨e8, e8_geometric, e8_economical⟩, fun _ h hm => geometric_selects_e8 h hm⟩

/-- Gram matrix of two orthogonal copies of a rank-4 sector of type `k`
(`Sectors.cand`: `A₄, D₄, A₃A₁, A₂A₂, A₂A₁A₁, A₁⁴`, the rank-4 simply-laced root lattices). -/
def sectorGram (k : Fin 6) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if h : (i : ℕ) < 4 ∧ (j : ℕ) < 4 then Sectors.candF k ⟨i, h.1⟩ ⟨j, h.2⟩
  else if h' : 4 ≤ (i : ℕ) ∧ 4 ≤ (j : ℕ) then
    Sectors.candF k ⟨i - 4, by omega⟩ ⟨j - 4, by omega⟩
  else 0

/-- **Postulate B (sectors).** The substrate contains two orthogonal rank-4 root sectors of the
same type, one for addresses and one for internal state. Each is irreducible (not a further
orthogonal sum) and bit-addressed (involutive glue, the Map requirement applied to a sector). -/
def SectorPostulates (s : Substrate) : Prop :=
  ∃ (k : Fin 6) (S : Matrix (Fin s.n) (Fin 8) ℤ),
    Sectors.Connected (Sectors.candF k) ∧ Sectors.InvolutiveGlue (Sectors.cand k) ∧
    Sᵀ * s.A * S = sectorGram k

/-- The sectors are forced to be `D₄`; their glue classes then carry `8` minimal vectors each
(`Channels.minimal_class_card`), giving `N = 32`. -/
theorem sectors_are_d4 {s : Substrate} (h : SectorPostulates s) :
    ∃ S : Matrix (Fin s.n) (Fin 8) ℤ, Sᵀ * s.A * S = Channels.d4d4 := by
  obtain ⟨k, S, hc, hi, hS⟩ := h
  have hk := (Sectors.sector_selection k).mp ⟨hc, hi⟩
  subst hk
  refine ⟨S, hS.trans ?_⟩
  decide

theorem e8_sectors : SectorPostulates e8 :=
  ⟨1, Channels.sectorBasis, (Sectors.sector_selection 1).mpr rfl |>.1,
    (Sectors.sector_selection 1).mpr rfl |>.2, by
      have : sectorGram 1 = Channels.d4d4 := by decide
      rw [this]; exact Channels.e8_two_d4_sectors⟩

/-- Gram matrix of the plane `ℤu + ℤv`. -/
def planeGram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![u ⬝ᵥ (A *ᵥ u), u ⬝ᵥ (A *ᵥ v); u ⬝ᵥ (A *ᵥ v), v ⬝ᵥ (A *ᵥ v)]

/-- The clock postulates, with `Δ` the clock period.

* **Closure:** the clock's period lattice is a nondegenerate plane `ℤu + ℤv` of the substrate;
  its states are the plane's discriminant group `ℤ²/Gℤ²`, and one tick visits each state once,
  so `Δ` is the number of states. (`DiscriminantGroup.card_discriminant_group` gives
  `Δ = |det G| = |D|`, `D = B(u,v)² − Q(u)Q(v)`.)
* **Map:** the clock geometry is determined by its data: one torus class (class number one).
* **Causality:** one cycle serializes the `N = Channels.channelTotal` channel labels (`= 32`,
  `Channels.channel_total`) as active slots, each followed by an idle run `g i`, with
  `Δ = N + Σ g i`. Runs are uniformly bounded (Finiteness), and the schedule is
  reconstructable from gap-only local observations (no external clock or run-length counter):
  `Sectors.obs` is injective on the admissible class. -/
structure ClockPostulates (s : Substrate) (Δ : ℕ) : Prop where
  plane : ∃ u v : Fin s.n → ℤ, (planeGram s.A u v).det ≠ 0 ∧
    Δ = Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.toLin' (planeGram s.A u v))) ∧
    Clock.UniqueClock ((u ⬝ᵥ (s.A *ᵥ v)) ^ 2 - (u ⬝ᵥ (s.A *ᵥ u)) * (v ⬝ᵥ (s.A *ᵥ v)))
  schedule : ∃ (k : ℕ) (g : Fin Channels.channelTotal → ℕ), (∀ i, g i ≤ k) ∧
    Set.InjOn Sectors.obs {g : Fin Channels.channelTotal → ℕ | ∀ i, g i ≤ k} ∧
    Δ = Sectors.period g

/-- Causality bounds the period: `N ≤ Δ ≤ 2N`. -/
theorem period_window {Δ : ℕ} (h : ∃ (k : ℕ) (g : Fin Channels.channelTotal → ℕ), (∀ i, g i ≤ k) ∧
    Set.InjOn Sectors.obs {g : Fin Channels.channelTotal → ℕ | ∀ i, g i ≤ k} ∧
    Δ = Sectors.period g) : 32 ≤ Δ ∧ Δ ≤ 64 := by
  obtain ⟨k, g, hk, hinj, rfl⟩ := h
  have hN : 0 < Channels.channelTotal := by rw [Channels.channel_total]; norm_num
  have hk1 := (Sectors.obs_injOn_iff hN k).mp hinj
  have h2 := Sectors.period_le_two_mul g fun i => (hk i).trans hk1
  have h1 : Channels.channelTotal ≤ Sectors.period g := by unfold Sectors.period; omega
  have e := Channels.channel_total
  omega

/-- **Main theorem.** The vacuum postulates force the `E₈` substrate, the clock period
`Δ = 43`, and the stated bounds on the six-term index. -/
theorem vacuum_selects {s : Substrate} {Δ : ℕ} (h : Geometric s) (hmin : Economical s)
    (hsec : SectorPostulates s) (hc : ClockPostulates s Δ) :
    ClaimBoundary.IsE8 s.A ∧ (∃ S : Matrix (Fin s.n) (Fin 8) ℤ, Sᵀ * s.A * S = Channels.d4d4) ∧
      Δ = 43 ∧
      (137.035999212381397211 : ℝ) < impedance { baseline with period := Δ } ∧
      impedance { baseline with period := Δ } < (137.035999212381397213 : ℝ) := by
  obtain ⟨u, v, hdet, hcard, hU⟩ := hc.plane
  rw [DiscriminantGroup.card_discriminant_group _ hdet] at hcard
  have hD : (u ⬝ᵥ (s.A *ᵥ v)) ^ 2 - (u ⬝ᵥ (s.A *ᵥ u)) * (v ⬝ᵥ (s.A *ᵥ v)) < 0 := by
    obtain ⟨⟨f, hf, hfd⟩, _⟩ := hU
    rw [← hfd]; exact hf.2
  have hdetv : (planeGram s.A u v).det =
      (u ⬝ᵥ (s.A *ᵥ u)) * (v ⬝ᵥ (s.A *ᵥ v)) - (u ⬝ᵥ (s.A *ᵥ v)) ^ 2 := by
    simp [planeGram, Matrix.det_fin_two]; ring
  have hΔ : (Δ : ℤ) = (u ⬝ᵥ (s.A *ᵥ u)) * (v ⬝ᵥ (s.A *ᵥ v)) - (u ⬝ᵥ (s.A *ᵥ v)) ^ 2 := by
    rw [hcard, ← hdetv, Int.natCast_natAbs, abs_of_pos (by rw [hdetv]; linarith)]
  have hw := period_window hc.schedule
  have hΔ' : (Δ : ℤ) = -((u ⬝ᵥ (s.A *ᵥ v)) ^ 2 - (u ⬝ᵥ (s.A *ᵥ u)) * (v ⬝ᵥ (s.A *ᵥ v))) := by
    rw [hΔ]; ring
  have hD := (Clock.clock_unique_iff _ (by omega) (by omega)).mp hU
  have h43 : Δ = 43 := by omega
  subst h43
  exact ⟨geometric_selects_e8 h hmin, sectors_are_d4 hsec, rfl, geometricIndex_bounds⟩
/-- `E₈` with the 43-cycle satisfies the clock postulates. -/
lemma first_eleven (m : ℕ) (hm : 11 ≤ m) :
    ∑ i : Fin m, (if (i : ℕ) < 11 then 1 else 0) = 11 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ite_eq_right (by omega), add_zero]

theorem e8_clock : ClockPostulates e8 43 := by
  obtain ⟨h1, h2, h3⟩ := ClockPlane.e8_plane_gram
  have hg : planeGram e8.A ClockPlane.cu ClockPlane.cv = !![2, 1; 1, 22] := by
    unfold planeGram; erw [h1, h2, h3]
  have hN : 11 ≤ Channels.channelTotal := by rw [Channels.channel_total]; norm_num
  refine ⟨⟨ClockPlane.cu, ClockPlane.cv, by rw [hg]; simp [Matrix.det_fin_two], ?_, ?_⟩,
    ⟨1, fun i => if (i : ℕ) < 11 then 1 else 0, fun i => by dsimp only; split_ifs <;> omega,
      (Sectors.obs_injOn_iff (by omega) 1).mpr le_rfl, ?_⟩⟩
  · rw [hg, DiscriminantGroup.card_discriminant_group _ (by simp [Matrix.det_fin_two])]
    simp [Matrix.det_fin_two]
  · dsimp only [e8]
    erw [h1, h2, h3]
    exact (Clock.clock_unique_iff _ (by norm_num) (by norm_num)).mpr (by norm_num)
  · unfold Sectors.period
    rw [first_eleven _ hN, Channels.channel_total]

/-- All postulates together are consistent. -/
theorem postulates_consistent :
    ∃ s Δ, Geometric s ∧ Economical s ∧ SectorPostulates s ∧ ClockPostulates s Δ :=
  ⟨e8, 43, e8_geometric, e8_economical, e8_sectors, e8_clock⟩

end E8Substrate.Vacuum
