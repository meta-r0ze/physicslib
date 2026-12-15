import ParticleTransfer.TransferGraph
import ParticleTransfer.GenerationWeak
import E8Constants.CarrierActions
import PersistenceMechanics.RouteCount
import PersistenceMechanics.EventCount

/-!
# The label changes of one charged-current event

A charged-current event changes the protocol (for example up into down). It acts on one wall, the
reference's (`E8Action.WallChiralCurrent`, `E8Constants.CarrierActions.weak_chiral`), so it can also
change the label state: on one wall every label change is one single-wall carrier plus one glue move,
and the changes form a directed 3-cycle (`ParticleAction.Transfer.GenerationCurrent`). On the reference's wall
(`false`, the wall of the reference background) the change `g → g − 1` uses a carrier of class
`g + 1` (`ParticleAction.Transfer.GenerationCurrent.shift_false_then_glue`).

`J κ` is the label-change matrix of one event (rows: label after, columns: label before), with
amplitude `1` for no change and `κ c` for the change that uses a carrier of class `c`.

* `entry_of_class`: the change through class `c` takes label `c − 1` to `c + 1`, with amplitude `κ c`;
  these are the three transfers of `TransferGraph` (`ends c = (c + 1, c − 1)`).
* `reverse_zero`: one event does not make the reverse change; that is the conjugate event (`Jᴴ`).
* `weak_carrier_entry`: the change through the reference's class `0` (labels `2 → 1`) uses the weak
  carrier itself (`ParticleTransfer.GenerationWeak.weak_carrier_is_vector`, `weak_edge_false`), and it is
  the in-cycle transfer (`ParticleAction.NodeBoundary.inCycle_iff`).
* `node_entries`: the changes through classes `1` and `2` (`0 → 2` and `1 → 0`) need a spinor carrier
  (`ParticleTransfer.GenerationWeak.heavy_edges_spinor`), which only the reference node supplies (`TransferGraph`).

**The actual weak refresh.** `E8Constants.CarrierActions.weak` acts on packets `V ⊕ V`, both copies
vector-class carriers (`V = Carrier 0`): it reverses the sign of every carrier in the reference's
sector (`refresh_moves_reference`) and fixes the other sector (`refresh_fixes_other`). It moves no
spinor carrier, so the entries through classes `1` and `2` need the node. It does not supply the
in-cycle entry either: a sign flip is a trivial-class glue move and keeps the label
(`ParticleAction.Transfer.RefreshLabel.refresh_keeps_label`); it exchanges doublet partners, the protocol change.
Whether an event makes the class-`0` change at all is ParticleTransfer TODO (native event admission). `J κ` keeps `κ 0` as a
free entry.

**Completion to a unitary transfer.** One event makes only the forward changes; the reverse entries
come from the conjugate event. `A κ = N κ − (N κ)ᴴ`, with `N κ = J κ − 1` the off-diagonal part, is
skew-Hermitian (`A_skew`), carries `κ c` forward and `−κ̄ c` in reverse (`forward_entry`,
`reverse_entry`), and `1 + A κ` is unitary up to second order: `(1 + A)ᴴ(1 + A) = 1 + AᴴA`
(`first_order_unitary`). The all-order completion is the ordered product (`CKM.ckm_eq_product`,
`CKM.ckm_product_unitary`); forward composition fixes class `0` before class `2`.

**What unitarity fixes at second order.** For any second-order term `B`, unitarity needs
`Bᴴ + B = A²` (`second_order_unitary`): the Hermitian part of `B` is `A²/2`, forced; the
skew-Hermitian part is free. Every completion that is a power series in `A` alone (exponential,
Cayley, polar) has `B = A²/2`; they first differ at third order (coefficient of `A³`: `1/6`, `1/4`,
`1/2`). So "exponential or Cayley" does not matter at second order. What does matter is the free
skew part, which is the order of the changes inside the event: `corner_split` shows that the
two-step product `κ̄₀ κ̄₂` is carried exactly once by the class-`1` entry (`2 ← 0`) and the conjugate
of its reverse (`0 ← 2`) together, with a split `w, 1 − w̄` that unitarity does not fix. The
exponential of `A` (all three changes at once) gives `w = ½`; the ordered product with the class-`0`
change (the refresh's own) before the class-`2` change gives `w = 0`; the reverse order gives
`w = 1`.

**Forward composition (premise ParticleConstants).** One event makes only forward changes (`reverse_zero`).
Premise ParticleConstants: the second-order term of one event is two successive forward changes of that event,
`N²`, with only the Hermitian depletion `½(N Nᴴ + Nᴴ N)` added; no route uses two reverse changes.
ParticleConstants is a unitary completion (`forward_completion`). The two forward steps `2 → 1 → 0` land on
`0 ← 2` with `κ₂ κ₀` (`forward_two_step`), and the class-`1` entry `2 ← 0` gets nothing
(`forward_corner`): ParticleConstants is `w = 0`. Any power series in `A` (exponential, Cayley) uses
reverse-reverse routes (`Nᴴ²/2` in `A²/2`), so it is not ParticleConstants. ParticleConstants follows from Toll's count
(`counted_event_corner`): a backward change is a change of the conjugate event, a separate counted
transition (`reverse_zero`; `PersistenceMechanics.RouteCount.eventCount`), so a route inside one
counted event has none (`one_event_iff`) and the only second-order route is `N * N`
(`one_event_second_order`); the conjugate event's amplitude enters only as the depletion unitarity
forces. Premise (cited, PM-1 Toll, `PersistenceMechanics.EventCount`): every transition is one
counted event. The data select it given the PM
amplitudes (`κ₀ = π/14`, `κ₂ = |V_cb|`, `κ₁ = s₁₃`, `Φ = 68.2°`): `w = 0` gives `|V_ub| = 0.00361`,
`|V_td| = 0.00861` (data `0.00382(20)`, `0.00860(20)`); the exponential `w = ½` gives `0.0047` for
both (`+4σ`, `−19σ`); `w = 1` swaps the two. So the data agree with the count.

**The cycle phase.** Rephasing the label states leaves only the product of the three changes round
the cycle, `κ₀κ₁κ₂` (`cycle_invariant`); its argument `Φ` is the holonomy of the directed 3-cycle,
the only place a phase of `J` can sit. Under ParticleConstants the class-`1` entry is `κ₁` and its reverse has size
`|κ₁ − conj(κ₀κ₂)|`, with `|·|² = |κ₁|² + |κ₀κ₂|² − 2|κ₀κ₁κ₂| cos Φ` (`fc_corner`). So under ParticleConstants a flat
holonomy (`Φ = 0` or `π`) makes the three sizes collinear.

**The reverse jump is a removal.** On entry `0 ← 2` the forward two-step (a class-`0` change, then
a class-`2` change) and the conjugate event's reverse jump (class `1`) meet. Every net carrier
displacement of the two-step is class `1` (`two_step_class`). Half of them (`32` of `64`,
`two_step_minimal_card`) are minimal, and these are exactly the class-`1` carriers, each reached
`4` times (`jump_in_two_step`, `reverse_jump_in_two_step`). The other half are not single carriers
(`two_step_not_all_jumps`). So the reverse jump's transitions are a strict subset of the two-step's.
A minimal class-`1` change from `2` to `0` is the conjugate event's (`reverse_zero`), so the event
does not keep those routes: Toll books them as removed from its baseline, and removal subtracts
(`PersistenceMechanics.EventCount.removal_subtracts_weight`). With the readout weights
`|κ₀κ₂|²` for the baseline and `|κ₁|²` for the removed part, the net weight is
`|V_td|² = |κ₀κ₂|² − |κ₁|²` (`removal_corner`), so `Re(κ₀κ₁κ₂) = |κ₁|²`
(`removal_booking_iff`): `cos Φ = |κ₁|/|κ₀κ₂|`, the α = 90° triangle. Counting the conjugate as an
added event instead gives `Re = 0`, `γ = 90°` (excluded by data). The conjugate event still pays
its own toll (`RouteCount.eventCount`); the toll ledger and the transferred-weight ledger are
separate. The weights (the hypotheses `hB`, `hA` of `removal_corner`) are the sector readout
already used for every modulus, not a new reading: a colour event's probability is its route
amplitude squared (`ConductionRule.readout`, `passages`; `HadronSubstrate.EventPassages.event_probability`),
the two-step's route amplitude is `κ₂κ₀` (`forward_two_step`), and Toll's expected counts add over
transitions (`PersistenceMechanics.EventCount.expected_count_linear`). The sign of `Φ` is the CP-orientation readout, not fixed here.
`CKM.δ` is this corner.

Routes ruled out before the removal corner (2026-12-10): a supplied `arctan(σ/χ)` (a guess);
in-wall hops (`E8Transfer.WallHopPhase.quarter_turns_cancel`); counting the conjugate as an added
event, wall orthogonality, or `V_us V_cb ⟂ V_ub` (all γ = 90°); carrier translations and the
service schedule (`tools/cycle_carrier_phase.py`, `ParticleAction.MaximinRefresh`); an aperture
`χ + iσ` (|V_cb| `+4.7%`); a reactive boundary `2Z + iπ` (`0.66°`); opposite-chirality legs
(real); node-hop operators, loop flux and a period 21 (`NodeHopPhase`); covering holonomy (a sign).

The amplitudes `κ c` are path conductances read by the sector readout (`ConductionRule.readout`:
amplitude `G` for a coloured record, probability `G` for a lepton; the count of records an event
moves, `HadronSubstrate.EventPassages`): `ConductionRule` gives the in-cycle one, `TransferAmplitude` the other-wall node one; the reference-wall node one is open. So
there are two matrices, `J` for carriers off the axis and for carriers on it. If the persisting states
are the label states, the observed matrix is `J` (normalized, with the dressing); otherwise it is
`U_uᴴ J U_d`, with `U` the persistence rotation of each protocol (E8Action's wire; protocols from
ParticleAction).
-/

namespace ParticleTransfer.EventTransfer

/-- **The label-change matrix of one event** on the reference's wall. -/
def J {R : Type*} [One R] [Zero R] (κ : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, κ 2, 0], ![0, 1, κ 0], ![κ 1, 0, 1]]

variable {R : Type*} [One R] [Zero R] (κ : Fin 3 → R)

/-- **The change through class `c` takes label `c − 1` to `c + 1`, amplitude `κ c`.** -/
theorem entry_of_class (c : Fin 3) : J κ (c + 1) (c - 1) = κ c := by
  fin_cases c <;> rfl

/-- **The three changes are the three transfers of `TransferGraph`.** -/
theorem entry_is_transfer (c : Fin 3) :
    J κ (TransferGraph.ends c).1 (TransferGraph.ends c).2 = κ c := entry_of_class κ c

/-- **One event makes no reverse change.** -/
theorem reverse_zero (c : Fin 3) : J κ (c - 1) (c + 1) = 0 := by
  fin_cases c <;> rfl

/-- **No change keeps amplitude `1`.** -/
theorem diag_one (g : Fin 3) : J κ g g = 1 := by
  fin_cases g <;> rfl

/-- **The weak carrier's own change:** through class `0`, labels `2 → 1`, in the cycle. -/
theorem weak_carrier_entry :
    J κ 1 2 = κ 0 ∧ (ParticleAction.NodeBoundary.InCycle 0) ∧ ((2 : Fin 3) - 1 = 1) := by
  exact ⟨rfl, (ParticleAction.NodeBoundary.inCycle_iff 0).2 rfl, by decide⟩

/-- **The node changes:** through classes `1` (`0 → 2`) and `2` (`1 → 0`), out of the cycle. -/
theorem node_entries :
    J κ 2 0 = κ 1 ∧ J κ 0 1 = κ 2 ∧ ¬ ParticleAction.NodeBoundary.InCycle 1 ∧ ¬ ParticleAction.NodeBoundary.InCycle 2 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [ParticleAction.NodeBoundary.inCycle_iff]; decide
  · rw [ParticleAction.NodeBoundary.inCycle_iff]; decide

/-! ## The actual weak refresh -/

open E8Constants.CarrierActions E8Constants.CarrierRepresentation in
/-- **The refresh fixes the other sector.** -/
theorem refresh_fixes_other (v : V) : weak (Sum.inr v) = Sum.inr v := rfl

open E8Constants.CarrierActions E8Constants.CarrierRepresentation in
/-- **The refresh moves every carrier of the reference's sector**, by its sign. -/
theorem refresh_moves_reference : ∀ v : V, weak (Sum.inl v) ≠ Sum.inl v := by
  decide +kernel

/-! ## Completion to a unitary transfer -/

open Matrix

/-- Off-diagonal part of `J`. -/
def N (κ : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := J κ - 1

/-- Forward changes minus their conjugates. -/
def A (κ : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := N κ - (N κ)ᴴ

/-- **`A` is skew-Hermitian.** -/
theorem A_skew (κ : Fin 3 → ℂ) : (A κ)ᴴ = -A κ := by
  unfold A
  rw [conjTranspose_sub, conjTranspose_conjTranspose]
  abel

/-- **Forward entry: `κ c`.** -/
theorem forward_entry (κ : Fin 3 → ℂ) (c : Fin 3) : A κ (c + 1) (c - 1) = κ c := by
  have h : c + 1 ≠ c - 1 := by fin_cases c <;> decide
  simp only [A, N, Matrix.sub_apply, Matrix.conjTranspose_apply, entry_of_class, reverse_zero,
    Matrix.one_apply_ne h, Matrix.one_apply_ne h.symm, sub_zero, star_zero]

/-- **Reverse entry: `−κ̄ c`.** -/
theorem reverse_entry (κ : Fin 3 → ℂ) (c : Fin 3) : A κ (c - 1) (c + 1) = -star (κ c) := by
  have h : c + 1 ≠ c - 1 := by fin_cases c <;> decide
  simp only [A, N, Matrix.sub_apply, Matrix.conjTranspose_apply, entry_of_class, reverse_zero,
    Matrix.one_apply_ne h, Matrix.one_apply_ne h.symm, sub_zero, zero_sub]

/-- **`1 + A` is unitary up to second order.** -/
theorem first_order_unitary (κ : Fin 3 → ℂ) :
    (1 + A κ)ᴴ * (1 + A κ) = 1 + (A κ)ᴴ * A κ := by
  rw [conjTranspose_add, conjTranspose_one, A_skew]
  noncomm_ring

/-! ## What unitarity fixes at second order -/

/-- **Unitarity order by order.** For any second-order term `B`, `(1 + A + B)ᴴ(1 + A + B)` is `1`,
plus the second-order part `Bᴴ + B − A²`, plus the third-order part `BᴴA − AB`, plus `BᴴB`. So a
unitary completion must have `Bᴴ + B = A²`: the Hermitian part of `B` is forced to `A²/2`; the
skew-Hermitian part is free. -/
theorem second_order_unitary (κ : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    (1 + A κ + B)ᴴ * (1 + A κ + B) =
      1 + (Bᴴ + B - A κ * A κ) + (Bᴴ * A κ - A κ * B) + Bᴴ * B := by
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_one, A_skew]
  noncomm_ring

theorem A_diag (κ : Fin 3 → ℂ) (g : Fin 3) : A κ g g = 0 := by
  simp only [A, N, Matrix.sub_apply, Matrix.conjTranspose_apply, diag_one, Matrix.one_apply_eq,
    sub_self, star_zero]

theorem A_21 (κ : Fin 3 → ℂ) : A κ 2 1 = -star (κ 0) := reverse_entry κ 0
theorem A_10 (κ : Fin 3 → ℂ) : A κ 1 0 = -star (κ 2) := reverse_entry κ 2
theorem A_20 (κ : Fin 3 → ℂ) : A κ 2 0 = κ 1 := forward_entry κ 1

/-- **The two-step amplitude is shared between a node crossing and its reverse.** Any unitary
completion `1 + A + B + …` has `B₂₀ + conj B₀₂ = κ̄₀ κ̄₂`: the two-step route `0 → 1 → 2` (both changes
reversed) and its conjugate `2 → 1 → 0` together carry the product of the other two amplitudes
exactly once. How it splits between the class-`1` entry (`2 ← 0`) and its reverse (`0 ← 2`) is the
free skew-Hermitian part: the exponential of `A` splits it `½, ½`; an ordered product of the
single-class changes puts all of it on one side. -/
theorem corner_split (κ : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : Bᴴ + B = A κ * A κ) : B 2 0 + star (B 0 2) = star (κ 0) * star (κ 2) := by
  have h := congrFun (congrFun hB 2) 0
  rw [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three,
    A_diag, A_diag, A_21, A_10] at h
  linear_combination h

/-! ## Forward composition: the second-order term of one event -/

theorem N_diag (κ : Fin 3 → ℂ) (g : Fin 3) : N κ g g = 0 := by
  simp only [N, Matrix.sub_apply, diag_one, Matrix.one_apply_eq, sub_self]

theorem N_10 (κ : Fin 3 → ℂ) : N κ 1 0 = 0 := by
  simp only [N, Matrix.sub_apply, Matrix.one_apply_ne (show (1 : Fin 3) ≠ 0 by decide), sub_zero]
  exact reverse_zero κ 2

theorem N_21 (κ : Fin 3 → ℂ) : N κ 2 1 = 0 := by
  simp only [N, Matrix.sub_apply, Matrix.one_apply_ne (show (2 : Fin 3) ≠ 1 by decide), sub_zero]
  exact reverse_zero κ 0

theorem N_01 (κ : Fin 3 → ℂ) : N κ 0 1 = κ 2 := by
  simp only [N, Matrix.sub_apply, Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide), sub_zero]
  exact entry_of_class κ 2

theorem N_12 (κ : Fin 3 → ℂ) : N κ 1 2 = κ 0 := by
  simp only [N, Matrix.sub_apply, Matrix.one_apply_ne (show (1 : Fin 3) ≠ 2 by decide), sub_zero]
  exact entry_of_class κ 0

/-- **Forward composition is a unitary completion.** Take as second-order term two successive
forward changes of the same event, `N²`, minus a Hermitian depletion `D` with
`D + D = N Nᴴ + Nᴴ N` (so `D = ½(N Nᴴ + Nᴴ N)`). Then `Bᴴ + B = A²`: unitary at second order. -/
theorem forward_completion (κ : Fin 3 → ℂ) (D : Matrix (Fin 3) (Fin 3) ℂ) (hD : Dᴴ = D)
    (hD2 : D + D = N κ * (N κ)ᴴ + (N κ)ᴴ * N κ) :
    (N κ * N κ - D)ᴴ + (N κ * N κ - D) = A κ * A κ := by
  rw [conjTranspose_sub, conjTranspose_mul, hD]
  have e : (N κ)ᴴ * (N κ)ᴴ - D + (N κ * N κ - D) = (N κ)ᴴ * (N κ)ᴴ + N κ * N κ - (D + D) := by
    abel
  rw [e, hD2]
  unfold A
  noncomm_ring

/-- **The two forward steps `2 → 1 → 0` land on the entry `0 ← 2`**, with amplitude `κ₂ κ₀`. -/
theorem forward_two_step (κ : Fin 3 → ℂ) : (N κ * N κ) 0 2 = κ 2 * κ 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, N_diag, N_01, N_12, zero_mul, mul_zero, zero_add,
    add_zero]

/-- **Under forward composition the class-`1` entry `2 ← 0` has no second-order term** (`w = 0` in
`corner_split`): no two forward changes go from `0` to `2`, and the depletion has no `2 ← 0` entry. -/
theorem forward_corner (κ : Fin 3 → ℂ) (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD2 : D + D = N κ * (N κ)ᴴ + (N κ)ᴴ * N κ) : (N κ * N κ - D) 2 0 = 0 := by
  have h := congrFun (congrFun hD2 2) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    N_diag, N_10, N_21, star_zero, mul_zero, zero_mul, add_zero] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, N_diag, N_10, N_21, mul_zero,
    zero_mul, add_zero]
  linear_combination (-(1 : ℂ) / 2) * h

/-- **Forward composition from Toll's count.** Any second-order route inside one counted event
(no conjugate-event step) is `N * N`, so with the forced depletion its class-`1` entry `2 ← 0` is
zero: `w = 0`. -/
theorem counted_event_corner (κ : Fin 3 → ℂ) (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD2 : D + D = N κ * (N κ)ᴴ + (N κ)ᴴ * N κ) (r : PersistenceMechanics.RouteCount.Route)
    (hl : r.length = 2) (h1 : PersistenceMechanics.RouteCount.eventCount r = 1) :
    (PersistenceMechanics.RouteCount.routeOp (N κ) (N κ)ᴴ r - D) 2 0 = 0 := by
  rw [PersistenceMechanics.RouteCount.one_event_second_order _ _ r hl h1]
  exact forward_corner κ D hD2

/-! ## The cycle phase -/

/-- **The cycle product is the one rephasing invariant.** Rephasing the label states by phases `u g`
(`u g · ū g = 1`) changes the change through class `c` (label `c − 1` to `c + 1`) to
`u (c + 1) κ c ū (c − 1)`. The product of the three changes round the cycle is unchanged. -/
theorem cycle_invariant (κ u : Fin 3 → ℂ) (hu : ∀ g, u g * star (u g) = 1) :
    (u 1 * κ 0 * star (u 2)) * (u 2 * κ 1 * star (u 0)) * (u 0 * κ 2 * star (u 1)) =
      κ 0 * κ 1 * κ 2 := by
  linear_combination (κ 0 * κ 1 * κ 2 * (u 1 * star (u 1)) * (u 2 * star (u 2))) * hu 0 +
    (κ 0 * κ 1 * κ 2 * (u 2 * star (u 2))) * hu 1 + (κ 0 * κ 1 * κ 2) * hu 2

/-- **Under ParticleConstants the two corners and the cycle phase form a triangle.** Under ParticleConstants the entry `0 ← 2` is
`−κ̄₁ + κ₂κ₀` (`reverse_entry`, `forward_two_step`; the depletion has no `0 ← 2` entry), so its
size is `|κ₁ − conj(κ₀κ₂)|`, and the law of cosines holds with the angle `arg(κ₀κ₁κ₂)`, the cycle
phase. -/
theorem fc_corner (κ : Fin 3 → ℂ) :
    Complex.normSq (κ 1 - star (κ 0 * κ 2)) =
      Complex.normSq (κ 1) + Complex.normSq (κ 0 * κ 2) - 2 * (κ 0 * κ 1 * κ 2).re := by
  rw [Complex.star_def, Complex.normSq_sub, Complex.normSq_conj, Complex.conj_conj,
    show κ 1 * (κ 0 * κ 2) = κ 0 * κ 1 * κ 2 by ring]

/-! ## The reverse jump as a removal -/

/-- **Every two-step net displacement is class `1`.** A class-`0` carrier plus a class-`2` carrier
is in glue class `classLabel 1`, the class of the direct jump. -/
theorem two_step_class :
    ∀ p : E8Action.CarrierEvents.Carrier 0 × E8Action.CarrierEvents.Carrier 2,
      E8Substrate.Channels.glueClass
          (E8Action.CarrierEvents.vector p.1 + E8Action.CarrierEvents.vector p.2) =
        E8Action.CarrierEvents.classLabel 1 := by
  decide +kernel

/-- **Every class-`1` jump is a two-step net displacement.** -/
theorem jump_in_two_step :
    ∀ d : E8Action.CarrierEvents.Carrier 1,
      ∃ p : E8Action.CarrierEvents.Carrier 0 × E8Action.CarrierEvents.Carrier 2,
        E8Action.CarrierEvents.vector p.1 + E8Action.CarrierEvents.vector p.2 =
          E8Action.CarrierEvents.vector d := by
  decide +kernel

/-- **Every reversed class-`1` jump is a two-step net displacement.** -/
theorem reverse_jump_in_two_step :
    ∀ d : E8Action.CarrierEvents.Carrier 1,
      ∃ p : E8Action.CarrierEvents.Carrier 0 × E8Action.CarrierEvents.Carrier 2,
        E8Action.CarrierEvents.vector p.1 + E8Action.CarrierEvents.vector p.2 =
          -E8Action.CarrierEvents.vector d := by
  decide +kernel

/-- **Half the two-step routes are single carriers:** `32` of the `64` net displacements are
minimal. -/
theorem two_step_minimal_card :
    ((Finset.univ : Finset (E8Action.CarrierEvents.Carrier 0 × E8Action.CarrierEvents.Carrier 2)).filter
      fun p => E8Substrate.Channels.norm4
        (E8Action.CarrierEvents.vector p.1 + E8Action.CarrierEvents.vector p.2) = 4).card = 32 := by
  decide +kernel

/-- **The inclusion is strict:** some two-step routes are not a single carrier. -/
theorem two_step_not_all_jumps :
    ∃ p : E8Action.CarrierEvents.Carrier 0 × E8Action.CarrierEvents.Carrier 2,
      E8Substrate.Channels.norm4
        (E8Action.CarrierEvents.vector p.1 + E8Action.CarrierEvents.vector p.2) ≠ 4 := by
  decide +kernel

/-- **The removal booking is the right-angle corner.** Under ParticleConstants the entry `0 ← 2` has size
`|κ₁ − conj(κ₀κ₂)|` (`fc_corner`). Its weight is the two-step's minus the jump's exactly when
`Re(κ₀κ₁κ₂) = |κ₁|²`. -/
theorem removal_booking_iff (κ : Fin 3 → ℂ) :
    Complex.normSq (κ 1 - star (κ 0 * κ 2)) =
        Complex.normSq (κ 0 * κ 2) - Complex.normSq (κ 1) ↔
      (κ 0 * κ 1 * κ 2).re = Complex.normSq (κ 1) := by
  rw [fc_corner]
  constructor <;> intro h <;> linarith

/-- **The corner from Toll's removal.** Transitions carry an additive weight `w`. The two-step's
transitions `B` carry `|κ₀κ₂|²`; the reverse jump's `A ⊆ B` (`jump_in_two_step`) carry `|κ₁|²`;
the entry keeps `B \ A`. Then `Re(κ₀κ₁κ₂) = |κ₁|²`, so `cos Φ = |κ₁|/|κ₀κ₂|`. The two weight
hypotheses are the named readout reading. -/
theorem removal_corner {Ω : Type*} [DecidableEq Ω] (κ : Fin 3 → ℂ) (w : Ω → ℝ)
    (A B : Finset Ω) (hAB : A ⊆ B)
    (hB : ∑ x ∈ B, w x = Complex.normSq (κ 0 * κ 2))
    (hA : ∑ x ∈ A, w x = Complex.normSq (κ 1))
    (hnet : Complex.normSq (κ 1 - star (κ 0 * κ 2)) = ∑ x ∈ B \ A, w x) :
    (κ 0 * κ 1 * κ 2).re = Complex.normSq (κ 1) := by
  rw [PersistenceMechanics.EventCount.removal_subtracts_weight w A B hAB, hB, hA] at hnet
  exact (removal_booking_iff κ).1 hnet

/-- **The removal needs the jump no larger than the two-step.** A booking with
`Re(κ₀κ₁κ₂) = |κ₁|²` forces `|κ₁|² ≤ |κ₀κ₂|²`, the size form of `A ⊆ B`. -/
theorem removal_size (κ : Fin 3 → ℂ) (h : (κ 0 * κ 1 * κ 2).re = Complex.normSq (κ 1)) :
    Complex.normSq (κ 1) ≤ Complex.normSq (κ 0 * κ 2) := by
  have hn := Complex.normSq_nonneg (κ 1 - star (κ 0 * κ 2))
  rw [(removal_booking_iff κ).2 h] at hn
  linarith

/-- The raw directed event with diagonal amplitude one is an isometry
only if all three forward amplitudes vanish. A nontrivial label current
therefore needs its completion before using an isometric wall lift. -/
theorem raw_isometry_iff (κ : Fin 3 → ℂ) :
    (J κ)ᴴ * J κ = 1 ↔ ∀ c, κ c = 0 := by
  constructor
  · intro h c
    have hc := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
      (M (c - 1) (c - 1)).re) h
    fin_cases c <;>
      simpa [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply, ← Complex.normSq_eq_conj_mul_self] using hc
  · intro h
    have hj : J κ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, h]
    simp [hj]

end ParticleTransfer.EventTransfer
