import ParticleConstants.Coefficients
import ParticleConstants.MassHop
/-!
# One template for every fermion row

A row is the record's held provision less the unit, plus pillar terms switched on by facts about
the record. The switches are lattice facts or catalogue facts; the terms are the registry's
coefficients (`Coefficients`).

| Term | Pillar | On when | Value |
| --- | --- | --- | --- |
| held provision less the unit | Capacity | always (unit kept only at tier 0) | `P - 1` |
| reference credit | Rule-1 credit | owned boundary, tier >= 1 | `-chi` |
| Toll legs | Toll | tier >= 1 | `legs a/(1 - a)` (lepton `sigma + chi`, colour `D`) |
| Margin | Margin | tier >= 1 | `margin P` |
| holonomy | Protocol | a closing branch, owned boundary, tier >= 1 | `-pi chi` |
| carried legs | Toll | carried | `Delta a/(1 - a)` |
| return coordination | Protocol | carried | `-saving` (D for tau and b, D - 1 for c) |
| carried suppression | Governor | carried, owned boundary | `-chi sigma Delta` |

Carried legs: a carried branch has not returned, so it is an open hop at the interface and pays
the per-leg bounce series `a/(1 - a)` (`MassInterface.per_leg_series`; the `perLeg` premises,
including "carried load is one event"). With one branch per tick and lifetime `Delta`
(`ParticleAction.MassHop.third_lifetime_is_refresh`), `Delta` branches are open at once: `Delta a/(1 - a)`.
Closing records drop their long branches and pay none.

Charged leptons hold `1`, `1 + sigma Delta`, `1 + sigma Delta + chi Delta^2`
(`Localization.isolated_provisions`). Their switches come from `ParticleAction.MassHop.long_round_trips`
(`lepton_switches`): the reference generation has no long branch, the clock generation has
closing branches, the third generation carries every branch.

* `row_e`, `row_mu`, `row_tau`: the three lepton rows.
* `rowBounds`, `row_bounds`: certified rational enclosures (1e-8 grid), the exports `Values` gives
  `tools/e8p`.
* `colourRow`: a colour record (no owned boundary) holds `D Delta^n` over the payload `eta`, with
  an explicit carried slot. `colour_cone_inside_carried`: at tier 2 the carried hold is
  `sigma Delta^2` and contains the cone (Rule 1), so b's leading term is `sigma Delta^2`, not
  cone plus carried. Colour rows are compared only as ratios (`ReadoutScale`).

This is the canonical row definition and the only source of row values.
-/

noncomputable section
namespace ParticleConstants.RowTemplate
open ParticleAction
open E8Substrate E8Substrate.E8Values SectorCurrency CorrectionsII BoundaryCredits BoundaryClosures

/-- Facts about a record that switch pillar terms on. -/
structure Switches where
  tier : ℕ
  closing : Bool
  carried : Bool
  ownedBoundary : Bool
  /-- Toll legs without the unit: `sigma + chi` for the charged-lepton rows
  (`Localization.leg_probes`), `D` for a colour record (`Localization.colour_leg_probe`). -/
  legs : ℕ
  /-- Protocol saving of the coordinated carried returns: `D` for tau and b
  (`ParticleConstants.MassHop.third_return_coordination`, `third_quark_coordination`), `D - 1 = 3` for c
  (`charm_return_coordination`), `0` for a record that carries nothing. -/
  saving : ℕ

/-- The row: held provision `P` less the unit, plus the switched pillar terms. -/
def row (sw : Switches) (P : ℝ) : ℝ :=
  P - (if 1 ≤ sw.tier then 1 else 0)
  - (if sw.ownedBoundary = true ∧ 1 ≤ sw.tier then (chi : ℝ) else 0)
  + (if 1 ≤ sw.tier then toll sw.legs causalCoupling else 0)
  + (if sw.carried = true then toll Delta causalCoupling else 0)
  + (if 1 ≤ sw.tier then margin P else 0)
  - (if sw.closing = true ∧ sw.ownedBoundary = true ∧ 1 ≤ sw.tier then Real.pi * chi else 0)
  - (sw.saving : ℝ)
  - (if sw.carried = true ∧ sw.ownedBoundary = true then (chi : ℝ) * sigma * Delta else 0)

/-- Charged-lepton held provision by tier (`Localization.isolated_provisions`). -/
def leptonProvision (n : ℕ) : ℝ :=
  1 + (if 1 ≤ n then (sigma : ℝ) * Delta else 0) + (if 2 ≤ n then (chi : ℝ) * Delta ^ 2 else 0)

def eSwitches : Switches := ⟨0, true, false, true, sigma + chi, 0⟩
def muSwitches : Switches := ⟨1, true, false, true, sigma + chi, 0⟩
def tauSwitches : Switches := ⟨2, false, true, true, sigma + chi, D⟩

/-- **The lepton switches are lattice facts.** Placed indices 1, 0, 2 (e, mu, tau): no long
branch; long and closing branches in every packet; every branch long. -/
theorem lepton_switches :
    ((ParticleAction.MassHop.packets 1 (ParticleAction.MassHop.leptonL 1)).all fun p => ParticleAction.MassHop.longBranches 1 p = 0) = true ∧
    ((ParticleAction.MassHop.packets 0 (ParticleAction.MassHop.leptonL 1)).all fun p =>
      decide (0 < ParticleAction.MassHop.longBranches 0 p ∧ ParticleAction.MassHop.longBranches 0 p < 4)) = true ∧
    ((ParticleAction.MassHop.packets 2 (ParticleAction.MassHop.leptonL 1)).all fun p => ParticleAction.MassHop.longBranches 2 p = 4) = true := by
  decide +kernel

/-- The tier-zero provision keeps the unit. By the PM-3 definition
UnitSubsumption.ElectronIsMarginFloor this includes Margin. The
half-site bound in SectorDisturbance.site_envelope is a tolerance.

At minimal provision Coefficients.governor_price_reference is zero.
AutomatonRequirements.corner_offers counts spectral addresses.
SectorPillarsCPG.free_misses compares execution with exchange off,
with no Protocol saving in this row. SectorToll.calibrated_roots
prices conditional transport. The leg switch here is off even though
eSwitches stores a candidate count. RefreshCost.booking_identifies_energy
reads the same phase without a second Map charge. -/
theorem row_e : row eSwitches (leptonProvision 0) = 1 := by
  simp [row, eSwitches, leptonProvision]

theorem row_mu : row muSwitches (leptonProvision 1) =
    (sigma : ℝ) * Delta - chi - Real.pi * chi + toll (sigma + chi) causalCoupling +
      margin (1 + (sigma : ℝ) * Delta) := by
  simp only [row, muSwitches, leptonProvision]
  norm_num
  ring

theorem row_tau : row tauSwitches (leptonProvision 2) =
    (chi : ℝ) * Delta ^ 2 - (sigma : ℝ) * Delta - chi - D + toll (sigma + chi) causalCoupling +
      toll Delta causalCoupling + margin (1 + (sigma : ℝ) * Delta + chi * Delta ^ 2) := by
  simp only [row, tauSwitches, leptonProvision]
  norm_num [chi_eq, sigma_eq, Delta_eq, D_eq]
  ring

/-- A colour record of tier `n` with its carried slot supplied explicitly. -/
def colourRow (n : ℕ) (carried : ℝ) : ℝ := ((D : ℝ) * Delta ^ n + carried) / overhead

/-- With an empty carried slot the colour row is the bare colour cone. -/
theorem colour_cone (n : ℕ) : colourRow n 0 = (D : ℝ) * Delta ^ n / overhead := by
  simp [colourRow]

/-- **The colour cone lies inside b's carried hold (Rule 1).** A tier-2 colour record holds its
carried area in every interaction direction (`ParticleConstants.MassHop.colour_carried_term`). Its D colour axes are
interaction directions (any placement `f`; `sigma = 1 + D`), so the colour cone's
coordinate-event pairs are already among the carried pairs and are not paid twice. The union is
`sigma * Delta^2`: b's leading term. -/
theorem colour_cone_inside_carried (shape : E8Substrate.PersistenceCounts.CausalCones.Shape)
    (f : Fin D → Fin 5) :
    (((Finset.univ : Finset (Fin 5)) ×ˢ Localization.areaCone shape Delta) ∪
        ((Finset.univ.image f) ×ˢ Localization.areaCone shape Delta)).card = sigma * Delta ^ 2 := by
  rw [Finset.union_eq_left.2 (Finset.product_subset_product_left (Finset.subset_univ _)),
    Finset.card_product, Finset.card_univ, Fintype.card_fin, Localization.area_card, sigma_eq]

/-- **The boundary wires are the two time orientations.** The configuration wires split as
`(D - 1) + 2` (`BoundaryCredits.coordinate_split_counts`), the lattice interaction directions as
three spatial lines and two time orientations (`ParticleAction.MassHop.direction`). The position wires are the
spatial lines, so the two boundary wires, where an owned boundary attaches its references, are
`t+` and `t-`: a record with an owned boundary reads its time orientation. The position wires
are the `(D - q)` term of `Derived.configDim` with one time coordinate subtracted
(`BoundaryCredits.configuration_split`): the spacetime coordinates less time, the spatial lines
by definition. The rest follows from the counts. -/
theorem boundary_wires_are_time :
    BoundaryCredits.positionWires.card = (Finset.univ.filter fun d : Fin 5 => 2 ≤ d.val).card ∧
      BoundaryCredits.boundaryWires.card = (Finset.univ.filter fun d : Fin 5 => d.val < 2).card := by
  decide

/-! ## Colour rows (down family)

Switches from the lattice: s (placed index 0) has a closing branch in every packet, b (index 2)
carries every branch (`ParticleAction.MassHop.down_pattern`, `third_quark_coordination`); a colour record owns no
boundary (`BoundaryCredits.colour_requires_nothing`). Provisions: s holds the colour line
`D Delta` (`Localization.colour_row`); b holds `sigma Delta^2` (`colour_cone_inside_carried`).
Colour rows are compared only as ratios (`ReadoutScale`); the payload `eta` cancels. -/

def sSwitches : Switches := ⟨1, true, false, false, D, 0⟩
def bSwitches : Switches := ⟨2, false, true, false, D, D⟩

theorem row_s : row sSwitches ((D : ℝ) * Delta) =
    (D : ℝ) * Delta - 1 + toll D causalCoupling + margin ((D : ℝ) * Delta) := by
  simp only [row, sSwitches]
  norm_num

theorem row_b : row bSwitches ((sigma : ℝ) * Delta ^ 2) =
    (sigma : ℝ) * Delta ^ 2 - 1 - D + toll D causalCoupling + toll Delta causalCoupling +
      margin ((sigma : ℝ) * Delta ^ 2) := by
  simp only [row, bSwitches]
  norm_num
  ring

/-! ## Colour row (up family, c)

c (up, placed index 0, level 2 of the ladder [0, 2, 3]) has two kinds of packet
(`ParticleAction.MassHop.charm_return_profile`): with a closing branch, and without one. It must cover every
packet (tier rule), so it holds both: the colour line `D Delta` where long branches are dropped
(as s), and a carried area `Delta^2` where they are not.
The carried area is held once (`ParticleConstants.MassHop.held_return_counts`): c's closing branch is the forward
time step on the parent clock (`ParticleAction.MassHop.charm_closing_is_time`: direction `t+`, clock reading 0),
which re-establishes one direction every tick; b, whose hops read no direction, has `sigma`.
The colour record's D coordinates are the three spatial lines and its own time
(`RegulationConsequences.colour_configuration_D`), and its time is not the parent clock
(`RegulationConsequences.colour_cadence_not_parent`). So the held direction is not a colour
coordinate: the line and the area share no coordinate-event pair.
So c holds `Delta^2 + D Delta`. Protocol: every c packet saves 3 and leaves one event
(`ParticleConstants.MassHop.charm_return_coordination`), so c's saving is `D - 1 = 3`. -/

def cSwitches : Switches := ⟨2, true, true, false, D, 3⟩

theorem row_c : row cSwitches ((Delta : ℝ) ^ 2 + D * Delta) =
    (Delta : ℝ) ^ 2 + D * Delta - 1 - 3 + toll D causalCoupling + toll Delta causalCoupling +
      margin ((Delta : ℝ) ^ 2 + D * Delta) := by
  simp only [row, cSwitches]
  norm_num
  ring

/-! ## Certified enclosures -/

theorem margin_exact (P : ℝ) : margin P = (1 : ℝ) / (7998 * P) := by
  have hc := margin_constant
  simp only [margin_formula, div_one] at hc
  rw [margin_formula, hc, div_div]

theorem toll_monotone {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (L : ℕ) :
    toll L a ≤ toll L b := by
  have hda : 0 < 1 - a := by linarith
  have hdb : 0 < 1 - b := by linarith
  rw [toll_formula, toll_formula]
  apply (div_le_div_iff₀ hda hdb).2
  nlinarith [mul_nonneg (Nat.cast_nonneg L) (sub_nonneg.2 hab)]

theorem toll_cert (L : ℕ) :
    toll L (0.007297352562 : ℝ) ≤ toll L causalCoupling ∧
      toll L causalCoupling ≤ toll L (0.007297352563 : ℝ) := by
  have ha := E8Constants.CertifiedConstants.alpha_bounds
  exact ⟨toll_monotone (by norm_num) ha.1.le causalCoupling_bounds.2 L,
    toll_monotone causalCoupling_bounds.1.le ha.2.le (by norm_num) L⟩

lemma pi_cert : (3.14159265358979323846 : ℝ) < Real.pi ∧ Real.pi < (3.14159265358979323847 : ℝ) :=
  ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩

inductive LeptonRow | e | mu | tau deriving DecidableEq, Repr

/-- **The placed-index to lepton-row map is a lattice fact.** Placed index 1 (key `(1,0)`) has no
long branch (e), index 0 has long and closing branches (mu), index 2 has only long branches (tau)
(`lepton_switches`, `ParticleAction.MassHop.ladder_order`, `ParticleAction.MassHop.ladder_keys`). -/
def leptonRowOf : Fin 3 → LeptonRow := ![.mu, .e, .tau]

/-- The lepton row values. -/
def leptonRowValue : LeptonRow → ℝ
  | .e => row eSwitches (leptonProvision 0)
  | .mu => row muSwitches (leptonProvision 1)
  | .tau => row tauSwitches (leptonProvision 2)

/-- Certified enclosures, in electron units. -/
def rowBounds : LeptonRow → ℚ × ℚ
  | .e => (1, 1)
  | .mu => (206.76827223, 206.76827224)
  | .tau => (3477.36754979, 3477.36754981)

theorem row_bounds (r : LeptonRow) :
    ((rowBounds r).1 : ℝ) ≤ leptonRowValue r ∧ leptonRowValue r ≤ ((rowBounds r).2 : ℝ) := by
  cases r
  · simp [rowBounds, leptonRowValue, row_e]
  · have ht := toll_cert 7
    have hp := pi_cert
    norm_num [toll_formula] at ht
    simp only [leptonRowValue, rowBounds]
    rw [row_mu]
    norm_num [margin_exact, toll_formula, sigma_eq, chi_eq, Delta_eq] at *
    constructor <;> linarith [ht.1, ht.2, hp.1, hp.2]
  · have ht := toll_cert 7
    have hc := toll_cert 43
    norm_num [toll_formula] at ht hc
    simp only [leptonRowValue, rowBounds]
    rw [row_tau]
    norm_num [margin_exact, toll_formula, sigma_eq, chi_eq, Delta_eq, D_eq] at *
    constructor <;> linarith [ht.1, ht.2, hc.1, hc.2]

/-- The muon row (canonical muon mass, electron units). -/
def muon : ℝ := leptonRowValue .mu
/-- The tau row (canonical tau mass, electron units). -/
def tau : ℝ := leptonRowValue .tau

theorem muon_value : (206.7682722 : ℝ) < muon ∧ muon < 206.7682723 := by
  have h := row_bounds .mu
  norm_num [rowBounds] at h
  exact ⟨by unfold muon; linarith [h.1], by unfold muon; linarith [h.2]⟩

theorem tau_value : (3477.36 : ℝ) < tau ∧ tau < 3477.37 := by
  have h := row_bounds .tau
  norm_num [rowBounds] at h
  exact ⟨by unfold tau; linarith [h.1], by unfold tau; linarith [h.2]⟩

/-- **b over s.** The down-family ratio at one scale: 54.028 (data: mb/ms = 53.93(12),
FNAL/MILC/TUMQCD 2018). -/
theorem b_over_s :
    (54.027 : ℝ) * row sSwitches ((D : ℝ) * Delta) < row bSwitches ((sigma : ℝ) * Delta ^ 2) ∧
      row bSwitches ((sigma : ℝ) * Delta ^ 2) < 54.029 * row sSwitches ((D : ℝ) * Delta) := by
  have ht := toll_cert 4
  have hc := toll_cert 43
  norm_num [toll_formula] at ht hc
  rw [row_s, row_b]
  norm_num [margin_exact, toll_formula, sigma_eq, Delta_eq, D_eq] at *
  constructor <;> linarith [ht.1, ht.2, hc.1, hc.2]

/-- **c over s.** 11.7953 (data: mc/ms = 11.766(30) FLAG 2024, 11.784(22) FNAL/MILC/TUMQCD). -/
theorem c_over_s :
    (11.795 : ℝ) * row sSwitches ((D : ℝ) * Delta) < row cSwitches ((Delta : ℝ) ^ 2 + D * Delta) ∧
      row cSwitches ((Delta : ℝ) ^ 2 + D * Delta) < 11.796 * row sSwitches ((D : ℝ) * Delta) := by
  have ht := toll_cert 4
  have hc := toll_cert 43
  norm_num [toll_formula] at ht hc
  rw [row_s, row_c]
  norm_num [margin_exact, toll_formula, Delta_eq, D_eq] at *
  constructor <;> linarith [ht.1, ht.2, hc.1, hc.2]

/-- **b over c.** 4.5804 (data: mb/mc = 4.577(8) FNAL/MILC/TUMQCD, 4.586(12) HPQCD). -/
theorem b_over_c :
    (4.580 : ℝ) * row cSwitches ((Delta : ℝ) ^ 2 + D * Delta) <
        row bSwitches ((sigma : ℝ) * Delta ^ 2) ∧
      row bSwitches ((sigma : ℝ) * Delta ^ 2) <
        4.581 * row cSwitches ((Delta : ℝ) ^ 2 + D * Delta) := by
  have ht := toll_cert 4
  have hc := toll_cert 43
  norm_num [toll_formula] at ht hc
  rw [row_c, row_b]
  norm_num [margin_exact, toll_formula, sigma_eq, Delta_eq, D_eq] at *
  constructor <;> linarith [ht.1, ht.2, hc.1, hc.2]

/-! ## Colour row (up family, u)

u (up, placed index 1, level 0 of the ladder [0, 2, 3]) is a record at rest: rest exists only at
the first generation (`ParticleAction.MassHop.time_steps_first_generation`), and of its two time steps one closes
every branch (`ParticleAction.MassHop.rest_on_time_steps`: long-branch counts 0 and 4), which Economy keeps. At
tier 0 the template keeps the provision whole (no unit removed, no Toll, no Margin), and the colour
provision at tier 0 is the cone `D Delta^0 = D` (`colour_cone`). So u is `D`.

d has the same switches. Its two time steps both close (counts 0 and 0, as the electron's), so it
runs every boundary stream and its hold is the closure of the sphere, `2 pi chi`
(`LightPair.down_runs_every_stream`, `down_streams_close`). The closure contains d's cone and u's
(u runs one of d's streams), and u books its own cone, so d's provision is `2 pi chi - D`: the
largest hold it runs, less what another record books (Rule 1, `SectorMap.shared_once`), as b's
carried hold contains its cone (`colour_cone_inside_carried`). -/

def uSwitches : Switches := ⟨0, true, false, false, D, 0⟩

theorem row_u : row uSwitches (D : ℝ) = D := by
  simp only [row, uSwitches]
  norm_num

/-- d's provision: the closure `2 pi chi` less u's cone `D`. -/
def downProvision : ℝ := 2 * Real.pi * chi - D

def dSwitches : Switches := ⟨0, true, false, false, D, 0⟩

theorem row_d : row dSwitches downProvision = downProvision := by
  simp only [row, dSwitches]
  norm_num

/-- **s over u.** 42.757 (data: ms/mu about 42.9, from FLAG 2024 ms/mud = 27.23(10) and
mu/md = 0.465(24)). -/
theorem s_over_u :
    (42.757 : ℝ) * row uSwitches (D : ℝ) < row sSwitches ((D : ℝ) * Delta) ∧
      row sSwitches ((D : ℝ) * Delta) < 42.758 * row uSwitches (D : ℝ) := by
  have ht := toll_cert 4
  norm_num [toll_formula] at ht
  rw [row_s, row_u]
  norm_num [margin_exact, toll_formula, Delta_eq, D_eq] at *
  constructor <;> linarith [ht.1, ht.2]

/-! ## Colour exports: rows and their scale-free ratios -/

def strangeRow : ℝ := row sSwitches ((D : ℝ) * Delta)
def charmRow : ℝ := row cSwitches ((Delta : ℝ) ^ 2 + D * Delta)
def bottomRow : ℝ := row bSwitches ((sigma : ℝ) * Delta ^ 2)
def upRow : ℝ := row uSwitches (D : ℝ)
def downRow : ℝ := row dSwitches downProvision

theorem strangeRow_pos : 0 < strangeRow := by
  have ht := toll_cert 4
  norm_num [toll_formula] at ht
  unfold strangeRow
  rw [row_s]
  norm_num [margin_exact, toll_formula, Delta_eq, D_eq] at *
  linarith [ht.1]

theorem charmRow_pos : 0 < charmRow := by
  have ht := toll_cert 4
  have hc := toll_cert 43
  norm_num [toll_formula] at ht hc
  unfold charmRow
  rw [row_c]
  norm_num [margin_exact, toll_formula, Delta_eq, D_eq] at *
  linarith [ht.1, hc.1]

/-- mb/ms, mc/ms, mb/mc: the only colour readings that persist (`ReadoutScale`). -/
def bOverS : ℝ := bottomRow / strangeRow
def cOverS : ℝ := charmRow / strangeRow
def bOverC : ℝ := bottomRow / charmRow
def sOverU : ℝ := strangeRow / upRow

theorem bOverS_value : (54.027 : ℝ) < bOverS ∧ bOverS < 54.029 :=
  ⟨(lt_div_iff₀ strangeRow_pos).2 b_over_s.1, (div_lt_iff₀ strangeRow_pos).2 b_over_s.2⟩

theorem cOverS_value : (11.795 : ℝ) < cOverS ∧ cOverS < 11.796 :=
  ⟨(lt_div_iff₀ strangeRow_pos).2 c_over_s.1, (div_lt_iff₀ strangeRow_pos).2 c_over_s.2⟩

theorem bOverC_value : (4.580 : ℝ) < bOverC ∧ bOverC < 4.581 :=
  ⟨(lt_div_iff₀ charmRow_pos).2 b_over_c.1, (div_lt_iff₀ charmRow_pos).2 b_over_c.2⟩

theorem upRow_pos : 0 < upRow := by
  unfold upRow
  rw [row_u, D_eq]
  norm_num

theorem sOverU_value : (42.757 : ℝ) < sOverU ∧ sOverU < 42.758 :=
  ⟨(lt_div_iff₀ upRow_pos).2 s_over_u.1, (div_lt_iff₀ upRow_pos).2 s_over_u.2⟩

end ParticleConstants.RowTemplate
