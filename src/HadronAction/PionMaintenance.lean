import HadronAction.PionLink
import PersistenceMechanics.TickRegistration

/-! ### Which work is visible to the neutral pion link?

The link stores both payload colours between ticks. All results about
landings below concern only that register, never the two moving ports. -/
noncomputable section
namespace HadronAction.PionExecution
open PersistenceMechanics Execution PillarNecessity TickRegistration
open E8Action.Execution MovingRecord
open HadronSubstrate.ChannelShares Matrix

variable (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
  (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)

open HadronAction.MesonInventory

/-- A witness schedule. Any ordering works. Visit its entries on ticks
1 through 9, then hold the last entry to the next refresh. The last
entry is also the initial colour. The nine levels are the entire
quarkAntiquarkColours set, with no extra state for timing. -/
def colourTour (order : Fin 9 ≃ ColourState) (t : ℕ) : ColourState :=
  order (if h : 0 < t % 43 ∧ t % 43 ≤ 9 then ⟨t % 43 - 1,by omega⟩ else 8)

variable (order : Fin 9 ≃ ColourState)

theorem tour_visit (i : Fin 9) : colourTour order (i.val+1) = order i := by
  unfold colourTour
  rw [dite_eq_left (by omega)]
  congr 1
  apply Fin.ext
  simp
  omega

/-- A sequential word needs axes from the previous landing, whereas
colourRefreshWord lists exchanges from a common reference. Their
landing and registration counts agree. -/
def tourWord :=
  (List.finRange 9).map fun i =>
    (colourExchangeAxes (colourTour order i.val) (order i),order i)

theorem link_landings :
    (tourWord order).toFinset.image Prod.snd = E8Action.PairSubRecord.quarkAntiquarkColours ∧
    (registered (colourTour order 0) (tourWord order)).card = 8 := by
  classical
  let f := fun i : Fin 9 => (colourExchangeAxes (colourTour order i.val) (order i),order i)
  have hs : (tourWord order).toFinset = Finset.univ.image f := by
    ext x
    simp [tourWord,f]
  constructor
  · rw [hs,Finset.image_image]
    ext x
    exact ⟨fun _ => Finset.mem_univ _,fun _ =>
      Finset.mem_image.mpr ⟨order.symm x,Finset.mem_univ _,order.apply_symm_apply _⟩⟩
  · unfold registered
    rw [hs,Finset.filter_image,Finset.card_image_of_injective _
      (show Function.Injective f from fun _ _ h => order.injective (congrArg Prod.snd h))]
    change (Finset.univ.filter (fun i : Fin 9 => order i ≠ order 8)).card = 8
    simp only [ne_eq, Equiv.apply_eq_iff_eq]
    decide

/-- The neutral tour and the charged refresh use the very same landing
keys. Counting the union of their keys adds no new colour state.
An electric comparison would need its own operation type. -/
theorem same_colour_keys :
    (tourWord order).toFinset.image Prod.snd =
      (colourRefreshWord (colourTour order 0)).toFinset.image Prod.snd := by
  rw [(link_landings order).1, colourRefreshWord_toFinset, Finset.image_image]
  exact (Finset.image_id (s := (Finset.univ : Finset ColourState))).symm

/-- The held interval contains consecutive identical register states.
Thus reserve flows balance and Map cancels drift at that landing.
These equations specify no count of paid restoration events. -/
theorem link_balance
    (a : (pion0Execution q τ hτ ov hov d hd θ hθ).Maintenance
      (pionLink q τ hτ ov hov d hd θ hθ (colourTour order))) :
    let m := a.model
    m.intake = m.demand ∧
    m.mapGain * ((m.trace 9).record - m.reference) = m.drift := by
  intro m
  have hr (t : ℕ) : m.trace t = a.read (colourTour order t) :=
    (a.reads t).trans (congrArg a.read (congrArg Prod.snd
      (colour_orbit q τ hτ ov hov d hd θ hθ (colourTour order) t)))
  have ht : m.trace (9+1) = m.trace 9 := (hr 10).trans (hr 9).symm
  have h := m.reserve_step 9
  have hm := m.record_step 9
  rw [ht] at h hm
  constructor <;> linarith

/-- A faithful position read for countermodels. The scale is chosen
only to leave a common perturbation window inside the rest model. -/
private def colourRead (x : ColourState) : State ℝ :=
  ⟨0,((order.symm x).val : ℝ)/100,Real.pi,1⟩

/-- Even distinguishing all nine positions on the actual orbit and
holding the clock, perturbation radius, restoration and protocol fixed,
every funded demand is compatible with persistence. This does not impose
an extra law equating the demand to a particular event inventory. -/
theorem link_price_free (p : ℝ) (hp : 0 ≤ p) (hf : p ≤ ov) :
    let c := pion0Execution q τ hτ ov hov d hd θ hθ
    let b := pionLink q τ hτ ov hov d hd θ hθ (colourTour order)
    ∃ a : c.Maintenance b, (c.linkRecord b a).Persists ∧
      a.model.demand = p ∧ a.model.tollFloor = τ ∧
      Function.Injective a.read ∧ a.model.trace = colourRead order ∘ colourTour order := by
  intro c b
  let base := RestExecution.model openPairBinding Real.pi Real.pi_pos
  let m : Model ℝ UnitaryPillars.UnitaryProtocol := { base with
    trace := colourRead order ∘ colourTour order
    demand := p
    demand_nonneg := hp
    intake := p
    intake_nonneg := hp
    reserve_step := by intro t; simp [colourRead]
    record_step := by intro t; simp [base,RestExecution.model,colourRead]
    feedback_initial := by norm_num [colourRead]
    feedback_step := by intro t; simp [base,RestExecution.model,colourRead]
    radius := 1/4
    radius_pos := by norm_num
    tollFloor := τ
    toll_nonneg := hτ.le }
  let a : c.Maintenance b := {
    model := m
    read := colourRead order
    reads := fun t => congrArg (colourRead order) (congrArg Prod.snd
      (colour_orbit q τ hτ ov hov d hd θ hθ (colourTour order) t)).symm
    protocol := rfl
    funded := hf }
  refine ⟨a,⟨?_,?_,openPairBinding_coherent⟩,rfl,rfl,?_,rfl⟩
  · intro t u hu
    have hb : |u| < 1/4 := by simpa [a,m,CompositeExecution.linkRecord] using hu
    obtain ⟨hl,hr⟩ := abs_lt.mp hb
    let i := order.symm (colourTour order t)
    have hi : (i.val : ℝ) < 9 := by exact_mod_cast i.isLt
    have hn : (0:ℝ) ≤ i.val := by positivity
    change 0 ≤ (0:ℝ) ∧ ((i.val : ℝ)/100 + u) ∈ Set.Ioo (-1/2 : ℝ) (1/2) ∧
      |Real.pi - 0| ≤ Real.pi ∧ (1:ℝ) ≤ 1
    exact ⟨le_rfl,⟨by linarith,by linarith⟩,by simp,le_rfl⟩
  · intro dt had T
    obtain ⟨N,hN⟩ := Pillars.toll_excludes_zeno hτ (fun k => (had k).2) T
    exact ⟨N,hN N le_rfl⟩
  · change Function.Injective (colourRead order)
    intro x y h
    have he := congrArg State.position h
    simp [colourRead] at he
    exact order.symm.injective (Fin.ext he)

/-- The canonical (unnormalized) light vector determines its energy.
Thus scaling both of its components scales its energy. -/
private theorem light_identity (p : LightParams) :
    let E := lightEnergy p.ε p.m
    p.m^2 + (E-p.ε)^2 = 2*E*(E-p.ε) := by
  intro E
  have he : E^2 = p.ε^2 + p.m^2 := lightEnergy_sq _ _
  nlinarith

/-- The two initial ports need not have identical parameters. At equal
energy, proportionality at both walls forces equal amplitudes, already
excluded by equal_start_obstruction. No normalization or rotation of
the occupied start is implicit in the inventory. -/
theorem occupied_obstruction (p r : LightParams)
    (he : lightEnergy p.ε p.m = lightEnergy r.ε r.m) :
    ¬ ∀ j : Fin 2, ∃ z : ℂ,
      ![lightMode p.ε p.m j, lightMode r.ε r.m j] = z • openPairBinding.v := by
  intro h
  let k := (lightEnergy 1 unitShare - 1) / unitShare
  have hk (j : Fin 2) :
      lightMode r.ε r.m j = (k : ℂ) * lightMode p.ε p.m j := by
    obtain ⟨z,hz⟩ := h j
    change _ = z • lightMode 1 unitShare at hz
    have a : lightMode p.ε p.m j = z * unitShare := congrFun hz 0
    have b : lightMode r.ε r.m j = z * ((lightEnergy 1 unitShare : ℂ) - 1) := by
      simpa [lightMode] using congrFun hz 1
    rw [a,b]
    unfold k
    push_cast
    have hn := Complex.ofReal_ne_zero.mpr unitShare_ne_zero
    field_simp
  have hm : r.m = k * p.m := by
    exact_mod_cast (show (r.m : ℂ) = (k : ℂ) * p.m from hk 0)
  have hy : lightEnergy r.ε r.m - r.ε = k * (lightEnergy p.ε p.m - p.ε) := by
    exact_mod_cast (show (lightEnergy r.ε r.m : ℂ) - r.ε =
      (k : ℂ) * ((lightEnergy p.ε p.m : ℂ) - p.ε) from hk 1)
  have hn : lightEnergy r.ε r.m - r.ε ≠ 0 := by
    intro e
    have a := light_identity r
    dsimp only at a
    rw [e] at a
    nlinarith [sq_pos_of_ne_zero r.hm]
  have eq : k = 1 := by
    have a := light_identity p
    have b := light_identity r
    dsimp only at a b
    have hz : 2 * lightEnergy r.ε r.m * (lightEnergy r.ε r.m - r.ε) * (k-1) = 0 := by
      rw [hy,← he,hm] at b
      rw [hy,← he]
      linear_combination b - k^2 * a
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (lightEnergy_pos _ _ r.hm).ne') hn))
  obtain ⟨z,hz⟩ := h 0
  rw [hk,eq,Complex.ofReal_one,one_mul] at hz
  apply equal_start_obstruction _ (lightMode_both _ _ p.hm).1 (lightEnergy 1 unitShare)
  rw [hz]
  change recordGenerator 1 unitShare *ᵥ (z • lightMode 1 unitShare) = _
  rw [Matrix.mulVec_smul,light_mode,smul_comm]
  rfl

end HadronAction.PionExecution
