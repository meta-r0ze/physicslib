import PersistenceMechanics.Execution.Link
import PersistenceMechanics.OperationalBilling
import PersistenceMechanics.CoherentAction

/-! A driven two-port example. The selected gate circulates three bits
and flips one. The parent supplies two units per tick and spends one
on the link. These are example data, not universal PM constants. -/
noncomputable section
namespace PersistenceMechanics.Execution.LinkExample
open PillarNecessity CompositeExecution Classical

def isolated : Model ℝ Exchange := { witness with
  trace := fun t => ⟨1-(t:ℝ),0,1,1⟩
  intake := 0
  intake_nonneg := le_rfl
  reserve_step := by intro t; change 1-((↑(t+1) : ℝ)) = 1-t-1+0; push_cast; ring
  record_step := by intro t; norm_num [witness]
  feedback_initial := by norm_num
  feedback_step := by intro t; norm_num [witness] }

abbrev Port := ℝ × Bool
def part : AdmittedExecution ℝ Exchange where
  Sub := Port
  tick x := (x.1-1,x.2)
  start := (1,false)
  read x := ⟨x.1,0,1,1⟩
  model := isolated
  reads_trace t := by
    have h : (fun x : Port => (x.1-1,x.2))^[t] (1,false) = (1-(t:ℝ),false) := by
      induction t with
      | zero => simp
      | succ t ih => rw [Function.iterate_succ_apply', ih]; simp
    rw [h]
    rfl

theorem fails_alone : ¬ part.Persists := by
  intro h
  have e : (1:ℝ) ≤ 0 := capacity_necessary isolated h
  norm_num at e

def pair : CompositeExecution ℝ Exchange Exchange 2 ℤ where
  part _ := part
  binding := witness.protocol
  interface := ⟨1,by norm_num,3,fun _ => 0,0,2,0,1,1⟩
  whole := { Sub := Bool, start := false, tick := Bool.not,
             read := fun _ => witness.trace 0, model := witness, reads_trace := fun _ => rfl }

def rotate : Equiv.Perm (Port × Bool × Port) where
  toFun x := ((x.1.1+1,!x.2.1),x.2.2.2,(x.2.2.1+1,x.1.2))
  invFun x := ((x.1.1-1,x.2.2.2),!x.1.2,(x.2.2.1-1,x.2.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def link : pair.Link where
  left := 0
  right := 1
  distinct := by decide
  B := Bool
  initial := false
  gate p := if p.exchange = 0 then Equiv.refl _ else rotate

abbrev X := (Fin 2 → Port) × Bool

theorem step (s : X) :
    let t : X := pair.coupledTick link s
    (t.1 0,t.2,t.1 1) = (((s.1 0).1,!s.2),(s.1 1).2,((s.1 1).1,(s.1 0).2)) := by
  have h : witness.protocol.exchange ≠ 0 := by change (1:ℝ)/2 ≠ 0; norm_num
  exact (pair.ports link s).trans (by
    change (if witness.protocol.exchange = 0 then Equiv.refl _ else rotate)
      (((s.1 0).1-1,(s.1 0).2),s.2,((s.1 1).1-1,(s.1 1).2)) = _
    simp [h,rotate])

def orbit (t : ℕ) : X := (pair.coupledTick link)^[t] (pair.coupledStart link)

theorem held (t : ℕ) (i : Fin 2) : ((orbit t).1 i).1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : orbit (t+1) = pair.coupledTick link (orbit t) := Function.iterate_succ_apply' _ _ _
    rw [e]
    fin_cases i
    · exact (congrArg (fun x : Port × Bool × Port => x.1.1) (step (orbit t))).trans ih
    · exact (congrArg (fun x : Port × Bool × Port => x.2.2.1) (step (orbit t))).trans ih

def supply : pair.Service link where
  model _ := witness
  reads i t := by
    change (⟨1,0,1,1⟩ : State ℝ) = ⟨((orbit t).1 i).1,0,1,1⟩
    rw [held]
  sameWork _ := rfl
  sameTest _ := rfl
  sameRadius _ := rfl
  extra _ := zero_le_one

/-- Here the matched incident service is exactly the reserve delivered
to the two ports. This identification is specific to this gate. -/
theorem delivered : supply.draw = ImpedanceMatching.transmitted
    pair.interface.incident pair.interface.source pair.interface.load := by
    change supply.draw = ImpedanceMatching.transmitted 2 1 1
    norm_num [ImpedanceMatching.transmitted,ImpedanceMatching.transmission,
      ImpedanceMatching.reflection]
    unfold Service.draw
    rw [Fin.sum_univ_two]
    change (1:ℝ)-0+(1-0) = 2
    norm_num

theorem funded : pair.Supported link supply := by
  have hd : supply.draw = 2 := by
    rw [delivered]
    change ImpedanceMatching.transmitted 2 1 1 = 2
    norm_num [ImpedanceMatching.transmitted,ImpedanceMatching.transmission,
      ImpedanceMatching.reflection]
  refine ⟨Or.inr ?_,fun _ => witness_persists, witness_persists.2.2,?_,?_,witness_persists⟩
  · change supply.draw ≤ 3
    rw [hd]; norm_num
  · change (1:ℝ) ≤ 3 - supply.draw + ∑ _ : Fin 2, ((1:ℝ)-1)
    simp [hd]
    norm_num
  · change ImpedanceMatching.Admissible 2 0 1 1
    norm_num [ImpedanceMatching.Admissible, ImpedanceMatching.reflected, ImpedanceMatching.reflection]

def parity (s : X) : Bool := ((s.1 0).2 ^^ s.2) ^^ (s.1 1).2

theorem flip (s : X) : parity (pair.coupledTick link s) = !parity s := by
  have h := congrArg (fun x : Port × Bool × Port => (x.1.2 ^^ x.2.1) ^^ x.2.2.2) (step s)
  refine h.trans ?_
  dsimp [parity]
  cases (s.1 0).2 <;> cases s.2 <;> cases (s.1 1).2 <;> rfl

def observed : pair.Observation link where
  coarse := parity
  onto := by
    intro y
    change Bool at y
    exact ⟨(fun _ => (1,false),y),by cases y <;> rfl⟩
  start := rfl
  follows s := (flip s).symm

/-- The register bit occupies either site ±1. Both tolerate every
position error strictly below one. The regulated scalar is the
witness's unit record, independent of the transported bit. -/
def site (b : Bool) : State ℝ := ⟨1,if b then 1 else -1,1,1⟩

def maintenance : pair.Maintenance link where
  read := site
  model := { witness with
    trace := fun t => site (orbit t).2
    reserve_step := by intro t; norm_num [site,witness]
    record_step := by intro t; norm_num [site,witness]
    feedback_initial := by norm_num [site]
    feedback_step := by intro t; norm_num [site,witness] }
  reads _ := rfl
  protocol := rfl
  funded := le_rfl

def certificate : pair.Coupled link where
  observation := observed
  service := supply
  supported := funded
  maintenance := maintenance
  persists := by
    refine ⟨?_,witness_persists.2⟩
    intro t d hd
    have hb : |d| < 1 := by simpa [linkRecord,maintenance,witness] using hd
    obtain ⟨hl,hu⟩ := abs_lt.mp hb
    dsimp [linkRecord,maintenance,Viable,perturb,witness,site]
    split <;> exact ⟨by norm_num,⟨by linarith,by linarith⟩,by norm_num,by norm_num⟩

def mode (s : X) : ℂ := if parity s then -1 else 1

/-- The collective parity is a unit mode. Use the positive half turn
as the representative of the phase modulo a full turn. -/
theorem eigen (s : X) : ‖mode s‖ = 1 ∧
    mode (pair.coupledTick link s) = CoherentAction.phaseWeight Real.pi * mode s := by
  simp only [mode,flip,CoherentAction.phaseWeight,Complex.exp_pi_mul_I]
  cases parity s <;> simp

/-- Two ticks per observed period. Each tick has one intrinsic step
per port and the shared gate (none). Equal unit price is an explicit
choice of currency. Restoring intake is a transfer, not extra work. -/
def bill (p : ℝ) (hp : 0 ≤ p) :
    OperationalBilling.Cycle (Fin 2 × Option (Fin 2)) (Option (Fin 2)) 2 :=
  ⟨Prod.fst,Prod.snd,fun _ => p,fun _ => hp⟩

theorem work (p : ℝ) (hp : 0 ≤ p) (t : Fin 2) : (bill p hp).workAt t = 3*p := by
  simp [OperationalBilling.Cycle.workAt,bill,Fintype.sum_prod_type,
    Fintype.sum_option,Fin.sum_univ_two]
  fin_cases t <;> norm_num <;> ring

/-- Bounded phase debt fixes the uniform conversion. The gate alone
determines the eigenphase, not an absolute currency. -/
theorem price_forced (p : ℝ) (hp : 0 ≤ p) (q : ℕ → Fin 3 → ℝ) (C : ℝ)
    (hs : ∀ n (t : Fin 2), q n t.succ = q n t.castSucc + Real.pi - (bill p hp).workAt t)
    (hl : ∀ n, q (n+1) 0 = q n (Fin.last 2))
    (hb : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ C) : 3*p = Real.pi := by
  have e := (bill p hp).priced_phase (by decide) q hs hl hb
  rw [← (bill p hp).workAt_total] at e
  simp [work] at e
  linarith

theorem realized (t : Fin 2) :
    (bill (Real.pi/3) (by positivity)).workAt t = Real.pi := by
  rw [work]
  apply price_forced _ (by positivity) (fun _ _ => 0) 0
  · intro n i; rw [work]; ring
  · intro; rfl
  · intro; exact ⟨le_rfl,le_rfl⟩

end PersistenceMechanics.Execution.LinkExample
