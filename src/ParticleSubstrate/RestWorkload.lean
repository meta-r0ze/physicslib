import ParticleSubstrate.ClassicalLimit
import E8Action.GeneratorSelection
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Fin.Basic

/-!
# Workload × width ≥ Δ

For every returning one-packet orbit in a finite lifted window of width w,
T ≤ w R and average ≥ Δ/w: workload × width ≥ Δ. Width is endpoint distance,
not a selected cutoff. The coordinate is the existing native or timed
`ClassicalLimit.displacement`. A turn tick still moves one site.

Static kind-0 markers reflect and remain fixed. Two markers w steps apart
attain Δ/w; one marker attains one in width Δ without a supplied phase.
Other explicit rules may pass or erase markers. Their rule-dependent
statements and counterexamples below must not be read as static barriers.

As `NoGo.mirror43_not_robust` shows, turns from a static marker are not
robust to marker removal. A persistent massive orbit also needs its marker
kept alive. That construction is open and must be priced by the pillars;
it is not assumed here. No physical amplitude generator or operational
action is selected by this classical account.
-/
noncomputable section
namespace ParticleSubstrate.RestWorkload
open ClassicalLimit

/-- Inclusive integer window on the existing lifted displacement; no width cutoff. -/
def InWindow (z : ℕ → ℤ) (w : ℕ) : Prop :=
  ∃ lo : ℤ, ∀ t, lo ≤ z t ∧ z t ≤ lo + w

private theorem reversals_add {S : Type*} (f : S → S) (d : S → Bool)
    (s : S) (a b : ℕ) :
    reversals f d s (a+b) = reversals f d s a + reversals f d (f^[a] s) b := by
  induction b with
  | zero => simp [reversals]
  | succ b ih =>
    rw [Nat.add_succ, reversals, ih, reversals]
    simp only [← Function.iterate_add_apply]
    simp only [show b+1+a = a+b+1 by omega, Nat.add_comm b a]
    omega

private theorem turn_step_bound (lo x y : ℤ) (w : ℕ) (a b : Bool)
    (hx : lo ≤ x ∧ x ≤ lo + w)
    (hv : y = x + if b then -1 else 1) :
    (1 : ℤ) ≤ (w : ℤ) * (if b ≠ a then 1 else 0) +
      (if b then lo + w - y else y - lo) -
      (if a then lo + w - x else x - lo) := by
  cases a <;> cases b <;> norm_num at hv ⊢ <;> omega

/-- Kinematics only: bounded unit-speed motion in the outgoing direction.
The parameter z is instantiated with the existing lifted displacements below. -/
private theorem window_time_bound {S : Type*} (f : S → S) (d : S → Bool)
    (s : S) (z : ℕ → ℤ) (w T : ℕ)
    (hv : ∀ t, z (t+1) = z t + if d (f^[t+1] s) then -1 else 1)
    (hw : InWindow z w) (hc : f^[T] s = s) :
    T ≤ w * reversals f d s T := by
  obtain ⟨lo, hw⟩ := hw
  let P : ℕ → ℤ := fun t => if d (f^[t] s) then lo + w - z t else z t - lo
  have hp (t) : 0 ≤ P t ∧ P t ≤ w := by
    have ht := hw t
    dsimp [P]
    split <;> omega
  have hprefix (t : ℕ) :
      (t : ℤ) ≤ (w : ℤ) * reversals f d s t + P t - P 0 := by
    induction t with
    | zero => simp [reversals]
    | succ t ih =>
      have ht := hw t
      have hs := hv t
      have one : (1 : ℤ) ≤ (w : ℤ) *
          (if d (f^[t+1] s) ≠ d (f^[t] s) then 1 else 0) + P (t+1) - P t := by
        exact turn_step_bound lo (z t) (z (t+1)) w
          (d (f^[t] s)) (d (f^[t+1] s)) ht hs
      rw [reversals]
      push_cast
      nlinarith
  have multiples (k : ℕ) :
      f^[T*k] s = s ∧ reversals f d s (T*k) = k * reversals f d s T := by
    induction k with
    | zero => simp [reversals]
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hc, ih.1,
        reversals_add, ih.1, ih.2]
      exact ⟨rfl, by ring⟩
  have h := hprefix (T*(w+1))
  rw [(multiples (w+1)).2] at h
  have h0 := hp 0
  have h1 := hp (T*(w+1))
  push_cast at h
  by_contra hn
  have hgap : (w : ℤ) * reversals f d s T + 1 ≤ T := by exact_mod_cast Nat.lt_of_not_ge hn
  nlinarith

private theorem native_velocity {n : ℕ} (f : Rule) (s : OnePacket n) (t : ℕ) :
    displacement f s (t+1) = displacement f s t +
      if ((packetStep f)^[t+1] s).1.2 then -1 else 1 := by
  simp only [displacement, Finset.sum_range_succ, Function.iterate_succ_apply']

private theorem timed_velocity {n : ℕ} (r : Timed.Table) (s : Timed.Packet n) (t : ℕ) :
    Timed.displacement r s (t+1) = Timed.displacement r s t +
      if ((Timed.packetStep r)^[t+1] s).2.1.2 then -1 else 1 := by
  simp only [Timed.displacement, Finset.sum_range_succ, Function.iterate_succ_apply']

theorem time_le_width_turns {n : ℕ} (f : Rule) (s : OnePacket n) (w T : ℕ)
    (hw : InWindow (displacement f s) w) (hc : (packetStep f)^[T] s = s) :
    T ≤ w * nativeReversals f s T :=
  window_time_bound (packetStep f) (fun a => a.1.2) s _ w T (native_velocity f s) hw hc

theorem timed_time_le_width_turns {n : ℕ} (r : Timed.Table) (s : Timed.Packet n) (w T : ℕ)
    (hw : InWindow (Timed.displacement r s) w) (hc : (Timed.packetStep r)^[T] s = s) :
    T ≤ w * Timed.reversals r s T :=
  window_time_bound (Timed.packetStep r) (fun a => a.2.1.2) s _ w T (timed_velocity r s) hw hc

private theorem average_lower (w R T : ℕ) (ht : 0 < T) (hb : T ≤ w*R) :
    0 < w ∧ (43 : ℚ)/w ≤ average R T := by
  have hw : 0 < w := by
    by_contra hn
    have hz : w = 0 := by omega
    simp [hz] at hb
    omega
  refine ⟨hw,?_⟩
  have hT : (0 : ℚ) < T := by exact_mod_cast ht
  have hW : (0 : ℚ) < w := by exact_mod_cast hw
  have h : (T : ℚ) ≤ (w : ℚ)*R := by exact_mod_cast hb
  change 43 / (w : ℚ) ≤ 43 * (R : ℚ) / T
  apply (div_le_div_iff₀ hW hT).2
  nlinarith

theorem width_average {n : ℕ} (f : Rule) (s : OnePacket n) (w T : ℕ)
    (hw : InWindow (displacement f s) w) (ht : 0 < T)
    (hc : (packetStep f)^[T] s = s) :
    0 < w ∧ (43 : ℚ)/w ≤ average (nativeReversals f s T) T :=
  average_lower w _ T ht (time_le_width_turns f s w T hw hc)

theorem timed_width_average {n : ℕ} (r : Timed.Table) (s : Timed.Packet n) (w T : ℕ)
    (hw : InWindow (Timed.displacement r s) w) (ht : 0 < T)
    (hc : (Timed.packetStep r)^[T] s = s) :
    0 < w ∧ (43 : ℚ)/w ≤ average (Timed.reversals r s T) T :=
  average_lower w _ T ht (timed_time_le_width_turns r s w T hw hc)

theorem workload_width {n : ℕ} (f : Rule) (s : OnePacket n) (w T : ℕ)
    (hw : InWindow (displacement f s) w) (ht : 0 < T)
    (hc : (packetStep f)^[T] s = s) :
    (43 : ℚ) ≤ average (nativeReversals f s T) T * w := by
  have h := width_average f s w T hw ht hc
  exact (div_le_iff₀ (by exact_mod_cast h.1 : (0 : ℚ) < w)).mp h.2

/-- The timed comparison attains one, but in a window with 44 sites. -/
theorem singleGate_attains (s : Timed.Packet 43) :
    InWindow (Timed.displacement SingleGate.rule s) 43 ∧
    (Timed.packetStep SingleGate.rule)^[86] s = s ∧
    Timed.reversals SingleGate.rule s 86 = 2 ∧
    average (Timed.reversals SingleGate.rule s 86) 86 = 1 := by
  refine ⟨?_, (SingleGate.unit_cycle s).1, (SingleGate.unit_cycle s).2.1,
    (SingleGate.unit_cycle s).2.2.2⟩
  refine ⟨-43 - SingleGate.positionPotential (SingleGate.heading s), fun t => ?_⟩
  rw [SingleGate.native_displacement_heading, SingleGate.displacement_potential]
  have h := SingleGate.potential_bounds (SingleGate.headingStep^[t] (SingleGate.heading s))
  constructor <;> omega

/-- The width-43 bound is exact, not only a loose absolute-excursion estimate. -/
theorem singleGate_min_width (s : Timed.Packet 43) (w : ℕ)
    (hw : InWindow (Timed.displacement SingleGate.rule s) w) : 43 ≤ w := by
  have h := timed_time_le_width_turns SingleGate.rule s w 86 hw (SingleGate.unit_cycle s).1
  rw [(SingleGate.unit_cycle s).2.1] at h
  omega

open E8Action.GeneratorConstraints E8Action.GeneratorSelection

/-- A per-43-tick empirical turn account, placed in one explicit sector. -/
def opportunities (k : BreakerRelation) : ℕ := if k = .clock then 43 else 0

def turnProfile (R T : ℕ) (k : BreakerRelation) : ℝ :=
  if k = .clock then (R : ℝ)/T else 0

/-- Single-sector placement is an accounting choice, not a derived sector assignment. -/
theorem empirical_turnCost (R T : ℕ) :
    turnCost opportunities (turnProfile R T) = (average R T : ℝ) := by
  rw [turnCost_formula]
  simp [opportunities,turnProfile,average,E8Substrate.E8Values.Delta,
    mul_div_assoc]

/-- Passing refers to the incoming marked site; the following bit may be erased. -/
theorem marked_site_table : ∀ (k : Fin 5) (b d : Bool),
    (explicitRule k b (single d true)).1.2 = d ↔ k = 1 ∨ k = 3 := by
  decide +kernel

/-- Only kind 0 preserves every encountered marker, independently of the heading. -/
theorem static_marker_table : ∀ (k : Fin 5) (b : Bool),
    (∀ d m, (explicitRule k b (single d m)).2 = m) ↔ k = 0 := by
  decide +kernel

theorem reflecting_site_table : ∀ (k : Fin 5) (b d : Bool),
    (explicitRule k b (single d true)).1.2 = !d ↔ k = 0 ∨ k = 2 ∨ k = 4 := by
  decide +kernel

/-- A bounded state potential used only to certify the existing lifted displacement. -/
def markerPotential (a x : Fin 43) (d : Bool) : ℤ :=
  if x = a ∧ d = false then 43 else ((x-a).val : ℤ)

private theorem marker_geometry : ∀ (a x : Fin 43) (d turn : Bool),
    (x = a → turn = true) →
    markerPotential a (move x (xor d turn)) (xor d turn) - markerPotential a x d =
      (if xor d turn then -1 else 1) := by
  decide +kernel

private theorem marker_potential_bounds : ∀ (a x : Fin 43) (d : Bool),
    0 ≤ markerPotential a x d ∧ markerPotential a x d ≤ 43 := by
  decide +kernel

private theorem marker_potential_zero (a x : Fin 43) (d : Bool) :
    markerPotential a x d = markerPotential 0 (x-a) d := by
  simp [markerPotential,sub_eq_zero]

private theorem separated_cuts : ∀ (x y : Fin 43) (d : Bool), x ≠ y →
    (1 ≤ markerPotential 0 x d-markerPotential 0 y d ∧
      markerPotential 0 x d-markerPotential 0 y d ≤ 42) ∨
    (-42 ≤ markerPotential 0 x d-markerPotential 0 y d ∧
      markerPotential 0 x d-markerPotential 0 y d ≤ -1) := by
  decide +kernel

private theorem marker_potential_separation (a b x : Fin 43) (d : Bool) (hne : a ≠ b) :
    (1 ≤ markerPotential a x d-markerPotential b x d ∧
      markerPotential a x d-markerPotential b x d ≤ 42) ∨
    (-42 ≤ markerPotential a x d-markerPotential b x d ∧
      markerPotential a x d-markerPotential b x d ≤ -1) := by
  rw [marker_potential_zero a,marker_potential_zero b]
  apply separated_cuts
  intro h
  apply hne
  exact sub_right_inj.mp h

private theorem static_markers (b : Bool) (s : OnePacket 43) (t : ℕ) :
    ((packetStep (explicitRule 0 b))^[t] s).2 = s.2 := by
  rw [static_packet_step]
  induction t with
  | zero => rfl
  | succ t ih => simpa only [Function.iterate_succ_apply',staticStep] using ih

/-- No invented lift: native displacement is a difference of bounded state potentials. -/
theorem static_displacement (b : Bool) (s : OnePacket 43) (a : Fin 43)
    (ha : s.2 a = true) (t : ℕ) :
    displacement (explicitRule 0 b) s t =
      markerPotential a ((packetStep (explicitRule 0 b))^[t] s).1.1
        ((packetStep (explicitRule 0 b))^[t] s).1.2 - markerPotential a s.1.1 s.1.2 := by
  induction t with
  | zero => simp [displacement]
  | succ t ih =>
    have hm := static_markers b s t
    have hg := marker_geometry a ((packetStep (explicitRule 0 b))^[t] s).1.1
      ((packetStep (explicitRule 0 b))^[t] s).1.2
      (((packetStep (explicitRule 0 b))^[t] s).2
        ((packetStep (explicitRule 0 b))^[t] s).1.1)
      (by intro hx; rw [hx,hm,ha])
    rw [native_velocity, ih, Function.iterate_succ_apply', packet_formula]
    simp only [turns, Fin.isValue, ite_true] at hg ⊢
    linarith

theorem static_window (b : Bool) (s : OnePacket 43) (a : Fin 43)
    (ha : s.2 a = true) : InWindow (displacement (explicitRule 0 b) s) 43 := by
  refine ⟨-markerPotential a s.1.1 s.1.2,fun t => ?_⟩
  rw [static_displacement b s a ha]
  have h := marker_potential_bounds a ((packetStep (explicitRule 0 b))^[t] s).1.1
    ((packetStep (explicitRule 0 b))^[t] s).1.2
  constructor <;> omega

theorem two_marker_window (b : Bool) (s : OnePacket 43) (a c : Fin 43)
    (ha : s.2 a = true) (hc : s.2 c = true) (hne : a ≠ c) :
    InWindow (displacement (explicitRule 0 b) s) 42 := by
  -- Use the actual origins of the two cuts rather than arbitrary padded windows.
  have hs := marker_potential_separation a c s.1.1 s.1.2 hne
  rcases hs with hs | hs
  · refine ⟨-markerPotential c s.1.1 s.1.2,fun t => ?_⟩
    have h1 := marker_potential_bounds a ((packetStep (explicitRule 0 b))^[t] s).1.1
      ((packetStep (explicitRule 0 b))^[t] s).1.2
    have h2 := marker_potential_bounds c ((packetStep (explicitRule 0 b))^[t] s).1.1
      ((packetStep (explicitRule 0 b))^[t] s).1.2
    have e1 := static_displacement b s a ha t
    have e2 := static_displacement b s c hc t
    constructor <;> omega
  · refine ⟨-markerPotential a s.1.1 s.1.2,fun t => ?_⟩
    have h1 := marker_potential_bounds a ((packetStep (explicitRule 0 b))^[t] s).1.1
      ((packetStep (explicitRule 0 b))^[t] s).1.2
    have h2 := marker_potential_bounds c ((packetStep (explicitRule 0 b))^[t] s).1.1
      ((packetStep (explicitRule 0 b))^[t] s).1.2
    have e1 := static_displacement b s a ha t
    have e2 := static_displacement b s c hc t
    constructor <;> omega

theorem static_average_ge_one (b : Bool) (s : OnePacket 43) (a : Fin 43) (T : ℕ)
    (ha : s.2 a = true) (ht : 0 < T) (hc : (packetStep (explicitRule 0 b))^[T] s = s) :
    1 ≤ average (nativeReversals (explicitRule 0 b) s T) T := by
  have h := (width_average _ s 43 T (static_window b s a ha) ht hc).2
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The nonstatic reflecting kind 2 exceeds a width-43 window from a clear word. -/
theorem kind_two_excursion : displacement (explicitRule 2 false) clear43 46 = 44 := by
  decide +kernel

/-- A zero-marker word need not wind: kind 4 has four turns per four-tick return. -/
theorem clear_saturated :
    RestingAtRate (explicitRule 4 false) clear43 43 := saturated_resting false clear43
def oneMarker (a : Fin 43) : Fin 43 → Bool := fun x => decide (x = a)

def ExactlyOne (m : Fin 43 → Bool) : Prop := ∃ a, m = oneMarker a

private def runPotential (a x : Fin 43) (d : Bool) : ℤ :=
  if d then 43-markerPotential a x d else markerPotential a x d

private theorem one_marker_geometry : ∀ (a x : Fin 43) (d : Bool),
    runPotential a (move x (xor d (decide (x=a)))) (xor d (decide (x=a))) +
      43*(if x=a then 1 else 0) = runPotential a x d+1 := by
  decide +kernel

private theorem one_marker_balance_step (b : Bool) (a : Fin 43) (s : OnePacket 43)
    (hs : s.2 = oneMarker a) :
    runPotential a (packetStep (explicitRule 0 b) s).1.1
      (packetStep (explicitRule 0 b) s).1.2 +
      43*(turnCount (explicitRule 0 b) s : ℤ) = runPotential a s.1.1 s.1.2+1 := by
  rw [turn_table,packet_formula]
  simpa [turns,hs,oneMarker] using one_marker_geometry a s.1.1 s.1.2

private theorem one_marker_balance (b : Bool) (a : Fin 43) (s : OnePacket 43)
    (hs : s.2 = oneMarker a) (T : ℕ) :
    runPotential a ((packetStep (explicitRule 0 b))^[T] s).1.1
      ((packetStep (explicitRule 0 b))^[T] s).1.2 +
      43*(nativeReversals (explicitRule 0 b) s T : ℤ) = runPotential a s.1.1 s.1.2+T := by
  induction T with
  | zero => simp [nativeReversals,reversals]
  | succ T ih =>
    have hh := one_marker_balance_step b a ((packetStep (explicitRule 0 b))^[T] s)
      ((static_markers b s T).trans hs)
    change _ + 43*(reversals _ _ _ (T+1) : ℤ) = _
    rw [reversals,Function.iterate_succ_apply']
    change _ + 43*((nativeReversals (explicitRule 0 b) s T +
      turnCount (explicitRule 0 b) ((packetStep (explicitRule 0 b))^[T] s) : ℕ) : ℤ) = _
    push_cast
    linarith

theorem one_marker_average (b : Bool) (s : OnePacket 43) (T : ℕ)
    (hm : ExactlyOne s.2) (ht : 0 < T)
    (hc : (packetStep (explicitRule 0 b))^[T] s = s) :
    average (nativeReversals (explicitRule 0 b) s T) T = 1 := by
  obtain ⟨a,ha⟩ := hm
  have h := one_marker_balance b a s ha T
  rw [hc] at h
  have he : 43 * nativeReversals (explicitRule 0 b) s T = T := by omega
  have hq : (T : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have heq : (43 : ℚ) * nativeReversals (explicitRule 0 b) s T = T := by exact_mod_cast he
  change (43 : ℚ)*nativeReversals (explicitRule 0 b) s T/T = 1
  rw [heq,div_self hq]

private theorem clear_heading {n : ℕ} (b d : Bool) (x : Fin n) (t : ℕ) :
    ((packetStep (explicitRule 0 b))^[t] ((x,d),fun _ => false)).1.2 = d := by
  rw [static_packet_step]
  have trace : staticStep^[t] ((x,d),fun _ => false) =
      ((((fun y => move y d)^[t] x),d),fun _ => false) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      simp [staticStep]
  rw [trace]

theorem zero_markers_turns {n : ℕ} (b d : Bool) (x : Fin n) (T : ℕ) :
    nativeReversals (explicitRule 0 b) ((x,d),fun _ => false) T = 0 := by
  rw [nativeReversals,reversals_eq_sum]
  simp only [clear_heading,ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero]

theorem zero_markers_displacement {n : ℕ} (b d : Bool) (x : Fin n) (T : ℕ) :
    displacement (explicitRule 0 b) ((x,d),fun _ => false) T =
      if d then -(T : ℤ) else (T : ℤ) := by
  unfold displacement
  simp only [← Function.iterate_succ_apply',clear_heading]
  cases d <;> simp

theorem zero_markers_not_bounded {n : ℕ} (b d : Bool) (x : Fin n) (w : ℕ) :
    ¬ InWindow (displacement (explicitRule 0 b) ((x,d),fun _ => false)) w := by
  rintro ⟨lo,hw⟩
  have h0 := hw 0
  have h1 := hw (w+1)
  rw [zero_markers_displacement] at h0 h1
  cases d <;> simp at h0 h1 <;> omega

/-- For the static-marker rule, equality characterizes a singleton word, with no cutoff. -/
theorem static_average_eq_one_iff (b : Bool) (s : OnePacket 43) (T : ℕ)
    (ht : 0 < T) (hc : (packetStep (explicitRule 0 b))^[T] s = s) :
    average (nativeReversals (explicitRule 0 b) s T) T = 1 ↔ ExactlyOne s.2 := by
  classical
  constructor
  · intro hav
    by_cases hex : ∃ a, s.2 a = true
    · obtain ⟨a,ha⟩ := hex
      by_cases hu : ∀ c, s.2 c = true → c = a
      · refine ⟨a,funext fun x => ?_⟩
        by_cases hx : x = a
        · subst x; simp [oneMarker,ha]
        · have hm : s.2 x = false := by cases h : s.2 x; rfl; exact False.elim (hx (hu x h))
          simp [oneMarker,hx,hm]
      · push Not at hu
        obtain ⟨c,hc',hne⟩ := hu
        have h := (width_average _ s 42 T
          (two_marker_window b s a c ha hc' (Ne.symm hne)) ht hc).2
        rw [hav] at h
        norm_num at h
    · have hm : s.2 = fun _ => false := by
        funext x; cases h : s.2 x; rfl; exact False.elim (hex ⟨x,h⟩)
      have hs : s = ((s.1.1,s.1.2),fun _ => false) := by rw [← hm]
      rw [hs,zero_markers_turns] at hav
      norm_num [average] at hav
  · exact fun hm => one_marker_average b s T hm ht hc

/-- A marked-site reflection by kind 4 does not imply the singleton equality law. -/
theorem saturated_singleton_counterexample :
    ExactlyOne mirror43.2 ∧
    (packetStep (explicitRule 4 false))^[4] mirror43 = mirror43 ∧
    average (nativeReversals (explicitRule 4 false) mirror43 4) 4 = 43 ∧
    average (nativeReversals (explicitRule 4 false) mirror43 4) 4 ≠ 1 := by
  refine ⟨⟨0,rfl⟩,saturated_four_return false mirror43,?_,?_⟩ <;>
    rw [saturated_reversals] <;> norm_num [average,E8Substrate.E8Values.Delta]
/-- One static marker, no timed phase: exact width Δ, return 2Δ, two turns, average one. -/
theorem one_static_marker (b : Bool) :
    InWindow (displacement (explicitRule 0 b) mirror43) 43 ∧
    (packetStep (explicitRule 0 b))^[86] mirror43 = mirror43 ∧
    nativeReversals (explicitRule 0 b) mirror43 86 = 2 ∧
    average (nativeReversals (explicitRule 0 b) mirror43 86) 86 = 1 ∧
    (∀ w, InWindow (displacement (explicitRule 0 b) mirror43) w → 43 ≤ w) := by
  refine ⟨static_window b mirror43 0 (by decide +kernel),mirror43_return b,
    mirror43_reversals b,mirror43_average b,?_⟩
  intro w hw
  have h := time_le_width_turns _ mirror43 w 86 hw (mirror43_return b)
  rw [mirror43_reversals] at h
  omega

/-- Marker-writing rules 2 and 3 have the existing half-rate balance on every positive return. -/
theorem writing_rules_average (k : Fin 5) (b : Bool) (s : OnePacket 43) (T : ℕ)
    (hk : k = 2 ∨ k = 3) (ht : 0 < T)
    (hc : (packetStep (explicitRule k b))^[T] s = s) :
    average (nativeReversals (explicitRule k b) s T) T = 43/2 := by
  rcases hk with rfl | rfl
  · exact average_half _ _ ht (closed_half_rate_two b s T hc)
  · exact average_half _ _ ht (closed_half_rate_three b s T hc)

/-- Passing kind 1 has no finite lifted window, despite its finite-ring return. -/
theorem passive_not_bounded (b : Bool) (s : OnePacket 43) (w : ℕ) :
    ¬ InWindow (displacement (explicitRule 1 b) s) w := by
  intro hw
  obtain ⟨T,ht,hc⟩ := packet_periodic _ (explicit_admissible 1 b) s
  have h := time_le_width_turns _ s w T hw hc
  rw [passive_reversals] at h
  omega

private theorem saturated_heading (b : Bool) (s : OnePacket 43) :
    (packetStep (explicitRule 4 b) s).1.2 = !s.1.2 := by
  rw [packet_formula]
  simp [turns]

theorem saturated_window (b : Bool) (s : OnePacket 43) :
    InWindow (displacement (explicitRule 4 b) s) 1 := by
  have hp : Function.Periodic (displacement (explicitRule 4 b) s) 2 := by
    intro t
    have he : ((packetStep (explicitRule 4 b))^[t+2] s).1.2 =
        !((packetStep (explicitRule 4 b))^[t+1] s).1.2 := by
      rw [show t+2 = (t+1)+1 by omega,Function.iterate_succ_apply',saturated_heading]
    calc
      displacement (explicitRule 4 b) s (t+2) =
          displacement (explicitRule 4 b) s (t+1) +
          (if ((packetStep (explicitRule 4 b))^[t+2] s).1.2 then -1 else 1) :=
        native_velocity _ s (t+1)
      _ = displacement (explicitRule 4 b) s t := by
        rw [native_velocity,he]
        cases h : ((packetStep (explicitRule 4 b))^[t+1] s).1.2 <;> simp
  refine ⟨if s.1.2 then 0 else -1, fun t => ?_⟩
  rw [← hp.map_mod_nat t]
  have hmod : t%2 = 0 ∨ t%2 = 1 := by omega
  rcases hmod with hmod | hmod <;> rw [hmod]
  · simp [displacement]; split <;> omega
  · simp [displacement,saturated_heading]
    by_cases hd : s.1.2 = true
    · simp [hd]
    · have hd0 : s.1.2 = false := Bool.eq_false_iff.mpr hd
      simp [hd0]

/-- Thus a clear word can be bounded and turn at every tick: the zero-marker dichotomy
is valid for the static rule, not for all admissible kinds. -/
theorem clear_saturated_bounded :
    InWindow (displacement (explicitRule 4 false) clear43) 1 ∧
    RestingAtRate (explicitRule 4 false) clear43 43 :=
  ⟨saturated_window false clear43,clear_saturated⟩

theorem kind_two_not_width_delta :
    ¬ InWindow (displacement (explicitRule 2 false) clear43) 43 := by
  rintro ⟨lo,h⟩
  have h0 := h 0
  have h46 := h 46
  rw [kind_two_excursion] at h46
  simp [displacement] at h0
  omega


/-- Reflection on an incoming marked site gives a positive return average for
kinds 0, 2 and 4. Only kind 0 has the static-marker equality characterization. -/
theorem reflecting_average_ge_one (k : Fin 5) (b : Bool) (s : OnePacket 43)
    (a : Fin 43) (T : ℕ) (hk : k = 0 ∨ k = 2 ∨ k = 4)
    (ha : s.2 a = true) (ht : 0 < T)
    (hc : (packetStep (explicitRule k b))^[T] s = s) :
    1 ≤ average (nativeReversals (explicitRule k b) s T) T := by
  rcases hk with rfl | rfl | rfl
  · exact static_average_ge_one b s a T ha ht hc
  · rw [writing_rules_average 2 b s T (Or.inl rfl) ht hc]
    norm_num
  · have h := (width_average _ s 1 T (saturated_window b s) ht hc).2
    norm_num at h
    linarith

/-- A returning, admissible marked-site reflector can exceed width Δ when it writes markers. -/
theorem kind_two_counterexample :
    Admissible (explicitRule 2 false) ∧
    RecursWithAverage (explicitRule 2 false) clear43 (43/2) ∧
    ¬ InWindow (displacement (explicitRule 2 false) clear43) 43 :=
  ⟨explicit_admissible 2 false,recurrent_half_two false clear43,kind_two_not_width_delta⟩

open Fin.NatCast

def ArcWord (w : ℕ) (m : Fin 43 → Bool) : Prop :=
  m 0 = true ∧ m (w : Fin 43) = true ∧
    ∀ j : ℕ, 0 < j → j < w → m (j : Fin 43) = false

/-- A closed form for the finite state trace; the lift remains ClassicalLimit.displacement. -/
def arcPosition (w t : ℕ) : ℕ := if t ≤ w then t else 2*w-t

def arcDirection (w t : ℕ) : Bool := decide (t = 0 ∨ w < t)

def arcState (w : ℕ) (m : Fin 43 → Bool) (t : ℕ) : OnePacket 43 :=
  ((((arcPosition w t) : Fin 43),arcDirection w t),m)

private theorem arc_marker (w t : ℕ) (m : Fin 43 → Bool) (_hw : 0 < w)
    (hm : ArcWord w m) (ht : t < 2*w) :
    m ((arcPosition w t) : Fin 43) = decide (t = 0 ∨ t = w) := by
  obtain ⟨h0,he,hi⟩ := hm
  by_cases hz : t = 0
  · subst t; simpa [arcPosition] using h0
  by_cases heq : t = w
  · subst t; simpa [arcPosition] using he
  have hh : 0 < arcPosition w t ∧ arcPosition w t < w := by
    unfold arcPosition; split <;> omega
  simp only [hz,heq,or_self,decide_false]
  exact hi _ hh.1 hh.2

private theorem arc_heading_step (w t : ℕ) (hw : 0 < w) (ht : t < 2*w) :
    xor (arcDirection w t) (decide (t = 0 ∨ t = w)) = arcDirection w (t+1) := by
  by_cases h0 : t = 0
  · subst t; simp [arcDirection]; omega
  by_cases h1 : t < w
  · have h2 : t+1 ≤ w := by omega
    simp [arcDirection,h0,show t ≠ w by omega,show ¬w<t by omega,show ¬w<t+1 by omega]
  by_cases h2 : t = w
  · subst t; simp [arcDirection,Nat.ne_of_gt hw]
  · simp [arcDirection,h0,h2,show w<t by omega,show w<t+1 by omega]

private theorem arc_position_step (w t : ℕ) (hw : 0 < w) (ht : t < 2*w) :
    move ((arcPosition w t) : Fin 43) (arcDirection w (t+1)) =
      ((arcPosition w (t+1)) : Fin 43) := by
  by_cases h : t < w
  · have h0 : t ≤ w := by omega
    have h1 : t+1 ≤ w := by omega
    simp [arcPosition,arcDirection,h0,h1,show ¬w<t+1 by omega,move,finRotate_apply]
  · have h0 : arcPosition w t = 2*w-t := by unfold arcPosition; split <;> omega
    have h1 : arcPosition w (t+1) = 2*w-t-1 := by unfold arcPosition; split <;> omega
    have hq : 1 ≤ 2*w-t := by omega
    simp [arcDirection,show w<t+1 by omega,move,finRotate_symm_apply,h0,h1]
    apply sub_eq_iff_eq_add.mpr
    change (Nat.cast (2*w-t) : Fin 43) = Nat.cast (2*w-t-1) + Nat.cast 1
    rw [← Nat.cast_add, Nat.sub_add_cancel hq]

private theorem arc_step (w t : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) (ht : t < 2*w) :
    packetStep (explicitRule 0 b) (arcState w m t) = arcState w m (t+1) := by
  rw [static_packet_step]
  change ((move ((arcPosition w t) : Fin 43) (xor (arcDirection w t) (m ((arcPosition w t) : Fin 43))),
    xor (arcDirection w t) (m ((arcPosition w t) : Fin 43))),m) = _
  rw [arc_marker w t m hw hm ht,arc_heading_step w t hw ht,arc_position_step w t hw ht]
  rfl

theorem arc_trace (w t : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) (ht : t ≤ 2*w) :
    (packetStep (explicitRule 0 b))^[t] (arcState w m 0) = arcState w m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega),arc_step w t m b hw hm (by omega)]

theorem arc_return (w : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) :
    (packetStep (explicitRule 0 b))^[2*w] (arcState w m 0) = arcState w m 0 := by
  rw [arc_trace w (2*w) m b hw hm (by omega)]
  simp [arcState,arcPosition,arcDirection,show ¬2*w≤w by omega,show w<2*w by omega]

private theorem arc_turns_prefix (w t : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) (ht : t ≤ 2*w) :
    nativeReversals (explicitRule 0 b) (arcState w m 0) t =
      if t = 0 then 0 else if t ≤ w then 1 else 2 := by
  induction t with
  | zero => simp [nativeReversals,reversals]
  | succ t ih =>
    change reversals _ _ _ (t+1) = _
    rw [reversals]
    change nativeReversals _ _ t + _ = _
    rw [ih (by omega),arc_trace w (t+1) m b hw hm ht,
      arc_trace w t m b hw hm (by omega)]
    change (if t=0 then 0 else if t≤w then 1 else 2) +
      (if arcDirection w (t+1) ≠ arcDirection w t then 1 else 0) = _
    by_cases h0 : t=0
    · subst t; simp [arcDirection,show ¬w<1 by omega]
    by_cases h1 : t<w
    · simp [arcDirection,h0,show t≤w by omega,show t+1≤w by omega,
        show ¬w<t by omega,show ¬w<t+1 by omega]
    by_cases h2 : t=w
    · subst t; simp [arcDirection,Nat.ne_of_gt hw]
    · simp [arcDirection,h0,show ¬t≤w by omega,show ¬t+1≤w by omega,
        show w<t by omega,show w<t+1 by omega]

theorem arc_turns (w : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) :
    nativeReversals (explicitRule 0 b) (arcState w m 0) (2*w) = 2 := by
  rw [arc_turns_prefix w (2*w) m b hw hm (by omega)]
  simp [show 2*w ≠ 0 by omega,show ¬2*w≤w by omega]

private theorem arc_velocity (w t : ℕ) (_hw : 0 < w) (ht : t < 2*w) :
    (arcPosition w (t+1) : ℤ) = arcPosition w t +
      if arcDirection w (t+1) then -1 else 1 := by
  unfold arcPosition arcDirection
  split_ifs <;> simp_all <;> omega

private theorem arc_displacement_prefix (w t : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) (ht : t ≤ 2*w) :
    displacement (explicitRule 0 b) (arcState w m 0) t = arcPosition w t := by
  induction t with
  | zero => simp [displacement,arcPosition]
  | succ t ih =>
    have hv : displacement (explicitRule 0 b) (arcState w m 0) (t+1) =
        displacement (explicitRule 0 b) (arcState w m 0) t +
        if ((packetStep (explicitRule 0 b))^[t+1] (arcState w m 0)).1.2 then -1 else 1 := by
      simp only [displacement,Finset.sum_range_succ,Function.iterate_succ_apply']
    rw [hv,ih (by omega),arc_trace w (t+1) m b hw hm ht]
    exact (arc_velocity w t hw (by omega)).symm

/-- At w<43 these are two distinct markers. At w=43 only the marker at 0 remains. -/
def arcMarkers (w : ℕ) : Fin 43 → Bool := fun x => decide (x.val = 0 ∨ x.val = w)

theorem arc_markers_word (w : ℕ) (hw : 0 < w) (hw43 : w ≤ 43) :
    ArcWord w (arcMarkers w) := by
  refine ⟨by simp [arcMarkers],?_,?_⟩
  · by_cases h : w = 43
    · subst w; simp [arcMarkers]
    · have hl : w < 43 := by omega
      simp [arcMarkers,Fin.val_natCast,Nat.mod_eq_of_lt hl]
  · intro j hj hjw
    have hj43 : j < 43 := by omega
    simp [arcMarkers,Fin.val_natCast,Nat.mod_eq_of_lt hj43,
      Nat.ne_of_gt hj,Nat.ne_of_lt hjw]

theorem arc_displacement (w : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) :
    displacement (explicitRule 0 b) (arcState w m 0) (2*w) = 0 := by
  rw [arc_displacement_prefix w (2*w) m b hw hm (by omega)]
  simp [arcPosition,show ¬2*w≤w by omega]

theorem arc_average (w : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) :
    average (nativeReversals (explicitRule 0 b) (arcState w m 0) (2*w)) (2*w) = 43/(w : ℚ) := by
  rw [arc_turns w m b hw hm]
  change (43 : ℚ)*2/((2*w : ℕ) : ℚ) = 43/w
  push_cast
  have hq : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp


private theorem displacement_periodic {n : ℕ} (f : Rule) (s : OnePacket n) (T : ℕ)
    (hc : (packetStep f)^[T] s = s) (hz : displacement f s T = 0) :
    Function.Periodic (displacement f s) T := by
  intro t
  induction t with
  | zero => simpa [displacement] using hz
  | succ t ih =>
    rw [Nat.succ_add,native_velocity,ih,native_velocity]
    congr 1
    rw [show t+T+1 = t+1+T by omega,Function.iterate_add_apply,hc]

/-- Every time is covered, not only the finite return window. -/
theorem arc_window (w : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) :
    InWindow (displacement (explicitRule 0 b) (arcState w m 0)) w := by
  have hp := displacement_periodic (explicitRule 0 b) (arcState w m 0) (2*w)
    (arc_return w m b hw hm) (arc_displacement w m b hw hm)
  refine ⟨0,fun t => ?_⟩
  rw [← hp.map_mod_nat t,arc_displacement_prefix w (t%(2*w)) m b hw hm
    (by have := Nat.mod_lt t (by omega : 0 < 2*w); omega)]
  have hpos : arcPosition w (t%(2*w)) ≤ w := by
    have := Nat.mod_lt t (by omega : 0 < 2*w)
    unfold arcPosition
    split <;> omega
  constructor
  · exact Int.natCast_nonneg _
  · simpa using (show (arcPosition w (t%(2*w)) : ℤ) ≤ (w : ℤ) by exact_mod_cast hpos)

/-- Inductive sharpness for every positive realizable arc width, with no selected cutoff. -/
theorem arc_sharp (w : ℕ) (m : Fin 43 → Bool) (b : Bool)
    (hw : 0 < w) (hm : ArcWord w m) :
    InWindow (displacement (explicitRule 0 b) (arcState w m 0)) w ∧
    (packetStep (explicitRule 0 b))^[2*w] (arcState w m 0) = arcState w m 0 ∧
    nativeReversals (explicitRule 0 b) (arcState w m 0) (2*w) = 2 ∧
    average (nativeReversals (explicitRule 0 b) (arcState w m 0) (2*w)) (2*w) = 43/(w : ℚ) ∧
    (∀ u, InWindow (displacement (explicitRule 0 b) (arcState w m 0)) u → w ≤ u) := by
  refine ⟨arc_window w m b hw hm,arc_return w m b hw hm,arc_turns w m b hw hm,
    arc_average w m b hw hm,?_⟩
  intro u hu
  have h := time_le_width_turns _ (arcState w m 0) u (2*w) hu (arc_return w m b hw hm)
  rw [arc_turns w m b hw hm] at h
  omega

/-- The whole two-marker family 1 ≤ w ≤ 42. The proof is uniform in w. -/
theorem two_markers_sharp (w : ℕ) (b : Bool) (hw : 1 ≤ w) (hw42 : w ≤ 42) :
    InWindow (displacement (explicitRule 0 b) (arcState w (arcMarkers w) 0)) w ∧
    (packetStep (explicitRule 0 b))^[2*w] (arcState w (arcMarkers w) 0) = arcState w (arcMarkers w) 0 ∧
    nativeReversals (explicitRule 0 b) (arcState w (arcMarkers w) 0) (2*w) = 2 ∧
    average (nativeReversals (explicitRule 0 b) (arcState w (arcMarkers w) 0) (2*w)) (2*w) = 43/(w : ℚ) ∧
    (∀ u, InWindow (displacement (explicitRule 0 b) (arcState w (arcMarkers w) 0)) u → w ≤ u) :=
  arc_sharp w (arcMarkers w) b (by omega) (arc_markers_word w (by omega) (by omega))

end ParticleSubstrate.RestWorkload
