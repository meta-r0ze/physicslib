import PersistenceMechanics.Pillars
import PersistenceMechanics.OperationalClock

/-!
# Robust correction and Economy-minimal closed-radius margin

The retained persists_of_margin is the former substrate module's generic
strict viable-set theorem. No substrate constants or sector readings occur here.

The new Persistent predicate admits EVERY real disturbance sequence bounded
by W and starts the relative record at zero. Viability is the CLOSED radius
|x| <= R. For W>0 and 0<k<=1, persistence is equivalent to W/k<=R.
Sufficiency reuses map_maintains. Necessity uses the admitted constant +W
sequence: if W>kR, a bounded record's remaining radius strictly depletes,
contradicting starvation. A bound on just one actual disturbance history
would not give this necessity result.

Correction cost is OperationalClock.demand price 1 k: unit work and correction
rate k in the model's tick units. Positive price makes this strictly increasing.
When W<=R, the unique cheapest admissible gain is W/R, independently of price;
the deviation bound W/k saturates R. Identification of a physical gain with a
paid correction rate is an application contract, not derived by this arithmetic.

Closed-radius viability is essential to the endpoint statement: at W=R,
k=1, a maximal disturbance reaches the boundary in one tick. The strict open
radius then fails. This is not an assertion of positive metric distance to
the non-viable set at every point of the saturated closed-radius trajectory.
-/
noncomputable section
namespace PersistenceMechanics.MinimumMargin
open Pillars

/-- **A margin larger than the Map's deviation bound keeps the state viable.** -/
theorem persists_of_margin {x w : ℕ → ℝ} {r k W m : ℝ} {V : Set ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hw : ∀ t, |w t| ≤ W)
    (h : ∀ t, x (t + 1) = x t - k * (x t - r) + w t)
    (hV : ∀ y, |y - r| < m → y ∈ V) (hm : max |x 0 - r| (W / k) < m) :
    ∀ t, x t ∈ V := by
  intro t
  exact hV _ (lt_of_le_of_lt (map_maintains hk0 hk1 hw h t) hm)


/-- Relative record with gain k, initialized at the retained reference. -/
def response (k : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
 | 0 => 0
 | t+1 => response k w t-k*response k w t+w t

/-- Robust infinite viable lifetime for the explicitly closed record radius. -/
def Persistent (W R k : ℝ) : Prop :=
 ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) → ∀ t, |response k w t| ≤ R

theorem persistent_iff (W R k : ℝ) (hW : 0<W) (hk : 0<k) (hk1 : k≤1) :
    Persistent W R k ↔ W/k≤R := by
 constructor
 · intro hp
   by_contra hn
   have hd : 0<W-k*R := by
    have h := (lt_div_iff₀ hk).mp (lt_of_not_ge hn)
    nlinarith
   have hb := hp (fun _ => W) (fun _ => le_of_eq (abs_of_pos hW))
   obtain ⟨t,_,ht⟩ := starvation (r := fun t => R-response k (fun _ => W) t) hd
     (fun t => by
       rw [response]
       have hx := (abs_le.mp (hb t)).2
       have hm := mul_le_mul_of_nonneg_left hx hk.le
       linarith)
   have hx := (abs_le.mp (hb t)).2
   linarith
 · intro h w hw t
   have hb := map_maintains (x := response k w) (r := 0) hk hk1 hw
     (fun t => by rw [response]; ring) t
   have hnonneg : 0≤W/k := div_nonneg hW.le hk.le
   have hb' : |response k w t|≤W/k := by simpa [response,hnonneg] using hb
   exact hb'.trans h

def Admissible (W R k : ℝ) : Prop := 0<k ∧ k≤1 ∧ Persistent W R k

def optimalGain (W R : ℝ) : ℝ := W/R

abbrev correctionCost (price gain : ℝ) : ℝ := OperationalClock.demand price 1 gain

def Minimizes (W R price k : ℝ) : Prop :=
 Admissible W R k ∧ ∀ g, Admissible W R g → correctionCost price k≤correctionCost price g

theorem cost_strictMono (price : ℝ) (hp : 0<price) : StrictMono (correctionCost price) := by
 intro x y h
 simpa [correctionCost,OperationalClock.demand] using mul_lt_mul_of_pos_left h hp

theorem saturation (W R : ℝ) (hW : 0<W) (hR : 0<R) : W/optimalGain W R=R := by
 unfold optimalGain
 field_simp

theorem admissible_lower (W R k : ℝ) (hW : 0<W) (hR : 0<R)
    (hk : Admissible W R k) : optimalGain W R≤k := by
 have h := (persistent_iff W R k hW hk.1 hk.2.1).mp hk.2.2
 have hw := (div_le_iff₀ hk.1).mp h
 apply (div_le_iff₀ hR).mpr
 nlinarith

theorem optimum_admissible (W R : ℝ) (hW : 0<W) (hWR : W≤R) :
    Admissible W R (optimalGain W R) := by
 have hR : 0<R := hW.trans_le hWR
 have hk : 0<optimalGain W R := div_pos hW hR
 refine ⟨hk, (div_le_iff₀ hR).mpr (by simpa using hWR), ?_⟩
 apply (persistent_iff W R _ hW hk ((div_le_iff₀ hR).mpr (by simpa using hWR))).mpr
 exact le_of_eq (saturation W R hW hR)

theorem minimum_iff (W R price k : ℝ) (hW : 0<W) (hWR : W≤R) (hp : 0<price) :
    Minimizes W R price k ↔ k=optimalGain W R := by
 have hR : 0<R := hW.trans_le hWR
 have hs := optimum_admissible W R hW hWR
 constructor
 · intro hm
   have hl := admissible_lower W R k hW hR hm.1
   have hc := hm.2 _ hs
   have hu : k≤optimalGain W R := by
    have hc' : price*k≤price*optimalGain W R := by
      simpa [correctionCost,OperationalClock.demand] using hc
    nlinarith
   exact le_antisymm hu hl
 · rintro rfl
   refine ⟨hs, fun g hg => ?_⟩
   have hl := admissible_lower W R g hW hR hg
   simpa [correctionCost,OperationalClock.demand] using mul_le_mul_of_nonneg_left hl hp.le

theorem price_independent (W R p q k : ℝ) (hW : 0<W) (hWR : W≤R)
    (hp : 0<p) (hq : 0<q) : Minimizes W R p k ↔ Minimizes W R q k := by
 rw [minimum_iff W R p k hW hWR hp,minimum_iff W R q k hW hWR hq]

theorem cheapest_saturates (W R price k : ℝ) (hW : 0<W) (hWR : W≤R)
    (hp : 0<price) (hm : Minimizes W R price k) : W/k=R := by
 rw [(minimum_iff W R price k hW hWR hp).mp hm]
 exact saturation W R hW (hW.trans_le hWR)

/-- The strict viable-ball endpoint is not implied by closed-radius persistence. -/
theorem strict_radius_counterexample (W : ℝ) (hW : 0<W) :
    Persistent W W 1 ∧ ¬ (∀ w : ℕ → ℝ, (∀ t, |w t|≤W) →
      ∀ t, |response 1 w t|<W) := by
 constructor
 · apply (persistent_iff W W 1 hW (by norm_num) (by norm_num)).mpr
   simp
 · intro hp
   have h := hp (fun _ => W) (fun _ => le_of_eq (abs_of_pos hW)) 1
   simp [response,abs_of_pos hW] at h

end PersistenceMechanics.MinimumMargin
