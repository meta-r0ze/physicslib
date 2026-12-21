import E8Substrate.PhysicalBridge
import E8Substrate.PersistenceMaximin
import E8Substrate.MainTheorem
import PersistenceMechanics.RepresentationLimits

/-! ## What Economy selects at fixed exposure

The hazard law ranks geometric candidates. Using its winner requires
actual survival selection. Register hazard and clock chart storage are
different comparisons and have different competitors. -/
namespace E8Substrate
open ImpedanceTerms
namespace Vacuum

/-- It suffices to survive at least as well as the geometric E8
witness. The same multiplicative law must cover every rank. -/
theorem economical_of_survival {s : Substrate} (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n)
    (hmul : ∀ m n, F (m+n) = F m * F n) (h1 : F 1 < 1)
    (hw : F e8.n ≤ F s.n) : Economical s := by
  intro t ht
  apply le_trans _ (e8_economical_of_hazard F hpos hmul h1 t ht)
  by_contra! h
  rw [survival_geometric F hpos hmul, survival_geometric F hpos hmul s.n] at hw
  exact (survival_dilutes (hpos 1) h1 h).not_ge hw

end Vacuum

/-- The hazard route to the existing Main theorem, including its
Derived.parameters_forced conclusion. No least-rank input is needed. -/
theorem Main.from_survival {s : Vacuum.Substrate} {Δ : ℕ} {q : Fin 5} {S : ClosedSurface}
    (F : ℕ → ℝ) (hpos : ∀ n, 0 < F n) (hmul : ∀ m n, F (m+n) = F m * F n)
    (h1 : F 1 < 1) (hw : F Vacuum.e8.n ≤ F s.n)
    (h : Vacuum.Geometric s) (hs : Vacuum.SectorPostulates s)
    (hc : Vacuum.ClockPostulates s Δ) (hg : Derived.SignaturePostulate q)
    (hb : Derived.BoundaryPostulate S) :
    ClaimBoundary.IsE8 s.A ∧ Δ = 43 ∧ Derived.derived s Δ q S = baseline ∧
    impedance (Derived.derived s Δ q S) = geometricIndex := by
  obtain ⟨ha, -, hd, hp, -⟩ := Main.persistence_selects h
    (Vacuum.economical_of_survival F hpos hmul h1 hw) hs hc hg hb
  exact ⟨ha,hd,hp,by rw [hp]; exact rfl⟩

namespace Clock
open PersistenceMechanics.ReversibleEncoding

/-- The observed discriminant alone merges every chart. If each
inequivalent pair must remain recoverable, two levels cost strictly
more than one. Selection excludes that pair only if the incremental
cost also exceeds the saving on the rest of the cycle. -/
theorem unique_of_chart_budget {D : ℤ} {M : Type*} [Fintype M]
    (hex : ∃ f : Form, f.PosDef ∧ f.disc = D)
    (read : Form → M)
    (recover : ∀ f g : Form, f.PosDef → g.PosDef → f.disc = D → g.disc = D →
      read f = read g → Equiv f g)
    (p : ℕ → ℝ) (hp : StrictMono p) (work alt : ℝ)
    (saving : alt - work < p 2 - p 1)
    (chosen : work + p (Fintype.card M) ≤ alt + p 1) : UniqueClock D := by
  refine ⟨hex,?_⟩
  intro f g hf hg df dg
  apply recover f g hf hg df dg
  by_contra h
  have hi : Function.Injective (encode (fun _ : Bool => D) (fun i => if i then read f else read g)) := by
    intro i j he
    have e := congrArg Prod.snd he
    cases i <;> cases j <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
  have hk := retained_pair_cost _ _ rfl hi p hp
  linarith [hp.monotone hk.1]

/-- The short-period competitor at the level of forms. A unit
surcharge per extra label still beats 43 at a 32-slot base. This
does not assert an embedded plane or a common survival exposure. -/
theorem positive_price_insufficient :
    (∃ f : Form, f.PosDef ∧ f.disc = -32) ∧ ¬ UniqueClock (-32) ∧
    (32:ℝ) + 2 < 43 + 1 := by
  exact ⟨⟨⟨1,0,8⟩,by decide⟩, by rw [clock_unique_iff _ (by decide) (by decide)]; decide,
    by norm_num⟩

end Clock
/-- Maximin on the joint sample suffices for the boundary charge.
No independence of five separately prepared marginals is assumed. -/
theorem toll_of_joint_maximin (p : TollSampleSpace → ℝ)
    (h : PersistenceMaximin.Maximin p) :
    (∑ x ∈ tollBoundaryEvent, p x) = tollTerm baseline :=
  (PersistenceMaximin.maximin_event h tollBoundaryEvent).trans uniform_toll

end E8Substrate
