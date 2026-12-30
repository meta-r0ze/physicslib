import E8Action.Machine.FiniteRootWordControls
import E8Action.Machine.EdgeLocality
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Arbitrary finite root programs on a finite D4 edge configuration

Each distinct geometric edge has its own finite root sequence, rate data and
length. Smooth bumps isolate their middle halves. The supplied word on each edge is realized in its stated order,
including repeated passes and the empty program. This interpolates finite link
data; it does not derive that data, physical control admission or a clock.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace E8Action.FiniteConfigurationControls
open Matrix NativeCoherentLinks NativePacketUpdate Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff

structure Edge where
  y : V
  v : V
  f : V →L[ℝ] ℝ
  hv : f v = 1
  length : ℕ
  roots : Fin length → Fin 4
  rates : Fin length → ℝ

def seg (e : Edge) : Set V := (fun t : ℝ => e.y + t • e.v) '' Icc 0 1
def mid (e : Edge) : Set V := (fun t : ℝ => e.y + t • e.v) '' Icc (1 / 4) (3 / 4)

lemma seg_compact (e : Edge) : IsCompact (seg e) := isCompact_Icc.image (by fun_prop)
lemma mid_compact (e : Edge) : IsCompact (mid e) := isCompact_Icc.image (by fun_prop)

/-- **A smooth bump separating an edge's middle from the other segments.** -/
lemma bump_exists {ι : Type*} [Fintype ι] (E : ι → Edge)
    (hdisj : ∀ e e', e ≠ e' → Disjoint (mid (E e)) (seg (E e'))) (e : ι) :
    ∃ χ : V → ℝ, ContDiff ℝ 2 χ ∧ EqOn χ 1 (mid (E e)) ∧
      ∀ e', e ≠ e' → EqOn χ 0 (seg (E e')) := by
  let F := ⋃ e' ∈ {e' : ι | e' ≠ e}, seg (E e')
  have hF : IsClosed F := (Set.toFinite _).isClosed_biUnion fun e' _ => (seg_compact _).isClosed
  have hd : Disjoint F (mid (E e)) := by
    rw [Set.disjoint_iUnion₂_left]
    exact fun e' he' => (hdisj e e' (Ne.symm he')).symm
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, V)) (n := ⊤)
    hF (mid_compact _).isClosed hd
  refine ⟨χ, ?_, h1, fun e' he' x hx => h0 (Set.mem_iUnion₂.2 ⟨e', Ne.symm he', hx⟩)⟩
  have h := contMDiff_iff_contDiff.1 χ.contMDiff
  simpa using contDiff_infty.1 h 2

lemma packetA_congr (c : Fin 3) {w w' : Controls} (x v : V) (h : ∀ j, w j x = w' j x) :
    packetA c w x v = packetA c w' x v := by
  simp [packetA, form, h]

def localControls (e : Edge) := FiniteRootWordControls.controls e.f (e.f e.y) e.roots e.rates

def controls {ι : Type*} [Fintype ι] (E : ι → Edge) (χ : ι → V → ℝ) : Controls :=
  fun j x => ∑ e, χ e x • localControls (E e) j x

lemma agree {ι : Type*} [Fintype ι] (E : ι → Edge) (χ : ι → V → ℝ)
    (hone : ∀ e, EqOn (χ e) 1 (mid (E e)))
    (hzero : ∀ e e', e ≠ e' → EqOn (χ e) 0 (seg (E e')))
    (e : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 4) :
    controls E χ j ((E e).y+t • (E e).v) = localControls (E e) j ((E e).y+t • (E e).v) := by
  have hx : (E e).y+t • (E e).v ∈ seg (E e) := ⟨t,ht,rfl⟩
  unfold controls
  rw [Finset.sum_eq_single e]
  · by_cases hm : t ∈ Icc (1/4 : ℝ) (3/4)
    · rw [(hone e ⟨t,hm,rfl⟩ : χ e ((E e).y+t • (E e).v) = 1), Pi.one_apply, one_smul]
    · have ht' : (E e).f ((E e).y+t • (E e).v) - (E e).f (E e).y = t := by
        rw [map_add, map_smul, (E e).hv, smul_eq_mul]
        ring
      have hout : t ≤ 1/4 ∨ 3/4 ≤ t := by
        simp only [mem_Icc, not_and_or, not_le] at hm
        rcases hm with h | h
        · left; linarith
        · right; linarith
      have hz : localControls (E e) j ((E e).y+t • (E e).v) = 0 := by
        unfold localControls FiniteRootWordControls.controls
        rw [ht']
        simp [FiniteRootWordControls.rate_outside _ hout]
      rw [hz, smul_zero]
  · intro e' _ he'
    rw [(hzero e' e he' hx : χ e' ((E e).y+t • (E e).v) = 0), Pi.zero_apply, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- One smooth control field carries arbitrary supplied finite programs on every edge. -/
theorem configuration_realized {ι : Type*} [Fintype ι] (c : Fin 3) (E : ι → Edge)
    (hdisj : ∀ e e', e ≠ e' → Disjoint (mid (E e)) (seg (E e'))) :
    ∃ w : Controls, (∀ j, ContDiff ℝ 2 (w j)) ∧
      ∀ (r : Realization c w) (e : ι), r.packet (E e).y (E e).v 1 =
        FiniteRootWordControls.word c (E e).roots (E e).rates := by
  choose χ hχ hone hzero using bump_exists E hdisj
  refine ⟨controls E χ, fun j => ?_, fun r e => ?_⟩
  · unfold controls
    exact ContDiff.sum fun e _ => (hχ e).smul
      (FiniteRootWordControls.controls_c2 (E e).f ((E e).f (E e).y) (E e).roots (E e).rates j)
  · rw [EdgeLocality.edge_local c r
      (realized c _ (FiniteRootWordControls.controls_c2 (E e).f ((E e).f (E e).y)
        (E e).roots (E e).rates)) (E e).y (E e).v fun t ht =>
          packetA_congr c _ _ fun j => agree E χ hone hzero e t ht j]
    exact FiniteRootWordControls.word_link c _ _ _ _ _ _ _ (E e).hv rfl

end E8Action.FiniteConfigurationControls
