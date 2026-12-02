import PMAction.MassCurrency
import PMAction.OtherWallFlipEvent
import Mathlib.Analysis.Matrix.Spectrum

/-!
# One-type light spectrum and conditional universality

The operator is the existing `DetunedWire.detunedWireOperator`, with reference
carriers (K,s,c) and other-wall carriers (K,c,s). `wire true` reverses the cyclic
arrows in the same weight order; it does not transpose the full operator word.
Economy resonance is d^3 = -K*c*s. Equal carrier norms k > 0 and |d|=t*k fix
|K|=t^3*k. The exact Gram characteristic polynomials below prove the squared
singular spectra; masses are nonnegative and ordered. The zero root is exact.
No phase-free or real-carrier assumption is used. Both carrier phases and all
cube-root branches leave these spectra unchanged.

In the forward orientation m2*m3=k^4*t^2*(t^4+t^2+1) and
m2^2+m3^2=k^4*(t^8+2*t^6+2*t^2+1). For t >= 2,
1 <= m2/|d|^2 <= 1+1/t^2, and the error of m3/|d|^2 from t^2+1 lies
between -1/t^2 and zero. `SpeciesBlindFlip` is a named extra premise for
second-generation universality; the typed placement does not derive it.

The proposed reversed formula m3=|d|^2*(t^4+1/2) is false, already at t=2.
`reversed_exact_counterexample` excludes its proposed squared singular value.
The true reversed spectrum uses `reverseTrace` and `reverseProductSq`.
Its scaled small mass m2*t/|d|^2 tends to one, while m3/(|d|^2*t^4) tends
to one. The hierarchy exponents are two and five (`hierarchy_laws`).

Physical interpretation still needs SameIncidence, identification with this
first-order light operator, its coherent stationary pricing contract, the
swap-times-exchange carrier symmetry, and an orientation for each type.
These are supplied inputs, not consequences of the polynomial calculation.
The scalar crossing normalization is the one in `DetunedWire`; type-dependent
crossings change the physical conversion. Which types use which orientation
remains open; the conjugate up-type link is a candidate reason they may differ.
-/

noncomputable section
namespace PMKAutomaton.LightSpectrum
open Matrix PMAction PMAction.CyclicSeesaw Polynomial
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def wire (rev : Bool) (d K s c : ℂ) : Mat :=
 if rev then diagonal ![K,s,c] * (ReferenceWallRotation.X d ![K,c,s])ᵀ
 else DetunedWire.detunedWireOperator d ![K,s,c] ![K,c,s]

def gram (M : Mat) : Mat := M*Mᴴ

def e1 (G : Mat) := G 0 0+G 1 1+G 2 2

def e2 (G : Mat) := G 0 0*G 1 1+G 0 0*G 2 2+G 1 1*G 2 2-
 G 0 1*G 1 0-G 0 2*G 2 0-G 1 2*G 2 1

theorem polynomial (G : Mat) :
 G.charpoly=X^3-C (e1 G)*X^2+C (e2 G)*X-C G.det := by
 simp [Matrix.charpoly,Matrix.det_fin_three,Matrix.charmatrix,e1,e2,Matrix.scalar,Matrix.diagonal_apply]
 <;> ring

theorem norm_pair (z : ℂ) : star z*z=((‖z‖^2:ℝ):ℂ) := by
 simp [Complex.star_def,Complex.conj_mul']

-- Universal formula: phase independence already holds in the first two coefficients.
theorem invariants (rev : Bool) (d K s c : ℂ) :
 e1 (gram (wire rev d K s c))=
   (if rev then (star K*K)*(star d*d)+(star K*K)^2+
     (star s*s)*(star d*d)+2*(star s*s)*(star c*c)+(star c*c)*(star d*d)
    else (star K*K)*(star d*d)+(star K*K)*(star s*s)+(star K*K)*(star s*s)+
     (star s*s)*(star d*d)+(star c*c)^2+(star c*c)*(star d*d)) ∧
 e2 (gram (wire rev d K s c))=
   (if rev then
      2*(star K*K)^2*(star s*s)*(star c*c)+
      (star K*K)^2*(star c*c)*(star d*d)+
      (star K*K)*(star s*s)*(star c*c)*(star d*d)+
      (star K*K)*(star s*s)*(star d*d)^2+
      (star K*K)*(star c*c)*(star d*d)^2+
      (star s*s)^2*(star c*c)^2+
      (star s*s)^2*(star c*c)*(star d*d)+
      (star s*s)*(star c*c)*(star d*d)^2
    else
      (star K*K)^2*(star s*s)^2+
      (star K*K)*(star c*c)^2*(star d*d)+
      2*(star K*K)*(star c*c)^2*(star s*s)+
      (star K*K)*(star c*c)*(star d*d)^2+
      (star K*K)*(star c*c)*(star d*d)*(star s*s)+
      (star K*K)*(star d*d)^2*(star s*s)+
      (star K*K)*(star d*d)*(star s*s)^2+
      (star c*c)*(star d*d)^2*(star s*s)) := by
 cases rev <;> constructor <;>
  simp [e1,e2,gram,wire,DetunedWire.detunedWireOperator,DetunedWire.shift,
   ReferenceWallRotation.X,cyc,mul_apply,Fin.sum_univ_three,conjTranspose_apply,diagonal_apply,
   map_mul,map_add,map_neg,map_ofNat] <;> ring

theorem determinant_zero (rev : Bool) (d K s c : ℂ) (hd : d^3= -(K*c*s)) :
 (wire rev d K s c).det=0 := by
 cases rev
 · change (DetunedWire.detunedWireOperator d ![K,s,c] ![K,c,s]).det=0
   rw [DetunedWire.det_detunedWireOperator]
   simp [hd]
 · simp only [wire,if_true,det_mul,det_transpose]
   have h : (ReferenceWallRotation.X d ![K,c,s]).det=0 := by
    simp [ReferenceWallRotation.X,cyc,Matrix.det_fin_three]
    linear_combination hd
   rw [h,mul_zero]

def plusTrace {R : Type*} [CommRing R] (t : R) := t^8+2*t^6+2*t^2+1
def plusProduct {R : Type*} [CommRing R] (t : R) := t^2*(t^4+t^2+1)
def reverseTrace {R : Type*} [CommRing R] (t : R) := t^12+t^8+2*t^2+2
def reverseProductSq {R : Type*} [CommRing R] (t : R) :=
 t^14+2*t^12+2*t^10+t^8+t^4+t^2+1

theorem heavy_norm (d K s c : ℂ) (k t : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s)) :
 ‖K‖=t^3*k := by
 have h := congrArg norm hd
 simp only [norm_pow,norm_neg,norm_mul,hs,hc,hdn] at h
 apply (mul_right_cancel₀ (pow_ne_zero 2 hk.ne'))
 nlinarith [h]

theorem scaled_invariants (rev : Bool) (d K s c : ℂ) (k t : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s)) :
 e1 (gram (wire rev d K s c))=
   ((k^4*(if rev then reverseTrace t else plusTrace t):ℝ):ℂ) ∧
 e2 (gram (wire rev d K s c))=
   ((k^8*(if rev then reverseProductSq t else (plusProduct t)^2):ℝ):ℂ) := by
 have hK := heavy_norm d K s c k t hk hs hc hdn hd
 have h := invariants rev d K s c
 simp only [norm_pair,hs,hc,hdn,hK] at h
 cases rev <;> constructor
 all_goals first | rw [h.1] | rw [h.2]
 all_goals norm_num [plusTrace,plusProduct,reverseTrace,reverseProductSq] <;> push_cast <;> ring

theorem gram_det_zero (rev : Bool) (d K s c : ℂ) (hd : d^3= -(K*c*s)) :
 (gram (wire rev d K s c)).det=0 := by
 rw [gram,det_mul,determinant_zero rev d K s c hd,zero_mul]

/-- Positive solution of z(z+b)=p. -/
def smallRoot (b p : ℝ) := (Real.sqrt (b^2+4*p)-b)/2

theorem smallRoot_data (b p : ℝ) (hb : 0≤b) (hp : 0≤p) :
 0≤smallRoot b p ∧ (smallRoot b p)^2+b*smallRoot b p=p := by
 have hr := Real.sq_sqrt (show 0≤b^2+4*p by positivity)
 have hn := Real.sqrt_nonneg (b^2+4*p)
 have hle : b≤Real.sqrt (b^2+4*p) := by nlinarith
 dsimp [smallRoot]
 constructor <;> nlinarith

def plusSmall (k t : ℝ) := k^2*smallRoot |t^4-1| (plusProduct t)
def plusLarge (k t : ℝ) := k^2*(smallRoot |t^4-1| (plusProduct t)+|t^4-1|)

theorem plus_masses (k t : ℝ) :
 0≤plusSmall k t ∧ plusSmall k t≤plusLarge k t ∧
 plusSmall k t*plusLarge k t=k^4*plusProduct t ∧
 (plusSmall k t)^2+(plusLarge k t)^2=k^4*plusTrace t := by
 have hb : 0≤|t^4-1| := abs_nonneg _
 have hp : 0≤plusProduct t := by unfold plusProduct; positivity
 obtain ⟨hn,he⟩ := smallRoot_data |t^4-1| (plusProduct t) hb hp
 refine ⟨by unfold plusSmall; positivity,?_,?_,?_⟩
 · dsimp [plusSmall,plusLarge]; nlinarith [mul_nonneg (sq_nonneg k) hb]
 · dsimp [plusSmall,plusLarge]
   linear_combination k^4*he
 · dsimp [plusSmall,plusLarge]
   have hb2 := sq_abs (t^4-1)
   dsimp [plusProduct,plusTrace] at he ⊢
   linear_combination 2*k^4*he+k^4*hb2

theorem plus_characteristic (d K s c : ℂ) (k t : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s)) :
 (gram (wire false d K s c)).charpoly=
 X*(X-C ((plusSmall k t)^2:ℂ))*(X-C ((plusLarge k t)^2:ℂ)) := by
 obtain ⟨h1,h2⟩ := scaled_invariants false d K s c k t hk hs hc hdn hd
 obtain ⟨_,_,hp,hS⟩ := plus_masses k t
 rw [polynomial,h1,h2,gram_det_zero false d K s c hd]
 simp only [Bool.false_eq_true,ite_false,map_zero,sub_zero]
 have he2 : ((plusSmall k t)^2:ℂ)*((plusLarge k t)^2:ℂ)=
   ((k^8*(plusProduct t)^2:ℝ):ℂ) := by
  have h := congrArg (fun x : ℝ=>(x^2:ℂ)) hp
  push_cast at h ⊢
  linear_combination h
 have he1 : ((k^4*plusTrace t:ℝ):ℂ)=((plusSmall k t)^2:ℂ)+((plusLarge k t)^2:ℂ) := by
  exact_mod_cast hS.symm
 rw [show ((k^4*plusTrace t:ℝ):ℂ)=((plusSmall k t)^2:ℂ)+((plusLarge k t)^2:ℂ) by exact he1,
  show ((k^8*(plusProduct t)^2:ℝ):ℂ)=((plusSmall k t)^2:ℂ)*((plusLarge k t)^2:ℂ) by exact he2.symm]
 simp only [map_add,map_mul]
 ring

/-- The squared singular spectrum is exactly the three displayed roots. -/
theorem plus_spectrum (d K s c : ℂ) (k t x : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s)) :
 Polynomial.IsRoot (gram (wire false d K s c)).charpoly (x:ℂ) ↔
 x=0 ∨ x=(plusSmall k t)^2 ∨ x=(plusLarge k t)^2 := by
 rw [plus_characteristic d K s c k t hk hs hc hdn hd]
 simp only [Polynomial.IsRoot,eval_mul,eval_X,eval_sub,eval_C,mul_eq_zero,sub_eq_zero,← Complex.ofReal_pow,Complex.ofReal_inj,Complex.ofReal_eq_zero,or_assoc]

theorem plus_root_bounds (t : ℝ) (ht : 1≤t) :
 t^2≤smallRoot (t^4-1) (plusProduct t) ∧
 smallRoot (t^4-1) (plusProduct t)≤t^2+1 := by
 have ht0 : 0<t := by linarith
 have hb : 0≤t^4-1 := sub_nonneg.mpr (one_le_pow₀ ht)
 obtain ⟨hn,he⟩ := smallRoot_data (t^4-1) (plusProduct t) hb (by unfold plusProduct; positivity)
 have he' : (smallRoot (t^4-1) (plusProduct t))^2+(t^4-1)*smallRoot (t^4-1) (plusProduct t)=t^2*(t^4+t^2+1) := he
 clear he
 constructor
 · by_contra h
   have hh : 0≤(t^2-smallRoot (t^4-1) (plusProduct t))*
     (t^2+smallRoot (t^4-1) (plusProduct t)+(t^4-1)) :=
    mul_nonneg (by linarith) (by positivity)
   nlinarith
 · by_contra h
   have hh : 0≤(smallRoot (t^4-1) (plusProduct t)-(t^2+1))*
     (smallRoot (t^4-1) (plusProduct t)+(t^2+1)+(t^4-1)) :=
    mul_nonneg (by linarith) (by positivity)
   nlinarith [sq_nonneg (t^2)]

/-- Bounds in units of |delta|^2. Both errors tend to zero; no shared flip
or species identification is used. -/
theorem plus_bounds (k t : ℝ) (hk : 0<k) (ht : 2≤t) :
 1≤plusSmall k t/(t*k)^2 ∧ plusSmall k t/(t*k)^2≤1+1/t^2 ∧
 -(1/t^2)≤plusLarge k t/(t*k)^2-(t^2+1) ∧
 plusLarge k t/(t*k)^2-(t^2+1)≤0 := by
 have ht0 : 0<t := by linarith
 obtain ⟨hl,hu⟩ := plus_root_bounds t (by linarith)
 have he1 : plusSmall k t/(t*k)^2=smallRoot (t^4-1) (plusProduct t)/t^2 := by
  unfold plusSmall
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (show 1≤t by linarith)))]
  field_simp <;> ring
 have he2 : plusLarge k t/(t*k)^2-(t^2+1)=
   (smallRoot (t^4-1) (plusProduct t)-t^2-1)/t^2 := by
  unfold plusLarge
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (show 1≤t by linarith)))]
  field_simp <;> ring
 rw [he1,he2]
 have hp : 0<t^2 := sq_pos_of_pos ht0
 constructor
 · rw [le_div_iff₀ hp]; nlinarith
 constructor
 · rw [div_le_iff₀ hp]; field_simp; nlinarith
 constructor
 · rw [le_div_iff₀ hp]; field_simp; nlinarith
 · rw [div_le_iff₀ hp]; nlinarith

/-- Squared masses from their two invariants. -/
def lowSq (S Q : ℝ) := (S-Real.sqrt (S^2-4*Q))/2
def highSq (S Q : ℝ) := (S+Real.sqrt (S^2-4*Q))/2

theorem quadratic_data (S Q : ℝ) (hS : 0≤S) (hQ : 0≤Q) (hD : 0≤S^2-4*Q) :
 0≤lowSq S Q ∧ lowSq S Q≤highSq S Q ∧
 lowSq S Q+highSq S Q=S ∧ lowSq S Q*highSq S Q=Q := by
 have hr := Real.sq_sqrt hD
 have hn := Real.sqrt_nonneg (S^2-4*Q)
 have hl : Real.sqrt (S^2-4*Q)≤S := by nlinarith
 dsimp [lowSq,highSq]
 constructor
 · linarith
 constructor
 · linarith
 constructor
 · ring
 · nlinarith

def reverseSum (q : ℝ) := q^6+q^4+2*q+2
def reverseProd (q : ℝ) := q^7+2*q^6+2*q^5+q^4+q^2+q+1

theorem reverse_discriminant (q : ℝ) (hq : 0≤q) :
 0≤(reverseSum q)^2-4*reverseProd q := by
 have he : (reverseSum q)^2-4*reverseProd q=
 q*(q-1)^2*(q+1)*(q^8+q^7+4*q^6+4*q^5+8*q^4+8*q^3+8*q^2+4*q+4) := by
  unfold reverseSum reverseProd; ring
 rw [he]; positivity

def reverseSmall (k t : ℝ) := k^2*Real.sqrt (lowSq (reverseSum (t^2)) (reverseProd (t^2)))
def reverseLarge (k t : ℝ) := k^2*Real.sqrt (highSq (reverseSum (t^2)) (reverseProd (t^2)))

theorem reverse_masses (k t : ℝ) :
 0≤reverseSmall k t ∧ reverseSmall k t≤reverseLarge k t ∧
 (reverseSmall k t)^2*(reverseLarge k t)^2=k^8*reverseProductSq t ∧
 (reverseSmall k t)^2+(reverseLarge k t)^2=k^4*reverseTrace t := by
 have hS : 0≤reverseSum (t^2) := by unfold reverseSum; positivity
 have hQ : 0≤reverseProd (t^2) := by unfold reverseProd; positivity
 obtain ⟨hl,ho,hs,hp⟩ := quadratic_data _ _ hS hQ (reverse_discriminant _ (sq_nonneg t))
 have hh : 0≤highSq (reverseSum (t^2)) (reverseProd (t^2)) := hl.trans ho
 have hls := Real.sq_sqrt hl
 have hhs := Real.sq_sqrt hh
 refine ⟨by unfold reverseSmall; positivity,?_,?_,?_⟩
 · unfold reverseSmall reverseLarge
   exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ho) (sq_nonneg k)
 · unfold reverseSmall reverseLarge
   simp only [mul_pow,hls,hhs]
   have he : reverseProd (t^2)=reverseProductSq t := by unfold reverseProd reverseProductSq; ring
   calc
    _=k^8*(lowSq (reverseSum (t^2)) (reverseProd (t^2))*highSq (reverseSum (t^2)) (reverseProd (t^2))) := by ring
    _=k^8*reverseProd (t^2) := by rw [hp]
    _=_ := by rw [he]
 · unfold reverseSmall reverseLarge
   simp only [mul_pow,hls,hhs]
   have he : reverseSum (t^2)=reverseTrace t := by unfold reverseSum reverseTrace; ring
   calc
    _=k^4*(lowSq (reverseSum (t^2)) (reverseProd (t^2))+highSq (reverseSum (t^2)) (reverseProd (t^2))) := by ring
    _=k^4*reverseSum (t^2) := by rw [hs]
    _=_ := by rw [he]

theorem reverse_characteristic (d K s c : ℂ) (k t : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s)) :
 (gram (wire true d K s c)).charpoly=
 X*(X-C ((reverseSmall k t)^2:ℂ))*(X-C ((reverseLarge k t)^2:ℂ)) := by
 obtain ⟨h1,h2⟩ := scaled_invariants true d K s c k t hk hs hc hdn hd
 obtain ⟨_,_,hp,hS⟩ := reverse_masses k t
 rw [polynomial,h1,h2,gram_det_zero true d K s c hd]
 simp only [ite_true,map_zero,sub_zero]
 have he2 : ((k^8*reverseProductSq t:ℝ):ℂ)=((reverseSmall k t)^2:ℂ)*((reverseLarge k t)^2:ℂ) := by
  exact_mod_cast hp.symm
 have he1 : ((k^4*reverseTrace t:ℝ):ℂ)=((reverseSmall k t)^2:ℂ)+((reverseLarge k t)^2:ℂ) := by
  exact_mod_cast hS.symm
 rw [he1,he2]
 simp only [map_add,map_mul]
 ring

/-- The proposed exact large mass fails already at t=2, k=1, K=8,
r_s=r_c=1, delta=-2, on the stated same-order reverse operator. -/
theorem reversed_exact_counterexample :
 (-2:ℂ)^3= -(8*1*1) ∧
 ¬Polynomial.IsRoot (gram (wire true (-2) 8 1 1)).charpoly ((66:ℂ)^2) := by
 constructor
 · norm_num
 · rw [polynomial]
   norm_num [Polynomial.IsRoot,e1,e2,gram,wire,ReferenceWallRotation.X,cyc,
     Matrix.mul_apply,Fin.sum_univ_three,conjTranspose_apply,diagonal_apply,
     Matrix.det_fin_three,map_ofNat]

theorem reverse_squared_bounds (q : ℝ) (hq : 4≤q) :
 q-2≤lowSq (reverseSum q) (reverseProd q) ∧
 lowSq (reverseSum q) (reverseProd q)≤q+4 ∧
 q^6≤highSq (reverseSum q) (reverseProd q) ∧
 highSq (reverseSum q) (reverseProd q)≤q^6+2*q^4 := by
 have hq0 : 0 < q := by linarith
 have hz : 0≤q-4 := by linarith
 obtain ⟨hx,ho,hs,hp⟩ := quadratic_data (reverseSum q) (reverseProd q)
  (by unfold reverseSum; positivity) (by unfold reverseProd; positivity)
  (reverse_discriminant q hq0.le)
 let x := lowSq (reverseSum q) (reverseProd q)
 let y := highSq (reverseSum q) (reverseProd q)
 change 0≤x at hx
 change x≤y at ho
 change x+y=reverseSum q at hs
 change x*y=reverseProd q at hp
 change q-2≤x ∧ x≤q+4 ∧ q^6≤y ∧ y≤q^6+2*q^4
 have cert0 : 0 < -q^12 - q^7 + q^6*(q^6 + q^4 + 2*q + 2) - 2*q^6 - 2*q^5 - q^4 - q^2 - q - 1 := by
  have he : -q^12 - q^7 + q^6*(q^6 + q^4 + 2*q + 2) - 2*q^6 - 2*q^5 - q^4 - q^2 - q - 1=1* (q-4)^10+40* (q-4)^9+720* (q-4)^8+7681* (q-4)^7+53788* (q-4)^6+258382* (q-4)^5+862359* (q-4)^4+1974704* (q-4)^3+2969247* (q-4)^2+2647287* (q-4)+1062635 := by ring
  rw [he]; positivity
 have cert1 : 0 < q^4 - 2*q - 2 := by
  have he : q^4 - 2*q - 2=1* (q-4)^4+16* (q-4)^3+96* (q-4)^2+254* (q-4)+246 := by ring
  rw [he]; positivity
 have cert2 : 0 < -q^7 + q^6*(q + 4) - 2*q^6 - 2*q^5 - q^4 - q^2 - q - 1 := by
  have he : -q^7 + q^6*(q + 4) - 2*q^6 - 2*q^5 - q^4 - q^2 - q - 1=2* (q-4)^6+46* (q-4)^5+439* (q-4)^4+2224* (q-4)^3+6303* (q-4)^2+9463* (q-4)+5867 := by ring
  rw [he]; positivity
 have cert3 : 0 < q^7 - (q - 2)*(q^6 + 2*q^4) := by
  have he : q^7 - (q - 2)*(q^6 + 2*q^4)=2* (q-4)^6+46* (q-4)^5+444* (q-4)^4+2304* (q-4)^3+6784* (q-4)^2+10752* (q-4)+7168 := by ring
  rw [he]; positivity
 have hylo : q^6≤y := by
  by_contra h
  have hh : 0≤(q^6-x)*(q^6-y) := mul_nonneg (by linarith) (by linarith)
  have he : (q^6-x)*(q^6-y)=q^12-reverseSum q*q^6+reverseProd q := by
   linear_combination -q^6*hs+hp
  rw [he] at hh
  dsimp [reverseSum,reverseProd] at hh
  nlinarith [cert0]
 have hyhi : y≤q^6+2*q^4 := by
  dsimp [reverseSum] at hs
  linarith [cert1]
 have hxhi : x≤q+4 := by
  apply (mul_le_mul_iff_left₀ (show 0<q^6 by positivity)).mp
  have hh := mul_le_mul_of_nonneg_left hylo hx
  rw [hp] at hh
  dsimp [reverseProd] at hh
  linarith [cert2]
 have hxlo : q-2≤x := by
  apply (mul_le_mul_iff_left₀ (show 0<q^6+2*q^4 by positivity)).mp
  have hh := mul_le_mul_of_nonneg_left hyhi hx
  rw [hp] at hh
  dsimp [reverseProd] at hh
  nlinarith [cert3,show 0≤2*q^6+2*q^5+q^4+q^2+q+1 by positivity]
 exact ⟨hxlo,hxhi,hylo,hyhi⟩

/-- The reversed law is asymptotic, not the proposed exact half-unit formula.
The scaled small mass tends to one and the large mass grows as t^4 delta^2. -/
theorem reverse_bounds (k t : ℝ) (hk : 0<k) (ht : 2≤t) :
 1-2/t^2≤reverseSmall k t*t/(t*k)^2 ∧
 reverseSmall k t*t/(t*k)^2≤1+2/t^2 ∧
 1≤reverseLarge k t/((t*k)^2*t^4) ∧
 reverseLarge k t/((t*k)^2*t^4)≤1+1/t^4 := by
 have ht0 : 0<t := by linarith
 have hq : 4≤t^2 := by nlinarith
 obtain ⟨hxlo,hxhi,hylo,hyhi⟩ := reverse_squared_bounds (t^2) hq
 let x := lowSq (reverseSum (t^2)) (reverseProd (t^2))
 let y := highSq (reverseSum (t^2)) (reverseProd (t^2))
 change t^2-2≤x at hxlo
 change x≤t^2+4 at hxhi
 have hx : 0≤x := by linarith
 have hy : 0≤y := by change 0≤highSq _ _; exact (by positivity : 0≤(t^2)^6).trans hylo
 have hxs := Real.sq_sqrt hx
 have hys := Real.sq_sqrt hy
 have hxn := Real.sqrt_nonneg x
 have hyn := Real.sqrt_nonneg y
 have hxmullo := mul_le_mul_of_nonneg_right hxlo (sq_nonneg t)
 have hxmulhi := mul_le_mul_of_nonneg_right hxhi (sq_nonneg t)
 have hxm : (Real.sqrt x*t)^2=x*t^2 := by rw [mul_pow,hxs]
 have hslo : t^2-2≤Real.sqrt x*t := by nlinarith
 have hshi : Real.sqrt x*t≤t^2+2 := by nlinarith
 have hyl : t^6≤Real.sqrt y := by
  change (t^2)^6≤y at hylo
  nlinarith [show 0≤t^6 by positivity]
 have hyh : Real.sqrt y≤t^6+t^2 := by
  change y≤(t^2)^6+2*(t^2)^4 at hyhi
  nlinarith [show 0≤t^6+t^2 by positivity]
 have he1 : reverseSmall k t*t/(t*k)^2=Real.sqrt x*t/t^2 := by
  unfold reverseSmall
  dsimp [x]
  field_simp <;> ring
 have he2 : reverseLarge k t/((t*k)^2*t^4)=Real.sqrt y/t^6 := by
  unfold reverseLarge
  dsimp [y]
  field_simp <;> ring
 rw [he1,he2]
 have ht2 : 0<t^2 := by positivity
 have ht6 : 0<t^6 := by positivity
 constructor
 · rw [le_div_iff₀ ht2]; field_simp; nlinarith
 constructor
 · rw [div_le_iff₀ ht2]; field_simp; nlinarith
 constructor
 · rw [le_div_iff₀ ht6]; simpa using hyl
 · rw [div_le_iff₀ ht6]
   have he : (1+1/t^4)*t^6=t^6+t^2 := by field_simp <;> ring
   rw [he]; exact hyh

/-- This premise says exactly one complex flip serves the selected species.
It is not supplied by type/charge conservation (`SharedFlip`). -/
def SpeciesBlindFlip {I : Type*} (delta : I→ℂ) (shared : ℂ) : Prop := ∀i,delta i=shared

/-- Second-generation universality is conditional on the shared flip, the
forward orientation and each type's stated carrier-exchange spectrum. -/
theorem conditional_universality {I : Type*} (delta : I→ℂ) (shared : ℂ)
 (k t : I→ℝ) (hblind : SpeciesBlindFlip delta shared)
 (hk : ∀i,0<k i) (ht : ∀i,2≤t i) (hd : ∀i,‖delta i‖=t i*k i) :
 ∀i,1≤plusSmall (k i) (t i)/‖shared‖^2 ∧
   plusSmall (k i) (t i)/‖shared‖^2≤1+1/(t i)^2 := by
 intro i
 have he : ‖shared‖=t i*k i := by rw [← hblind i]; exact hd i
 rw [he]
 exact ⟨(plus_bounds (k i) (t i) (hk i) (ht i)).1,
   (plus_bounds (k i) (t i) (hk i) (ht i)).2.1⟩

/-- Both arrow orientations have phase-independent squared spectra under the
stated norms and Economy resonance. This includes all cube-root branches. -/
theorem phase_independent (rev : Bool) (d K s c d' K' s' c' : ℂ) (k t : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s))
 (hs' : ‖s'‖=k) (hc' : ‖c'‖=k) (hdn' : ‖d'‖=t*k) (hd' : d'^3= -(K'*c'*s')) :
 (gram (wire rev d K s c)).charpoly=(gram (wire rev d' K' s' c')).charpoly := by
 obtain ⟨h1,h2⟩ := scaled_invariants rev d K s c k t hk hs hc hdn hd
 obtain ⟨h1',h2'⟩ := scaled_invariants rev d' K' s' c' k t hk hs' hc' hdn' hd'
 rw [polynomial,polynomial,h1,h2,h1',h2',gram_det_zero rev d K s c hd,
   gram_det_zero rev d' K' s' c' hd']

theorem cube_root_norm (d d' a : ℂ) (hd : d^3=a) (hd' : d'^3=a) : ‖d‖=‖d'‖ := by
 apply OtherWallFlipEvent.real_root_unique
 simpa only [norm_pow] using congrArg norm (hd.trans hd'.symm)

open Filter Topology

theorem inverse_power_limit (n : ℕ) (hn : n≠0) :
 Tendsto (fun t : ℝ=>1/t^n) atTop (𝓝 0) := by
 have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow n
 simpa [one_div,← inv_pow,zero_pow hn] using h

theorem plus_small_limit (k : ℝ) (hk : 0<k) :
 Tendsto (fun t=>plusSmall k t/(t*k)^2) atTop (𝓝 1) := by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (show Tendsto (fun t : ℝ=>1+1/t^2) atTop (𝓝 1) by
     simpa using tendsto_const_nhds.add (inverse_power_limit 2 (by decide)))
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (plus_bounds k t hk ht).1
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (plus_bounds k t hk ht).2.1

theorem plus_large_error_limit (k : ℝ) (hk : 0<k) :
 Tendsto (fun t=>plusLarge k t/(t*k)^2-(t^2+1)) atTop (𝓝 0) := by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
   (show Tendsto (fun t : ℝ=> -(1/t^2)) atTop (𝓝 0) by
     simpa using (inverse_power_limit 2 (by decide)).neg) tendsto_const_nhds
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (plus_bounds k t hk ht).2.2.1
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (plus_bounds k t hk ht).2.2.2

theorem reverse_small_limit (k : ℝ) (hk : 0<k) :
 Tendsto (fun t=>reverseSmall k t*t/(t*k)^2) atTop (𝓝 1) := by
 have hi := (inverse_power_limit 2 (by decide)).const_mul 2
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
   (show Tendsto (fun t : ℝ=>1-2/t^2) atTop (𝓝 1) by
     simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hi)
   (show Tendsto (fun t : ℝ=>1+2/t^2) atTop (𝓝 1) by
     simpa [div_eq_mul_inv] using tendsto_const_nhds.add hi)
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (reverse_bounds k t hk ht).1
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (reverse_bounds k t hk ht).2.1

theorem reverse_large_limit (k : ℝ) (hk : 0<k) :
 Tendsto (fun t=>reverseLarge k t/((t*k)^2*t^4)) atTop (𝓝 1) := by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (show Tendsto (fun t : ℝ=>1+1/t^4) atTop (𝓝 1) by
     simpa using tendsto_const_nhds.add (inverse_power_limit 4 (by decide)))
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (reverse_bounds k t hk ht).2.2.1
 · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   exact (reverse_bounds k t hk ht).2.2.2

theorem plus_large_scaled_limit (k : ℝ) (hk : 0<k) :
 Tendsto (fun t=>plusLarge k t/((t*k)^2*t^2)) atTop (𝓝 1) := by
 have h := (((plus_large_error_limit k hk).add_const 1).mul
   (inverse_power_limit 2 (by decide))).const_add 1
 have hh : Tendsto (fun t=>1+(plusLarge k t/(t*k)^2-(t^2+1)+1)*(1/t^2)) atTop (𝓝 1) := by
  simpa using h
 apply hh.congr'
 filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
 have ht0 : 0<t := by linarith
 field_simp <;> ring

/-- The two same-weight orientations have hierarchy exponents two and five.
Whole-word transposition is a different operation and preserves the spectrum. -/
theorem hierarchy_laws (k : ℝ) (hk : 0<k) :
 Tendsto (fun t=>plusLarge k t/plusSmall k t/t^2) atTop (𝓝 1) ∧
 Tendsto (fun t=>reverseLarge k t/reverseSmall k t/t^5) atTop (𝓝 1) := by
 constructor
 · have h := (plus_large_scaled_limit k hk).div (plus_small_limit k hk) (by norm_num)
   have hh : Tendsto (fun t=> (plusLarge k t/((t*k)^2*t^2))/(plusSmall k t/(t*k)^2)) atTop (𝓝 1)  := by
    convert h using 1 <;> norm_num
   apply hh.congr'
   filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   have ht0 : 0<t := by linarith
   have hm : plusSmall k t≠0 := by
    intro hz
    have hb := (plus_bounds k t hk ht).1
    rw [hz,zero_div] at hb
    linarith
   field_simp <;> ring
 · have h := (reverse_large_limit k hk).div (reverse_small_limit k hk) (by norm_num)
   have hh : Tendsto (fun t=> (reverseLarge k t/((t*k)^2*t^4))/(reverseSmall k t*t/(t*k)^2)) atTop (𝓝 1)  := by
    convert h using 1 <;> norm_num
   apply hh.congr'
   filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
   have ht0 : 0<t := by linarith
   have hm : reverseSmall k t≠0 := by
    intro hz
    have hb := (reverse_bounds k t hk ht).1
    have ht2 : 0<t^2 := by positivity
    rw [hz,zero_mul,zero_div] at hb
    have : 2<t^2 := by nlinarith
    have : 0<1-2/t^2 := by rw [sub_pos,div_lt_iff₀ ht2]; linarith
    linarith
   field_simp <;> ring

/-- Compatibility with one flip and freely variable exchange-symmetric
carriers, for the selected orientation. No measured spectrum is fixed here. -/
def Compatible (rev : Bool) (shared : ℂ) (second third : ℝ) : Prop :=
 ∃ k t : ℝ,0<k ∧ 0≤t ∧ ‖shared‖=t*k ∧
   (if rev then reverseSmall k t else plusSmall k t)=second ∧
   (if rev then reverseLarge k t else plusLarge k t)=third

/-- These norm parameters admit actual carriers with the existing swap ×
exchange order and resonance. Thus compatibility is not an arbitrary weight. -/
theorem carriers_for_flip (d : ℂ) (k : ℝ) (hk : 0<k) :
 d^3= -((-d^3/(k:ℂ)^2)*(k:ℂ)*(k:ℂ)) := by
 have hk0 : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
 field_simp <;> ring

/-- Forward t and 1/t have the same delta-normalized spectrum. Reporting a
large-t fit does not select one of these carrier-ratio branches. -/
theorem reciprocal_normalized_invariants (t : ℝ) (ht : t≠0) :
 plusTrace (1/t)/(1/t)^4=plusTrace t/t^4 ∧
 plusProduct (1/t)/(1/t)^4=plusProduct t/t^4 := by
 constructor <;> simp only [plusTrace,plusProduct] <;> field_simp <;> ring

theorem reverse_spectrum (d K s c : ℂ) (k t x : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hdn : ‖d‖=t*k) (hd : d^3= -(K*c*s)) :
 Polynomial.IsRoot (gram (wire true d K s c)).charpoly (x:ℂ) ↔
 x=0 ∨ x=(reverseSmall k t)^2 ∨ x=(reverseLarge k t)^2 := by
 rw [reverse_characteristic d K s c k t hk hs hc hdn hd]
 simp only [Polynomial.IsRoot,eval_mul,eval_X,eval_sub,eval_C,mul_eq_zero,
   sub_eq_zero,← Complex.ofReal_pow,Complex.ofReal_inj,Complex.ofReal_eq_zero,or_assoc]

/-- The forward closed forms in the one canonical event currency. The
positive principal branch is explicit; the coherent-tick and vacuum
identification are not inferred from the singular-value calculation. -/
theorem forward_event_invariants (k t : ℝ)
 (hs : plusSmall k t≤Real.pi) (hl : plusLarge k t≤Real.pi) :
 let a := PMSubstrate.OccupancyCost.massEvents (PMAction.TwoStreamDispersion.restPhase (plusSmall k t))
 let b := PMSubstrate.OccupancyCost.massEvents (PMAction.TwoStreamDispersion.restPhase (plusLarge k t))
 a*b=(PMSubstrate.E8Values.Delta:ℝ)^2*k^4*plusProduct t ∧
 a^2+b^2=(PMSubstrate.E8Values.Delta:ℝ)^2*k^4*plusTrace t := by
 obtain ⟨hn,ho,hp,hS⟩ := plus_masses k t
 dsimp only
 simp only [PMAction.TwoStreamDispersion.restPhase,Real.arccos_cos hn hs,
  Real.arccos_cos (hn.trans ho) hl,PMSubstrate.OccupancyCost.massEvents_eq]
 constructor
 · calc
    _ = (PMSubstrate.E8Values.Delta:ℝ)^2*(plusSmall k t*plusLarge k t) := by ring
    _ = _ := by rw [hp];ring
 · calc
    _ = (PMSubstrate.E8Values.Delta:ℝ)^2*((plusSmall k t)^2+(plusLarge k t)^2) := by ring
    _ = _ := by rw [hS];ring

/-- The reversed orientation uses the same conversion and retains its own
exact invariant polynomial. No orientation is selected by a unit convention. -/
theorem reverse_event_invariants (k t : ℝ)
 (hs : reverseSmall k t≤Real.pi) (hl : reverseLarge k t≤Real.pi) :
 let a := PMSubstrate.OccupancyCost.massEvents (PMAction.TwoStreamDispersion.restPhase (reverseSmall k t))
 let b := PMSubstrate.OccupancyCost.massEvents (PMAction.TwoStreamDispersion.restPhase (reverseLarge k t))
 a^2*b^2=(PMSubstrate.E8Values.Delta:ℝ)^4*k^8*reverseProductSq t ∧
 a^2+b^2=(PMSubstrate.E8Values.Delta:ℝ)^2*k^4*reverseTrace t := by
 obtain ⟨hn,ho,hp,hS⟩ := reverse_masses k t
 dsimp only
 simp only [PMAction.TwoStreamDispersion.restPhase,Real.arccos_cos hn hs,
  Real.arccos_cos (hn.trans ho) hl,PMSubstrate.OccupancyCost.massEvents_eq]
 constructor
 · calc
    _ = (PMSubstrate.E8Values.Delta:ℝ)^4*((reverseSmall k t)^2*(reverseLarge k t)^2) := by ring
    _ = _ := by rw [hp];ring
 · calc
    _ = (PMSubstrate.E8Values.Delta:ℝ)^2*((reverseSmall k t)^2+(reverseLarge k t)^2) := by ring
    _ = _ := by rw [hS];ring

end PMKAutomaton.LightSpectrum
