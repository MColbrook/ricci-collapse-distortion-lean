module

public import RicciVerification.H3CoordinateIdentification
public import RicciVerification.H3TwoLegXChart
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Canonical skew-pair saturation for actual scalar H3 coordinates.

Author: source_inventory Codex AI, exclusively authorized to author this NEW
source-only draft. Prior participation includes CK research, upstream reviews
and separately authored real/phase/X-chart/flag/phase-propagation suppliers.
The author is excluded from independent review of these new bodies. No Lean,
SSH, native check, native log, kernel or Comparator was run by the author.

The explicit bridge and square-root saturation route was proposed by the primary
Codex agent. The actual nonsymmetric multiplication and scalar/finite-Pi
identification retain their separately credited mathematical/primary authorship.
The actual X-chart inverse is a separately attributed prior source_inventory
draft. Canonical real square-root, product topology, homeomorphism, interval,
field and ring APIs retain their pinned Mathlib Apache 2.0 notices, including
Johannes Hoelzl, Mario Carneiro and the original contributors.

The raw group law is (x,y,z)*(X,Y,Z)=(x+X,y+Y,z+Z+xY).
The symmetric central coordinate is z-x*y/2. NO raw-z/symmetric-z identification
is made. The saturation premise explicitly requires TWO DISTINCT ACTUAL points
on a horizontal flow line before concluding the whole line.

Assume the set contains ((t,0),0) for every real t and ((0,s),c) for every
real s, where c is ANY nonzero real number. Their actual bridges have raw value
  ((t*(1-mu),2*c*mu/t),c*(2*mu-mu^2)).
For mu!=1 the two special bridges t=plus or minus 1/(1-mu) lie on one radial horizontal
line through ((0,0),c*mu), and so force that central point. The missing mu=1
point is already on the second original line. Thus the ENTIRE central fibre
is proved, for either sign of c.

A positive real square root then proves membership on the actual nonempty open
region (x*y)*(2*zSym*(1-zSym/c))>0. Its witness is RAW ((1,c),c), whose symmetric
central coordinate is c/2 and whose defining product is c^2/2.

No closedness or accessibility premise is assumed. A two-point saturated set
with a nonempty ordinary interior has flow-invariant interior: a small nonzero
flow time gives a second distinct point in an interior neighborhood, and the
actual polynomial flow homeomorphism sends that neighborhood to an open set.
The actual X-chart inverse reaches any nonzero-X target in two legs; one extra
unit-X leg handles zero total X displacement. This proves the WHOLE set is univ.

Only the CANONICAL pair is normalized here. Sending an arbitrary skew pair to
this pair by an actual contact automorphism remains separate. This theorem
does not derive saturation for essential phases, ambient phase coverage,
classification or the NY estimate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option Elab.async false
open Set Filter
open scoped Topology
namespace RicciVerification.H3CanonicalSkewSaturation
noncomputable section
open H3TwoLeg
attribute [local instance] Classical.propDecidable

def symmetricZ (p : CoordinatePoint) : ℝ := p.2-p.1.1*p.1.2/2

def symmetricPoint (x y z : ℝ) : CoordinatePoint := ((x,y),z+x*y/2)

def centralPoint (z : ℝ) : CoordinatePoint := ((0,0),z)

def xAxis (t : ℝ) : CoordinatePoint := ((t,0),0)

def yAxis (c s : ℝ) : CoordinatePoint := ((0,s),c)

def centralProduct (c z : ℝ) : ℝ := 2*z*(1-z/c)

def bridge (c t mu : ℝ) : CoordinatePoint :=
  ((t*(1-mu),2*c*mu/t),c*(2*mu-mu^2))

/-- Two distinct ACTUAL points, not merely two parameter labels. -/
def HorizontalLineSaturated (G : Set CoordinatePoint) : Prop :=
  ∀(p : CoordinatePoint)(v : Horizontal)(s t : ℝ),
    H3CoordinateIdentification.rightFlow v s p≠
      H3CoordinateIdentification.rightFlow v t p →
    H3CoordinateIdentification.rightFlow v s p∈G →
    H3CoordinateIdentification.rightFlow v t p∈G →
    ∀r : ℝ,H3CoordinateIdentification.rightFlow v r p∈G

theorem flow_formula (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    H3CoordinateIdentification.rightFlow v t p=
      ((p.1.1+t*v.1,p.1.2+t*v.2),
        p.2+(t*v.1)*(t*v.2)/2+p.1.1*(t*v.2)) := by
  simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]

theorem flow_zero (v : Horizontal) (p : CoordinatePoint) :
    H3CoordinateIdentification.rightFlow v 0 p=p := by
  simp only [flow_formula,zero_mul,mul_zero,add_zero,zero_div] <;> rfl

theorem flow_zero_direction (t : ℝ) (p : CoordinatePoint) :
    H3CoordinateIdentification.rightFlow (0,0) t p=p := by
  simp only [flow_formula,mul_zero,add_zero,zero_div] <;> rfl

theorem flow_add (v : Horizontal) (s t : ℝ) (p : CoordinatePoint) :
    H3CoordinateIdentification.rightFlow v s
      (H3CoordinateIdentification.rightFlow v t p)=
        H3CoordinateIdentification.rightFlow v (s+t) p := by
  simp only [flow_formula]
  ext <;> dsimp <;> ring

theorem flow_eq_self_iff (v : Horizontal) (t : ℝ) (p : CoordinatePoint) (ht : t≠0) :
    H3CoordinateIdentification.rightFlow v t p=p ↔ v=(0,0) := by
  constructor
  · intro he
    have hx := congrArg (fun q : CoordinatePoint => q.1.1) he
    have hy := congrArg (fun q : CoordinatePoint => q.1.2) he
    change p.1.1+t*v.1=p.1.1 at hx
    change p.1.2+t*v.2=p.1.2 at hy
    have hx0 : t*v.1=0 := by linarith only [hx]
    have hy0 : t*v.2=0 := by linarith only [hy]
    exact Prod.ext ((mul_eq_zero.mp hx0).resolve_left ht)
      ((mul_eq_zero.mp hy0).resolve_left ht)
  · rintro rfl
    exact flow_zero_direction t p

theorem continuous_flow_space (v : Horizontal) (t : ℝ) :
    Continuous (H3CoordinateIdentification.rightFlow v t) := by
  have h : Continuous (fun p : CoordinatePoint =>
      ((p.1.1+t*v.1,p.1.2+t*v.2),
        p.2+(t*v.1)*(t*v.2)/2+p.1.1*(t*v.2))) := by fun_prop
  have he : H3CoordinateIdentification.rightFlow v t=
      fun p : CoordinatePoint => ((p.1.1+t*v.1,p.1.2+t*v.2),
        p.2+(t*v.1)*(t*v.2)/2+p.1.1*(t*v.2)) := by
    funext p
    exact flow_formula v t p
  rw [he]
  exact h

theorem continuous_flow_time (v : Horizontal) (p : CoordinatePoint) :
    Continuous (fun t : ℝ => H3CoordinateIdentification.rightFlow v t p) := by
  simp only [flow_formula]
  fun_prop

def flowHomeomorph (v : Horizontal) (t : ℝ) : CoordinatePoint ≃ₜ CoordinatePoint where
  toFun := H3CoordinateIdentification.rightFlow v t
  invFun := H3CoordinateIdentification.rightFlow v (-t)
  left_inv := by intro p;rw [flow_add,neg_add_cancel,flow_zero]
  right_inv := by intro p;rw [flow_add,add_neg_cancel,flow_zero]
  continuous_toFun := continuous_flow_space v t
  continuous_invFun := continuous_flow_space v (-t)

/-- A genuine interior point gives a second distinct point at a sufficiently
small nonzero time; no global line-membership premise is inserted. -/
theorem flow_mem_of_mem_interior (G : Set CoordinatePoint)
    (hG : HorizontalLineSaturated G) (p : CoordinatePoint) (hp : p∈interior G)
    (v : Horizontal) (t : ℝ) :
    H3CoordinateIdentification.rightFlow v t p∈G := by
  by_cases hv : v=(0,0)
  · rw [hv,flow_zero_direction]
    exact interior_subset hp
  · have hnb : {r : ℝ | H3CoordinateIdentification.rightFlow v r p∈interior G}∈
        𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage (continuous_flow_time v p)).mem_nhds
        (by change H3CoordinateIdentification.rightFlow v 0 p∈interior G
            rw [flow_zero]
            exact hp)
    obtain ⟨a,b,h0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnb
    let d : ℝ := b/2
    have hd : 0<d := by dsimp only [d];linarith only [h0.2]
    have hdI : d∈Ioo a b := by
      dsimp only [d]
      constructor <;> linarith only [h0.1,h0.2]
    have hne : H3CoordinateIdentification.rightFlow v 0 p≠
        H3CoordinateIdentification.rightFlow v d p := by
      intro he
      have he' : H3CoordinateIdentification.rightFlow v d p=p := by
        rw [flow_zero] at he
        exact he.symm
      exact hv ((flow_eq_self_iff v d p hd.ne').mp he')
    exact hG p v 0 d hne (by rw [flow_zero];exact interior_subset hp)
      (interior_subset (hsub hdI)) t

/-- Fixed actual flows send the entire interior to itself through an OPEN
homeomorphic image, not only to the underlying set. -/
theorem interior_flow_mem (G : Set CoordinatePoint)
    (hG : HorizontalLineSaturated G) (p : CoordinatePoint) (hp : p∈interior G)
    (v : Horizontal) (t : ℝ) :
    H3CoordinateIdentification.rightFlow v t p∈interior G := by
  let e : CoordinatePoint ≃ₜ CoordinatePoint := flowHomeomorph v t
  have hopen : IsOpen (e '' interior G) := e.isOpenMap _ isOpen_interior
  have hsub : e '' interior G⊆G := by
    rintro q ⟨x,hx,rfl⟩
    exact flow_mem_of_mem_interior G hG x hx v t
  have hmem : H3CoordinateIdentification.rightFlow v t p∈e '' interior G :=
    ⟨p,hp,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsub

/-- The ACTUAL X-chart inverse supplies both legs whenever total X is nonzero. -/
theorem exists_two_legs_of_x_ne (p q : CoordinatePoint) (hx : q.1.1-p.1.1≠0) :
    ∃v w : Horizontal,H3CoordinateIdentification.rightFlow w 1
      (H3CoordinateIdentification.rightFlow v 1 p)=q := by
  let p0 : HeisenbergPoint 1 := pointCoordinates.symm p
  let c : CoordinateMarkedEndpoint := (q,0)
  have hc : c∈H3TwoLegXChart.targetPatch p0 := by
    change q.1.1-p.1.1≠0
    exact hx
  let u : Legs := H3TwoLegXChart.coordinateInverse p0 c
  have he := congrArg Prod.fst
    (H3TwoLegXChart.coordinateAugmented_coordinateInverse p0 c hc)
  change pointCoordinates (endpoint p0 u.1 u.2)=q at he
  refine ⟨u.1,u.2,?_⟩
  have hf : H3CoordinateIdentification.rightFlow u.2 1
      (H3CoordinateIdentification.rightFlow u.1 1 (pointCoordinates p0))=q := by
    rw [←H3CoordinateIdentification.pointCoordinates_endpoint]
    exact he
  simpa only [p0,pointCoordinates.apply_symm_apply] using hf

/-- Explicit two legs, or one unit-X leg and then two, reach every target.
There is no closedness, CC topology or accessibility hypothesis. -/
theorem eq_univ_of_nonempty_interior (G : Set CoordinatePoint)
    (hG : HorizontalLineSaturated G) (hI : (interior G).Nonempty) : G=univ := by
  obtain ⟨p,hp⟩ := hI
  apply Set.eq_univ_iff_forall.mpr
  intro q
  by_cases hx : q.1.1=p.1.1
  · let p1 : CoordinatePoint := H3CoordinateIdentification.rightFlow (1,0) 1 p
    have hp1 : p1∈interior G := interior_flow_mem G hG p hp (1,0) 1
    have hp1x : p1.1.1=p.1.1+1 := by
      dsimp only [p1]
      rw [flow_formula]
      simp
    have hne : q.1.1-p1.1.1≠0 := by
      rw [hp1x,hx]
      norm_num
    obtain ⟨v,w,he⟩ := exists_two_legs_of_x_ne p1 q hne
    rw [←he]
    exact interior_subset (interior_flow_mem G hG _ (interior_flow_mem G hG p1 hp1 v 1) w 1)
  · obtain ⟨v,w,he⟩ := exists_two_legs_of_x_ne p q (sub_ne_zero.mpr hx)
    rw [←he]
    exact interior_subset (interior_flow_mem G hG _ (interior_flow_mem G hG p hp v 1) w 1)

theorem symmetricZ_symmetricPoint (x y z : ℝ) :
    symmetricZ (symmetricPoint x y z)=z := by
  dsimp only [symmetricZ,symmetricPoint]
  ring

theorem symmetricPoint_reconstruct (p : CoordinatePoint) :
    symmetricPoint p.1.1 p.1.2 (symmetricZ p)=p := by
  ext <;> dsimp only [symmetricPoint,symmetricZ] <;> ring

theorem radial_flow (x y z t : ℝ) :
    H3CoordinateIdentification.rightFlow (x,y) t (centralPoint z)=
      symmetricPoint (t*x) (t*y) z := by
  rw [flow_formula]
  ext <;> dsimp only [centralPoint,symmetricPoint] <;> ring

theorem bridge_flow (c t mu : ℝ) (ht : t≠0) :
    bridge c t mu=
      H3CoordinateIdentification.rightFlow (-t,2*c/t) mu (xAxis t) := by
  rw [flow_formula]
  ext <;> dsimp only [bridge,xAxis] <;> field_simp [ht] <;> ring

theorem bridge_zero (c t : ℝ) : bridge c t 0=xAxis t := by
  ext <;> simp [bridge,xAxis]

theorem bridge_one (c t : ℝ) : bridge c t 1=yAxis c (2*c/t) := by
  ext <;> simp [bridge,yAxis] <;> ring

theorem bridge_mem (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (c : ℝ) (hX : ∀t : ℝ,xAxis t∈G) (hY : ∀s : ℝ,yAxis c s∈G)
    (t mu : ℝ) (ht : t≠0) : bridge c t mu∈G := by
  let v : Horizontal := (-t,2*c/t)
  have h0 : H3CoordinateIdentification.rightFlow v 0 (xAxis t)=xAxis t := flow_zero v _
  have h1 : H3CoordinateIdentification.rightFlow v 1 (xAxis t)=yAxis c (2*c/t) := by
    rw [←bridge_flow c t 1 ht,bridge_one]
  have hne : H3CoordinateIdentification.rightFlow v 0 (xAxis t)≠
      H3CoordinateIdentification.rightFlow v 1 (xAxis t) := by
    rw [h0,h1]
    intro he
    have hx := congrArg (fun p : CoordinatePoint => p.1.1) he
    exact ht hx
  have hm := hG (xAxis t) v 0 1 hne (by rw [h0];exact hX t)
    (by rw [h1];exact hY (2*c/t)) mu
  rw [←bridge_flow c t mu ht] at hm
  exact hm

/-- The bridge-product condition is proved and used in raw coordinates.
No equality between raw z and symmetric z is substituted. -/
theorem bridge_eq_symmetricPoint (c mu X Y : ℝ) (hmu : mu≠1) (hX : X≠0)
    (hprod : X*Y=2*c*mu*(1-mu)) :
    bridge c (X/(1-mu)) mu=symmetricPoint X Y (c*mu) := by
  have hd : 1-mu≠0 := sub_ne_zero.mpr (Ne.symm hmu)
  have ht : X/(1-mu)≠0 := div_ne_zero hX hd
  have htx : (X/(1-mu))*(1-mu)=X := div_mul_cancel₀ X hd
  have hty : (X/(1-mu))*Y=2*c*mu := by
    apply mul_right_cancel₀ hd
    calc
      ((X/(1-mu))*Y)*(1-mu)=((X/(1-mu))*(1-mu))*Y := by ring
      _ = X*Y := by rw [htx]
      _ = (2*c*mu)*(1-mu) := hprod
  have hy : (2*c*mu)/(X/(1-mu))=Y := (div_eq_iff ht).mpr (by
    calc
      2*c*mu=(X/(1-mu))*Y := hty.symm
      _ = Y*(X/(1-mu)) := mul_comm _ _)
  apply Prod.ext
  · exact Prod.ext htx hy
  · change c*(2*mu-mu^2)=c*mu+X*Y/2
    rw [hprod]
    ring

theorem positive_bridge_radial (c mu : ℝ) (hmu : mu≠1) :
    bridge c (1/(1-mu)) mu=
      H3CoordinateIdentification.rightFlow (1,2*c*mu*(1-mu)) 1
        (centralPoint (c*mu)) := by
  rw [radial_flow]
  simpa only [one_mul] using bridge_eq_symmetricPoint c mu 1 (2*c*mu*(1-mu))
    hmu (by norm_num) (by ring)

theorem negative_bridge_radial (c mu : ℝ) (hmu : mu≠1) :
    bridge c ((-1)/(1-mu)) mu=
      H3CoordinateIdentification.rightFlow (1,2*c*mu*(1-mu)) (-1)
        (centralPoint (c*mu)) := by
  rw [radial_flow]
  simpa only [neg_one_mul] using bridge_eq_symmetricPoint c mu (-1) (-(2*c*mu*(1-mu)))
    hmu (by norm_num) (by ring)

theorem central_multiple_mem (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (c : ℝ) (hX : ∀t : ℝ,xAxis t∈G) (hY : ∀s : ℝ,yAxis c s∈G)
    (mu : ℝ) : centralPoint (c*mu)∈G := by
  by_cases hmu : mu=1
  · subst mu
    simpa only [mul_one,yAxis,centralPoint] using hY 0
  · have hd : 1-mu≠0 := sub_ne_zero.mpr (Ne.symm hmu)
    have hp := bridge_mem G hG c hX hY (1/(1-mu)) mu (div_ne_zero one_ne_zero hd)
    have hn := bridge_mem G hG c hX hY ((-1)/(1-mu)) mu
      (div_ne_zero (by norm_num : (-1 : ℝ)≠0) hd)
    rw [positive_bridge_radial c mu hmu] at hp
    rw [negative_bridge_radial c mu hmu] at hn
    let v : Horizontal := (1,2*c*mu*(1-mu))
    have hne : H3CoordinateIdentification.rightFlow v 1 (centralPoint (c*mu))≠
        H3CoordinateIdentification.rightFlow v (-1) (centralPoint (c*mu)) := by
      intro he
      have hx := congrArg (fun p : CoordinatePoint => p.1.1) he
      norm_num [flow_formula,centralPoint,v] at hx
    have h0 := hG (centralPoint (c*mu)) v 1 (-1) hne hp hn 0
    simpa only [flow_zero] using h0

theorem central_fibre_mem (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (c : ℝ) (hc : c≠0) (hX : ∀t : ℝ,xAxis t∈G) (hY : ∀s : ℝ,yAxis c s∈G)
    (z : ℝ) : centralPoint z∈G := by
  have hm := central_multiple_mem G hG c hX hY (z/c)
  have he : c*(z/c)=z := by field_simp [hc] <;> ring
  simpa only [he] using hm

def openRegion (c : ℝ) : Set CoordinatePoint :=
  {p | 0<(p.1.1*p.1.2)*centralProduct c (symmetricZ p)}

theorem openRegion_isOpen (c : ℝ) : IsOpen (openRegion c) := by
  have hf : Continuous (fun p : CoordinatePoint =>
      (p.1.1*p.1.2)*centralProduct c (symmetricZ p)) := by
    unfold centralProduct symmetricZ
    fun_prop
  exact isOpen_lt continuous_const hf

theorem openRegion_nonempty (c : ℝ) (hc : c≠0) : (openRegion c).Nonempty := by
  refine ⟨symmetricPoint 1 c (c/2),?_⟩
  change 0<(1*c)*centralProduct c (symmetricZ (symmetricPoint 1 c (c/2)))
  rw [symmetricZ_symmetricPoint]
  have he : (c/2)/c=(1/2 : ℝ) := by field_simp [hc] <;> ring
  unfold centralProduct
  rw [he]
  have hc2 : 0<c*c := mul_self_pos.mpr hc
  nlinarith only [hc2]

/-- Positive square root produces a real bridge on the same radial horizontal
line. There is no sign restriction on c, x*y or the symmetric central value. -/
theorem openRegion_subset (G : Set CoordinatePoint) (hG : HorizontalLineSaturated G)
    (c : ℝ) (hc : c≠0) (hX : ∀t : ℝ,xAxis t∈G) (hY : ∀s : ℝ,yAxis c s∈G) :
    openRegion c⊆G := by
  intro p hp
  let x : ℝ := p.1.1
  let y : ℝ := p.1.2
  let z : ℝ := symmetricZ p
  let D : ℝ := centralProduct c z
  let mu : ℝ := z/c
  have hpos : 0<(x*y)*D := hp
  have hxy : x*y≠0 := by
    intro he
    rw [he,zero_mul] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have hD : D≠0 := by
    intro he
    rw [he,mul_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have hx : x≠0 := by
    intro he
    exact hxy (by rw [he,zero_mul])
  have hratio : 0<D/(x*y) := by
    rcases mul_pos_iff.mp hpos with h | h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  let s : ℝ := Real.sqrt (D/(x*y))
  have hs : 0<s := Real.sqrt_pos.mpr hratio
  have hs2 : s^2=D/(x*y) := Real.sq_sqrt hratio.le
  have hscale : s^2*(x*y)=D := by
    rw [hs2]
    exact div_mul_cancel₀ D hxy
  have hcMu : c*mu=z := by dsimp only [mu];field_simp [hc] <;> ring
  have hmu : mu≠1 := by
    intro he
    apply hD
    change 2*z*(1-mu)=0
    rw [he]
    ring
  have hd : 1-mu≠0 := sub_ne_zero.mpr (Ne.symm hmu)
  have hDprod : D=2*c*mu*(1-mu) := by
    change 2*z*(1-mu)=2*c*mu*(1-mu)
    rw [←hcMu]
    ring
  have hprod : (s*x)*(s*y)=2*c*mu*(1-mu) := by
    calc
      (s*x)*(s*y)=s^2*(x*y) := by ring
      _ = D := hscale
      _ = 2*c*mu*(1-mu) := hDprod
  have hsx : s*x≠0 := mul_ne_zero hs.ne' hx
  have hbridge := bridge_mem G hG c hX hY ((s*x)/(1-mu)) mu (div_ne_zero hsx hd)
  rw [bridge_eq_symmetricPoint c mu (s*x) (s*y) hmu hsx hprod] at hbridge
  have hB : symmetricPoint (s*x) (s*y) z∈G := by
    simpa only [hcMu] using hbridge
  have hBflow : H3CoordinateIdentification.rightFlow (x,y) s (centralPoint z)∈G := by
    rw [radial_flow]
    exact hB
  have hne : H3CoordinateIdentification.rightFlow (x,y) 0 (centralPoint z)≠
      H3CoordinateIdentification.rightFlow (x,y) s (centralPoint z) := by
    intro he
    have hxx := congrArg (fun q : CoordinatePoint => q.1.1) he
    rw [flow_zero,radial_flow] at hxx
    change 0=s*x at hxx
    exact hsx hxx.symm
  have hout := hG (centralPoint z) (x,y) 0 s hne
    (by rw [flow_zero];exact central_fibre_mem G hG c hc hX hY z) hBflow 1
  have hraw : symmetricPoint x y z∈G := by
    simpa only [radial_flow,one_mul] using hout
  simpa only [x,y,z,symmetricPoint_reconstruct] using hraw

/-- COMPLETE canonical skew-pair saturation: the conclusion is the ENTIRE H3
coordinate space, not merely a fibre or open region. -/
theorem canonical_skew_saturation (G : Set CoordinatePoint)
    (hG : HorizontalLineSaturated G) (c : ℝ) (hc : c≠0)
    (hX : ∀t : ℝ,xAxis t∈G) (hY : ∀s : ℝ,yAxis c s∈G) : G=univ := by
  obtain ⟨p,hp⟩ := openRegion_nonempty c hc
  have hsub : openRegion c⊆G := openRegion_subset G hG c hc hX hY
  have hpI : p∈interior G := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((openRegion_isOpen c).mem_nhds hp) hsub
  exact eq_univ_of_nonempty_interior G hG ⟨p,hpI⟩

end
end RicciVerification.H3CanonicalSkewSaturation

#print axioms RicciVerification.H3CanonicalSkewSaturation.symmetricZ
#print axioms RicciVerification.H3CanonicalSkewSaturation.symmetricPoint
#print axioms RicciVerification.H3CanonicalSkewSaturation.centralPoint
#print axioms RicciVerification.H3CanonicalSkewSaturation.xAxis
#print axioms RicciVerification.H3CanonicalSkewSaturation.yAxis
#print axioms RicciVerification.H3CanonicalSkewSaturation.centralProduct
#print axioms RicciVerification.H3CanonicalSkewSaturation.bridge
#print axioms RicciVerification.H3CanonicalSkewSaturation.HorizontalLineSaturated
#print axioms RicciVerification.H3CanonicalSkewSaturation.flow_formula
#print axioms RicciVerification.H3CanonicalSkewSaturation.flow_zero
#print axioms RicciVerification.H3CanonicalSkewSaturation.flow_zero_direction
#print axioms RicciVerification.H3CanonicalSkewSaturation.flow_add
#print axioms RicciVerification.H3CanonicalSkewSaturation.flow_eq_self_iff
#print axioms RicciVerification.H3CanonicalSkewSaturation.continuous_flow_space
#print axioms RicciVerification.H3CanonicalSkewSaturation.continuous_flow_time
#print axioms RicciVerification.H3CanonicalSkewSaturation.flowHomeomorph
#print axioms RicciVerification.H3CanonicalSkewSaturation.flow_mem_of_mem_interior
#print axioms RicciVerification.H3CanonicalSkewSaturation.interior_flow_mem
#print axioms RicciVerification.H3CanonicalSkewSaturation.exists_two_legs_of_x_ne
#print axioms RicciVerification.H3CanonicalSkewSaturation.eq_univ_of_nonempty_interior
#print axioms RicciVerification.H3CanonicalSkewSaturation.symmetricZ_symmetricPoint
#print axioms RicciVerification.H3CanonicalSkewSaturation.symmetricPoint_reconstruct
#print axioms RicciVerification.H3CanonicalSkewSaturation.radial_flow
#print axioms RicciVerification.H3CanonicalSkewSaturation.bridge_flow
#print axioms RicciVerification.H3CanonicalSkewSaturation.bridge_zero
#print axioms RicciVerification.H3CanonicalSkewSaturation.bridge_one
#print axioms RicciVerification.H3CanonicalSkewSaturation.bridge_mem
#print axioms RicciVerification.H3CanonicalSkewSaturation.bridge_eq_symmetricPoint
#print axioms RicciVerification.H3CanonicalSkewSaturation.positive_bridge_radial
#print axioms RicciVerification.H3CanonicalSkewSaturation.negative_bridge_radial
#print axioms RicciVerification.H3CanonicalSkewSaturation.central_multiple_mem
#print axioms RicciVerification.H3CanonicalSkewSaturation.central_fibre_mem
#print axioms RicciVerification.H3CanonicalSkewSaturation.openRegion
#print axioms RicciVerification.H3CanonicalSkewSaturation.openRegion_isOpen
#print axioms RicciVerification.H3CanonicalSkewSaturation.openRegion_nonempty
#print axioms RicciVerification.H3CanonicalSkewSaturation.openRegion_subset
#print axioms RicciVerification.H3CanonicalSkewSaturation.canonical_skew_saturation
