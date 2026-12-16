module

public import RicciVerification.L1PolygonCones
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An actual cone-hull graph extension using source real axis polygons.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new source-only draft. Earlier work includes polygon/cone and intrinsic-graph
strategy, planar/vertical-band suppliers, symmetric-coordinate and CK research
and source reviews. The author is excluded from independent body review of
this module. No Lean, native check, SSH, log, kernel or Comparator was run here.

Primary's L1PolygonCones supplies ACTUAL polygon concatenation/reversal, a word
for every real H5 point, the strict positive cone semigroup, positive height
rays and both negative height perturbations. L1RealGraphPolygons and the
separately credited real slicing/perimeter suppliers are reused unchanged.
Canonical conditionally complete order and real-infimum APIs retain
Sebastien Gouezel's 2018 Mathlib Apache 2.0 notice and original contributors.
Canonical set, list, field/order and proof-producing ring interfaces retain
their pinned author/license notices. No abstract graph-extension or CC
identification theorem is assumed.

For arbitrary nonempty S with no ORDERED pair cone incidence, the upper hull
is the actual union of p*C_lam over p in S. Every realSlicePoint section is
upward because increasing its height is actual RIGHT multiplication by
heightAxis. A fixed polygon to its height-zero point, followed by a large
positive height step, proves section nonemptiness. A fixed polygon from that
zero point to a chosen seed, prefixed by a large positive height step,
produces a sufficiently low point with a cone to the seed. Semigroup closure
and the no-incidence premise exclude that point from the hull, giving a
genuine finite lower bound for each section.

The graph height is the actual real infimum. Small RIGHT negative shifts
exclude infimum membership. Therefore hull membership on each section is
exactly f<t. A small LEFT negative shift of a cone between two graph points,
together with a positive height shift of the first point, would force the
second graph point into the hull. This proves ordered-pair cone avoidance.
Reversing an actual polygon pays the opposite sign and gives the full
absolute slope bound. No boundary membership, continuity, measurability or
ambient openness is postulated.

Every prescribed point is interpolated: it is outside the hull, while every
strict positive height shift of it is inside. Restriction to actual lattice
H1 times integer y gives HasRealPolygonSlope, followed by the existing actual
rounded-graph perimeter estimate with unchanged constant and factor
1/(1-lam). This is a conditional extension from explicit cone-free data,
not a claim that all cut pieces have such data, a stopping-time construction,
a corona decomposition, or the NY conclusion.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option Elab.async false
open Set
open scoped BigOperators
namespace RicciVerification.L1PolygonConeGraphExtension
noncomputable section
open L1Perimeter L1PolygonCones Lattice HilbertVertical
attribute [local instance] Classical.propDecidable

def relativePoint (p q : HeisenbergPoint 2) : HeisenbergPoint 2 :=
  heisenbergMul (heisenbergInv p) q

theorem point_mul_relative (p q : HeisenbergPoint 2) :
    heisenbergMul p (relativePoint p q)=q := by
  unfold relativePoint
  rw [←heisenbergMul_assoc,heisenbergMul_inv,heisenbergIdentity_mul]

theorem relativePoint_of_mul (p q g : HeisenbergPoint 2)
    (h : heisenbergMul p g=q) : relativePoint p q=g := by
  rw [←h]
  unfold relativePoint
  rw [←heisenbergMul_assoc,heisenbergInv_mul,heisenbergIdentity_mul]

theorem relativePoint_compose (p q r : HeisenbergPoint 2) :
    heisenbergMul (relativePoint p q) (relativePoint q r)=relativePoint p r := by
  unfold relativePoint
  rw [heisenbergMul_assoc,←heisenbergMul_assoc q (heisenbergInv q) r,
    heisenbergMul_inv,heisenbergIdentity_mul]

theorem relativePoint_inv (p q : HeisenbergPoint 2) :
    heisenbergInv (relativePoint p q)=relativePoint q p := by
  have hprod :
      heisenbergMul (relativePoint p q) (relativePoint q p)=heisenbergIdentity 2 := by
    rw [relativePoint_compose]
    exact heisenbergInv_mul p
  calc
    _=heisenbergMul (heisenbergInv (relativePoint p q)) (heisenbergIdentity 2) :=
      (heisenbergMul_identity _).symm
    _=heisenbergMul (heisenbergInv (relativePoint p q))
        (heisenbergMul (relativePoint p q) (relativePoint q p)) :=
      congrArg (heisenbergMul (heisenbergInv (relativePoint p q))) hprod.symm
    _=_ := by
      rw [←heisenbergMul_assoc,heisenbergInv_mul,heisenbergIdentity_mul]

theorem relativePoint_height (p q : HeisenbergPoint 2) :
    (relativePoint p q).x (1 : Fin 2)=q.x (1 : Fin 2)-p.x (1 : Fin 2) := by
  unfold relativePoint
  simp only [heisenbergMul,heisenbergInv]
  ring

def axisWord (t : ℝ) : List (RealHorizontalStep 2) := [⟨1,true,t⟩]

theorem axisWord_evaluate (t : ℝ) :
    realHorizontalEvaluate (axisWord t)=heightAxis t := by
  simp only [axisWord,realHorizontalEvaluate,RealHorizontalStep.value,
    ite_true,heisenbergMul_identity,heightAxis]

theorem axisWord_cost (t : ℝ) : realHorizontalCost (axisWord t)=|t| := by
  simp only [axisWord,realHorizontalCost,add_zero]

theorem slice_shift (h : HeisenbergPoint 1) (y t u : ℝ) :
    heisenbergMul (realSlicePoint h y t) (heightAxis u)=realSlicePoint h y (t+u) := by
  exact realSlicePoint_mul_xAxis h y t u

theorem relative_slice_shift (p : HeisenbergPoint 2)
    (h : HeisenbergPoint 1) (y t u : ℝ) :
    relativePoint p (realSlicePoint h y (t+u))=
      heisenbergMul (relativePoint p (realSlicePoint h y t)) (heightAxis u) := by
  unfold relativePoint
  rw [←slice_shift h y t u]
  exact (heisenbergMul_assoc _ _ _).symm

def ConeFree (lam : ℝ) (S : Set (HeisenbergPoint 2)) : Prop :=
  ∀p∈S,∀q∈S,¬PositiveCone lam (relativePoint p q)

def upperHull (lam : ℝ) (S : Set (HeisenbergPoint 2)) : Set (HeisenbergPoint 2) :=
  {q | ∃p∈S,PositiveCone lam (relativePoint p q)}

theorem upperHull_rightCone {lam : ℝ} {S : Set (HeisenbergPoint 2)}
    {q c : HeisenbergPoint 2} (hq : q∈upperHull lam S) (hc : PositiveCone lam c) :
    heisenbergMul q c∈upperHull lam S := by
  obtain ⟨p,hp,hpq⟩ := hq
  refine ⟨p,hp,?_⟩
  change PositiveCone lam (heisenbergMul (heisenbergInv p) (heisenbergMul q c))
  rw [←heisenbergMul_assoc]
  exact positiveCone_mul hpq hc

theorem upperHull_not_seed {lam : ℝ} {S : Set (HeisenbergPoint 2)}
    (hfree : ConeFree lam S) {p : HeisenbergPoint 2} (hp : p∈S) :
    p∉upperHull lam S := by
  rintro ⟨q,hq,hqp⟩
  exact hfree q hq p hp hqp

theorem upperHull_not_of_cone_to_seed {lam : ℝ} {S : Set (HeisenbergPoint 2)}
    (hfree : ConeFree lam S) {p q : HeisenbergPoint 2} (hp : p∈S)
    (hqp : PositiveCone lam (relativePoint q p)) : q∉upperHull lam S := by
  rintro ⟨s,hs,hsq⟩
  have hsp := positiveCone_mul hsq hqp
  rw [relativePoint_compose] at hsp
  exact hfree s hs p hp hsp

theorem seed_positive_axis_mem {lam e : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} {p : HeisenbergPoint 2}
    (hp : p∈S) (he : 0<e) : heisenbergMul p (heightAxis e)∈upperHull lam S := by
  refine ⟨p,hp,?_⟩
  rw [relativePoint_of_mul p (heisenbergMul p (heightAxis e)) (heightAxis e) rfl]
  exact heightAxis_mem_positiveCone hlam0 hlam he

def upperSection (lam : ℝ) (S : Set (HeisenbergPoint 2))
    (h : HeisenbergPoint 1) (y : ℝ) : Set ℝ :=
  {t | realSlicePoint h y t∈upperHull lam S}

theorem upperSection_upward {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} {h : HeisenbergPoint 1} {y s t : ℝ}
    (hs : s∈upperSection lam S h y) (hst : s≤t) :
    t∈upperSection lam S h y := by
  rcases lt_or_eq_of_le hst with hlt|rfl
  · have hu := upperHull_rightCone hs
      (heightAxis_mem_positiveCone hlam0 hlam (sub_pos.mpr hlt))
    rw [slice_shift,show s+(t-s)=t by ring] at hu
    exact hu
  · exact hs

/-- Fixed-word completeness plus a large positive axis tail, with cost C+t. -/
theorem upperSection_nonempty {lam : ℝ} (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty)
    (h : HeisenbergPoint 1) (y : ℝ) : (upperSection lam S h y).Nonempty := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨w,hw⟩ := every_point_has_word (relativePoint p (realSlicePoint h y 0))
  let C : ℝ := realHorizontalCost w
  let t : ℝ := (|lam*C+p.x (1 : Fin 2)|+1)/(1-lam)
  have hden : 0<1-lam := sub_pos.mpr hlam
  have ht : 0<t := by
    dsimp only [t]
    apply div_pos _ hden
    have habs := abs_nonneg (lam*C+p.x (1 : Fin 2))
    linarith only [habs]
  have he : t*(1-lam)=|lam*C+p.x (1 : Fin 2)|+1 := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hden.ne']
  have hineq : lam*(C+t)<t-p.x (1 : Fin 2) := by
    have ha := le_abs_self (lam*C+p.x (1 : Fin 2))
    nlinarith only [he,ha]
  refine ⟨t,p,hp,w++axisWord t,?_,?_⟩
  · rw [L1PolygonCones.evaluate_append,hw,axisWord_evaluate]
    unfold relativePoint
    rw [heisenbergMul_assoc,slice_shift,zero_add]
  · rw [cost_append,axisWord_cost,abs_of_pos ht,relativePoint_height]
    change lam*(realHorizontalCost w+t)<t-p.x (1 : Fin 2)
    exact hineq

/-- A low point whose actual relative displacement to the fixed seed is in C. -/
theorem exists_below_cone {lam : ℝ} (hlam : lam<1)
    (p : HeisenbergPoint 2) (h : HeisenbergPoint 1) (y : ℝ) :
    ∃b : ℝ,PositiveCone lam (relativePoint (realSlicePoint h y b) p) := by
  obtain ⟨w,hw⟩ := every_point_has_word (relativePoint (realSlicePoint h y 0) p)
  let C : ℝ := realHorizontalCost w
  let t : ℝ := (|lam*C-p.x (1 : Fin 2)|+1)/(1-lam)
  have hden : 0<1-lam := sub_pos.mpr hlam
  have ht : 0<t := by
    dsimp only [t]
    apply div_pos _ hden
    have habs := abs_nonneg (lam*C-p.x (1 : Fin 2))
    linarith only [habs]
  have he : t*(1-lam)=|lam*C-p.x (1 : Fin 2)|+1 := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hden.ne']
  have hineq : lam*(t+C)<p.x (1 : Fin 2)+t := by
    have ha := le_abs_self (lam*C-p.x (1 : Fin 2))
    nlinarith only [he,ha]
  refine ⟨-t,axisWord t++w,?_,?_⟩
  · have hstart :
        heisenbergMul (realSlicePoint h y (-t))
          (realHorizontalEvaluate (axisWord t++w))=p := by
      rw [L1PolygonCones.evaluate_append,axisWord_evaluate,hw,←heisenbergMul_assoc,slice_shift,
        show -t+t=0 by ring]
      exact point_mul_relative (realSlicePoint h y 0) p
    exact (relativePoint_of_mul (realSlicePoint h y (-t)) p _ hstart).symm
  · rw [cost_append,axisWord_cost,abs_of_pos ht,relativePoint_height]
    change lam*(t+realHorizontalCost w)<p.x (1 : Fin 2)-(-t)
    nlinarith only [hineq]

theorem upperSection_bddBelow {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (h : HeisenbergPoint 1) (y : ℝ) : BddBelow (upperSection lam S h y) := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨b,hb⟩ := exists_below_cone hlam p h y
  have hnot : realSlicePoint h y b∉upperHull lam S :=
    upperHull_not_of_cone_to_seed hfree hp hb
  refine ⟨b,?_⟩
  intro t ht
  by_contra hle
  have htb : t≤b := (lt_of_not_ge hle).le
  exact hnot (upperSection_upward hlam0 hlam ht htb)

def extensionHeight (lam : ℝ) (S : Set (HeisenbergPoint 2))
    (h : HeisenbergPoint 1) (y : ℝ) : ℝ :=
  sInf (upperSection lam S h y)

theorem extensionHeight_not_mem {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (h : HeisenbergPoint 1) (y : ℝ) :
    extensionHeight lam S h y∉upperSection lam S h y := by
  have hb := upperSection_bddBelow hlam0 hlam hne hfree h y
  intro hf
  obtain ⟨p,hp,hc⟩ := hf
  obtain ⟨e,he,hright,_hleft⟩ := positiveCone_small_negative_shifts hlam0 hc
  have hminus : extensionHeight lam S h y-e∈upperSection lam S h y := by
    refine ⟨p,hp,?_⟩
    simpa only [sub_eq_add_neg,relative_slice_shift] using hright
  have hle : extensionHeight lam S h y≤extensionHeight lam S h y-e :=
    csInf_le hb hminus
  linarith only [hle,he]

theorem upperSection_mem_iff {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (h : HeisenbergPoint 1) (y t : ℝ) :
    t∈upperSection lam S h y ↔ extensionHeight lam S h y<t := by
  have hb := upperSection_bddBelow hlam0 hlam hne hfree h y
  have hn := upperSection_nonempty hlam hne h y
  have hnot := extensionHeight_not_mem hlam0 hlam hne hfree h y
  constructor
  · intro ht
    have hle : extensionHeight lam S h y≤t := csInf_le hb ht
    by_contra hNotLt
    have htle : t≤extensionHeight lam S h y := le_of_not_gt hNotLt
    have heq : t=extensionHeight lam S h y := le_antisymm htle hle
    exact hnot (heq ▸ ht)
  · intro ht
    obtain ⟨s,hs,hst⟩ := (csInf_lt_iff hb hn).mp ht
    exact upperSection_upward hlam0 hlam hs hst.le

def extensionPoint (lam : ℝ) (S : Set (HeisenbergPoint 2))
    (h : HeisenbergPoint 1) (y : ℝ) : HeisenbergPoint 2 :=
  realSlicePoint h y (extensionHeight lam S h y)

/-- Ordered-pair avoidance, so BOTH relative directions are controlled. -/
theorem extensionPoint_avoids_cone {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (h k : HeisenbergPoint 1) (y v : ℝ) :
    ¬PositiveCone lam (relativePoint (extensionPoint lam S h y) (extensionPoint lam S k v)) := by
  intro hc
  obtain ⟨e,he,_hright,hleft⟩ := positiveCone_small_negative_shifts hlam0 hc
  have habove :
      realSlicePoint h y (extensionHeight lam S h y+e)∈upperHull lam S :=
    (upperSection_mem_iff hlam0 hlam hne hfree h y _).mpr (by linarith only [he])
  have hu := upperHull_rightCone habove hleft
  have heq :
      heisenbergMul (realSlicePoint h y (extensionHeight lam S h y+e))
        (heisenbergMul (heightAxis (-e))
          (relativePoint (extensionPoint lam S h y) (extensionPoint lam S k v)))=
        extensionPoint lam S k v := by
    rw [←heisenbergMul_assoc,slice_shift,
      show extensionHeight lam S h y+e+(-e)=extensionHeight lam S h y by ring]
    exact point_mul_relative (extensionPoint lam S h y) (extensionPoint lam S k v)
  rw [heq] at hu
  exact extensionHeight_not_mem hlam0 hlam hne hfree k v hu

theorem extension_polygon_upper {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (h k : HeisenbergPoint 1) (y v : ℝ) (w : List (RealHorizontalStep 2))
    (hw : realHorizontalEvaluate w=
      relativePoint (extensionPoint lam S h y) (extensionPoint lam S k v)) :
    extensionHeight lam S k v-extensionHeight lam S h y≤lam*realHorizontalCost w := by
  by_contra hnot
  have hlt : lam*realHorizontalCost w<
      extensionHeight lam S k v-extensionHeight lam S h y := lt_of_not_ge hnot
  apply extensionPoint_avoids_cone hlam0 hlam hne hfree h k y v
  refine ⟨w,hw,?_⟩
  rw [relativePoint_height]
  exact hlt

theorem extension_polygon_slope {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (h k : HeisenbergPoint 1) (y v : ℝ) (w : List (RealHorizontalStep 2))
    (hw : realHorizontalEvaluate w=
      relativePoint (extensionPoint lam S h y) (extensionPoint lam S k v)) :
    |extensionHeight lam S k v-extensionHeight lam S h y|≤lam*realHorizontalCost w := by
  have hu := extension_polygon_upper hlam0 hlam hne hfree h k y v w hw
  have hinv : realHorizontalEvaluate (inverseWord w)=
      relativePoint (extensionPoint lam S k v) (extensionPoint lam S h y) := by
    rw [evaluate_inverseWord,hw,relativePoint_inv]
  have hl := extension_polygon_upper hlam0 hlam hne hfree k h v y (inverseWord w) hinv
  rw [cost_inverseWord] at hl
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩

def sliceBasePoint (p : HeisenbergPoint 2) : HeisenbergPoint 1 :=
  ⟨fun _ => p.x 0,fun _ => p.y 0,p.z⟩

theorem slicePoint_reconstruct (p : HeisenbergPoint 2) :
    realSlicePoint (sliceBasePoint p) (p.y (1 : Fin 2)) (p.x (1 : Fin 2))=p := by
  apply HeisenbergPoint.ext
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl
  · rfl

/-- The constructed graph actually interpolates every prescribed point. -/
theorem extension_interpolates {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    (p : HeisenbergPoint 2) (hp : p∈S) :
    extensionHeight lam S (sliceBasePoint p) (p.y (1 : Fin 2))=p.x (1 : Fin 2) := by
  let h := sliceBasePoint p
  let y := p.y (1 : Fin 2)
  let t := p.x (1 : Fin 2)
  have hrec : realSlicePoint h y t=p := slicePoint_reconstruct p
  have htNot : t∉upperSection lam S h y := by
    intro ht
    apply upperHull_not_seed hfree hp
    change realSlicePoint h y t∈upperHull lam S at ht
    rwa [hrec] at ht
  have hlow : t≤extensionHeight lam S h y := by
    by_contra hnot
    exact htNot ((upperSection_mem_iff hlam0 hlam hne hfree h y t).mpr
      (lt_of_not_ge hnot))
  have hupp : extensionHeight lam S h y≤t := by
    by_contra hnot
    have htf : t<extensionHeight lam S h y := lt_of_not_ge hnot
    let e : ℝ := (extensionHeight lam S h y-t)/2
    have he : 0<e := by dsimp only [e];linarith only [htf]
    have hmem : t+e∈upperSection lam S h y := by
      change realSlicePoint h y (t+e)∈upperHull lam S
      rw [←slice_shift h y t e,hrec]
      exact seed_positive_axis_mem hlam0 hlam hp he
    have hInf : extensionHeight lam S h y≤t+e :=
      csInf_le (upperSection_bddBelow hlam0 hlam hne hfree h y) hmem
    dsimp only [e] at hInf
    linarith only [hInf,htf]
  exact le_antisymm hupp hlow

def integerExtension (lam : ℝ) (S : Set (HeisenbergPoint 2))
    (h : Point 1) (y : ℤ) : ℝ :=
  extensionHeight lam S (realify h) (y : ℝ)

theorem integerExtension_slope {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S) :
    HasRealPolygonSlope lam (integerExtension lam S) := by
  intro h k y v w hw
  change realHorizontalEvaluate w=
    relativePoint (extensionPoint lam S (realify h) (y : ℝ))
      (extensionPoint lam S (realify k) (v : ℝ)) at hw
  exact extension_polygon_slope hlam0 hlam hne hfree (realify h) (realify k)
    (y : ℝ) (v : ℝ) w hw

theorem integerExtension_perimeter {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {S : Set (HeisenbergPoint 2)} (hne : S.Nonempty) (hfree : ConeFree lam S)
    {R : ℕ} (hR : 1≤R) :
    ‖graphVerticalVector (roundedGraph (integerExtension lam S))
      ((ballFinset 1 R).product (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖≤
        graphPerimeterConstant*(R : ℝ)^5/(1-lam) :=
  real_polygon_graph_perimeter_bound hlam0 hlam
    (integerExtension_slope hlam0 hlam hne hfree) hR

theorem exists_interpolating_polygon_graph {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    (S : Set (HeisenbergPoint 2)) (hne : S.Nonempty) (hfree : ConeFree lam S) :
    ∃f : HeisenbergPoint 1→ℝ→ℝ,
      (∀p∈S,f (sliceBasePoint p) (p.y (1 : Fin 2))=p.x (1 : Fin 2)) ∧
      (∀(h k : HeisenbergPoint 1)(y v : ℝ)(w : List (RealHorizontalStep 2)),
        realHorizontalEvaluate w=
          relativePoint (realSlicePoint h y (f h y)) (realSlicePoint k v (f k v)) →
        |f k v-f h y|≤lam*realHorizontalCost w) ∧
      HasRealPolygonSlope lam (fun h y => f (realify h) (y : ℝ)) := by
  refine ⟨extensionHeight lam S,?_,?_,?_⟩
  · exact extension_interpolates hlam0 hlam hne hfree
  · intro h k y v w hw
    exact extension_polygon_slope hlam0 hlam hne hfree h k y v w hw
  · exact integerExtension_slope hlam0 hlam hne hfree

end
end RicciVerification.L1PolygonConeGraphExtension
end

#print axioms RicciVerification.L1PolygonConeGraphExtension.relativePoint
#print axioms RicciVerification.L1PolygonConeGraphExtension.point_mul_relative
#print axioms RicciVerification.L1PolygonConeGraphExtension.relativePoint_of_mul
#print axioms RicciVerification.L1PolygonConeGraphExtension.relativePoint_compose
#print axioms RicciVerification.L1PolygonConeGraphExtension.relativePoint_inv
#print axioms RicciVerification.L1PolygonConeGraphExtension.relativePoint_height
#print axioms RicciVerification.L1PolygonConeGraphExtension.axisWord
#print axioms RicciVerification.L1PolygonConeGraphExtension.axisWord_evaluate
#print axioms RicciVerification.L1PolygonConeGraphExtension.axisWord_cost
#print axioms RicciVerification.L1PolygonConeGraphExtension.slice_shift
#print axioms RicciVerification.L1PolygonConeGraphExtension.relative_slice_shift
#print axioms RicciVerification.L1PolygonConeGraphExtension.ConeFree
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperHull
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperHull_rightCone
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperHull_not_seed
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperHull_not_of_cone_to_seed
#print axioms RicciVerification.L1PolygonConeGraphExtension.seed_positive_axis_mem
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperSection
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperSection_upward
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperSection_nonempty
#print axioms RicciVerification.L1PolygonConeGraphExtension.exists_below_cone
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperSection_bddBelow
#print axioms RicciVerification.L1PolygonConeGraphExtension.extensionHeight
#print axioms RicciVerification.L1PolygonConeGraphExtension.extensionHeight_not_mem
#print axioms RicciVerification.L1PolygonConeGraphExtension.upperSection_mem_iff
#print axioms RicciVerification.L1PolygonConeGraphExtension.extensionPoint
#print axioms RicciVerification.L1PolygonConeGraphExtension.extensionPoint_avoids_cone
#print axioms RicciVerification.L1PolygonConeGraphExtension.extension_polygon_upper
#print axioms RicciVerification.L1PolygonConeGraphExtension.extension_polygon_slope
#print axioms RicciVerification.L1PolygonConeGraphExtension.sliceBasePoint
#print axioms RicciVerification.L1PolygonConeGraphExtension.slicePoint_reconstruct
#print axioms RicciVerification.L1PolygonConeGraphExtension.extension_interpolates
#print axioms RicciVerification.L1PolygonConeGraphExtension.integerExtension
#print axioms RicciVerification.L1PolygonConeGraphExtension.integerExtension_slope
#print axioms RicciVerification.L1PolygonConeGraphExtension.integerExtension_perimeter
#print axioms RicciVerification.L1PolygonConeGraphExtension.exists_interpolating_polygon_graph
