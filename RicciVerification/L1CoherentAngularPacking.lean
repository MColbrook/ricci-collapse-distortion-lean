module

public import RicciVerification.L1AngularDirectionPalette
public import RicciVerification.L1CoherentRegionAncestors
public import RicciVerification.L1LocalDirectionEnergy
public import RicciVerification.L1MacroscopicChargePacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual coherent angular stops are charged to owned source run endpoints.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new mathematical leaf. Earlier NY/CK, run-charge, finite-palette, phase/model,
hierarchy and graph strategy and supplier participation is disclosed. The
author is excluded from independent body review. Focused cached-import native
evidence is recorded separately.

Primary's actual stopping labels and source_inventory's actual ancestor
chains are unchanged. Actual near-priority inner cells provide the relative
inner ball. Authored AngularRunCharge and DirectionPalette provide literal
model-error-to-run witnesses and one fixed original-coordinate integer
palette. Canonical finite images/unions/cardinality, sums, powers, natural
division and choice retain their pinned Mathlib Apache 2.0 notices and
original contributors, including Mario Carneiro, Johannes Hölzl, Jeremy
Avigad, Leonardo de Moura, Floris van Doorn, Sébastien Gouëzel, Yaël Dillies
and Yury Kudryashov. The finite mechanism follows Naor--Young 2018,
section 9.5, Lemma 79, printed pp.256-257, with actual source ownership.

Angular stops are a literal FILTER of constructed new-root child nodes.
Their old top is their parent's actual label. Inputs are concrete vertical
model coefficients/errors/domains, pivot closeness, ratio separation and
macro/horizon guards. No cost, endpoints, packing or overlap is an input.

The unrestricted AngularRunCharge window is NOT summed. The owned set
requires an occupied actual run, its actual child-to-top length bounds, and
the globally selected inside unit crossing in the actual child cell. Seed
witnesses prove the same exact 2q multiplicity for this refined set.

For a fixed direction/tag, its inside crossing is fixed before all regions.
On that actual pointCell chain, new-root intervals are ordered. Three owned
stops force the third child time to be at least sixteen times the first
old-top time, contradicting the SAME actual run length. Thus overlap is at
most TWO, without claiming exact disjointness of dyadic bins. Finite
incidence counting and the actual source run energy budget finish the sum.

The final local application sets B=actualBoundaryStarts(A,parent,100R),
with centers in radius R and child radii <=rho<=R. Actual inside-crossing
B membership is derived by word-ball geometry. Phase horizons and the final
energy radius R+rho+d remain explicit. No enclosing box is silently treated
as a smaller word ball.

The result bounds actual angular stops satisfying the displayed criterion.
Adjacent-model coherence, exhaustive stop-type classification, micro
scales and the final corona/profile/NY conclusion remain separate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1CoherentAngularPacking
noncomputable section
open RicciVerification.Lattice L1Perimeter L1Perimeter.IntegerRuns
open L1AngularRunCharge L1AngularDirectionPalette
open L1NestedInnerCells L1CoherentStoppingHierarchy L1CoherentRegionAncestors
open L1MacroscopicChargePacking
attribute [local instance] Classical.propDecidable

abbrev VerticalModel := (Fin 4 → ℝ)×ℝ

def modelAlpha (m : VerticalModel) : Fin 2 → ℝ := ![m.1 0,m.1 1]
def modelBeta (m : VerticalModel) : Fin 2 → ℝ := ![m.1 2,m.1 3]

theorem model_coefficientVector (m : VerticalModel) :
    coefficientVector (modelAlpha m) (modelBeta m)=m.1 := by
  funext i
  fin_cases i <;> rfl

theorem model_mass (m : VerticalModel) (hm : (∑i,|m.1 i|)=1) :
    (∑j,|modelAlpha m j|)+(∑j,|modelBeta m j|)=1 := by
  have h := coefficientVector_mass (modelAlpha m) (modelBeta m)
  rw [model_coefficientVector] at h
  exact h.symm.trans hm

def modelPivot (m : VerticalModel) : Fin 4 :=
  if h : (∑i,|m.1 i|)=1 then Classical.choose (exists_dominant_coefficient m.1 h) else 0

theorem modelPivot_dominant (m : VerticalModel) (hm : (∑i,|m.1 i|)=1) :
    (1/4 : ℝ)≤|m.1 (modelPivot m)| := by
  rw [modelPivot,dif_pos hm]
  exact Classical.choose_spec (exists_dominant_coefficient m.1 hm)

def parentNode (B : Finset (Point 2)) (v : CellTag) : CellTag :=
  (v.1+1,parentPoint B v.1 v.2)

def oldTop (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag) : CellTag :=
  nodeLabel B T Continue (parentNode B v)

def newRootStops (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) : Finset CellTag :=
  (hierarchyNodes B T).filter (fun v => v.1< T ∧ nodeLabel B T Continue v=v)

theorem mem_newRootStops (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag) :
    v∈newRootStops B T Continue ↔
      v∈hierarchyNodes B T ∧ v.1< T ∧ nodeLabel B T Continue v=v := by
  simp only [newRootStops,Finset.mem_filter]

theorem oldTop_valid (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag)
    (hv : v∈newRootStops B T Continue) :
    v.1+1≤(oldTop B T Continue v).1 ∧
      (oldTop B T Continue v).1≤ T ∧
      parentNode B v∈coherentRegion B T Continue (oldTop B T Continue v) := by
  obtain ⟨hvNode,hvT,_hself⟩ := (mem_newRootStops B T Continue v).mp hv
  have hvnet := ((mem_hierarchyNodes B T v.1 v.2).mp hvNode).2
  have hp : parentNode B v∈hierarchyNodes B T := by
    exact (mem_hierarchyNodes B T (v.1+1) _).mpr
      ⟨by omega,parentPoint_mem B v.1 v.2 hvnet⟩
  have hb := nodeLabel_bounds B T Continue (parentNode B v) hp
  exact ⟨hb.1,hb.2.1,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

theorem pointCell_eq_of_member (B : Finset (Point 2))
    (v : CellTag) (z : Point 2) (hz : z∈B)
    (hcell : z∈innerCluster B v.1 v.2) :
    pointCell B v.1 z hz=v := by
  obtain ⟨_hz,he⟩ := (mem_innerCluster B v.1 v.2 z).mp hcell
  exact Prod.ext rfl he

theorem newRoot_same_level (B : Finset (Point 2))
    (u v : CellTag) (z : Point 2)
    (hu : z∈innerCluster B u.1 u.2) (hv : z∈innerCluster B v.1 v.2)
    (he : u.1=v.1) : u=v := by
  have hz : z∈B := innerCluster_subset B u.1 u.2 hu
  have hpu := pointCell_eq_of_member B u z hz hu
  have hpv := pointCell_eq_of_member B v z hz hv
  rw [he] at hpu
  exact hpu.symm.trans hpv

theorem newRoot_intervals_ordered (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (u v : CellTag)
    (hu : u∈newRootStops B T Continue) (hv : v∈newRootStops B T Continue)
    (z : Point 2) (hzu : z∈innerCluster B u.1 u.2)
    (hzv : z∈innerCluster B v.1 v.2) (huv : u.1< v.1) :
    (oldTop B T Continue u).1≤ v.1 := by
  have hz : z∈B := innerCluster_subset B u.1 u.2 hzu
  have hpu := pointCell_eq_of_member B u z hz hzu
  have hpv := pointCell_eq_of_member B v z hz hzv
  have hpar := pointCell_successor B u.1 z hz
  rw [hpu] at hpar
  have hvalid := oldTop_valid B T Continue u hu
  have hstart : pointCell B (u.1+1) z hz∈
      coherentRegion B T Continue (oldTop B T Continue u) := by
    rw [hpar]
    exact hvalid.2.2
  by_contra hnot
  have hbetween := pointCell_region_between B T Continue (oldTop B T Continue u)
    (u.1+1) v.1 z hz hstart (by omega) (by omega)
  rw [hpv] at hbetween
  have hl := (Finset.mem_filter.mp hbetween).2
  have hself := ((mem_newRootStops B T Continue v).mp hv).2.2
  have heq : v=oldTop B T Continue u := hself.symm.trans hl
  have hf := congrArg Prod.fst heq
  omega

theorem innerRadius_monotone : Monotone innerRadius := by
  apply monotone_nat_of_le_succ
  intro j
  rw [innerRadius_succ]
  omega

theorem angular_time_growth {d n m : ℕ} (hd : 1≤ d) (hnm : n< m) :
    16*angleTime d (innerRadius n)≤ angleTime d (innerRadius m) := by
  have hden : 0<64*d := by omega
  have hdiv : 64*d*(innerRadius n/(64*d))≤ innerRadius n := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self (innerRadius n) (64*d)
  have hr : 16*innerRadius n≤ innerRadius m := by
    rw [←innerRadius_succ]
    exact innerRadius_monotone (by omega)
  change 16*(innerRadius n/(64*d))≤ innerRadius m/(64*d)
  apply (Nat.le_div_iff_mul_le hden).mpr
  nlinarith only [hdiv,hr]

theorem oldTop_radius (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (v : CellTag)
    (hv : v∈newRootStops B T Continue) :
    16*innerRadius v.1≤ innerRadius (oldTop B T Continue v).1 := by
  rw [←innerRadius_succ]
  exact innerRadius_monotone (oldTop_valid B T Continue v hv).1

theorem card_le_two_of_no_three {X : Type*} [DecidableEq X]
    (S : Finset X) (level : X → ℕ)
    (hinj : ∀u∈S,∀v∈S,level u=level v → u=v)
    (hno : ∀u∈S,∀v∈S,∀w∈S,level u< level v → level v< level w → False) :
    S.card≤2 := by
  classical
  let I := S.image level
  have hcard : I.card=S.card := Finset.card_image_of_injOn hinj
  rw [←hcard]
  by_cases hI : I.Nonempty
  · let lo := I.min' hI
    let hi := I.max' hI
    have hlo : lo∈I := Finset.min'_mem I hI
    have hhi : hi∈I := Finset.max'_mem I hI
    have hsub : I⊆{lo,hi} := by
      intro n hn
      by_cases hnl : n=lo
      · simp [hnl]
      by_cases hnh : n=hi
      · simp [hnh]
      have hln : lo< n := lt_of_le_of_ne (Finset.min'_le I n hn) (Ne.symm hnl)
      have hnh' : n< hi := lt_of_le_of_ne (Finset.le_max' I n hn) hnh
      obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hlo
      obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hn
      obtain ⟨w,hw,hew⟩ := Finset.mem_image.mp hhi
      exact False.elim (hno u hu v hv w hw (by omega) (by omega))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have he : I=∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [he]

abbrev PaletteIndex (M : ℕ) := {g : Point 2 // g∈directionPalette M}

def paletteWord (M : ℕ) (hM : 1≤ M) (i : PaletteIndex M) : List (Letter 2) :=
  Classical.choose (directionPalette_spec M hM i.val i.property).2.2

theorem paletteWord_spec (M : ℕ) (hM : 1≤ M) (i : PaletteIndex M) :
    (paletteWord M hM i).length≤156*M ∧ evaluate (paletteWord M hM i)=i.val :=
  Classical.choose_spec (directionPalette_spec M hM i.val i.property).2.2

def paletteProjection (M : ℕ) (hM : 1≤ M) (i : PaletteIndex M) :
    i.val.x≠0 ∨ i.val.y≠0 :=
  (directionPalette_spec M hM i.val i.property).1

def crossingPoint (A : Finset (Point 2)) (M : ℕ) (hM : 1≤ M)
    (i : PaletteIndex M) (p : Point 2) : Point 2 :=
  (insideWordCrossing A (paletteWord M hM i) p).1

def seedSet (v : CellTag) (d : ℕ) : Finset (Point 2) :=
  v.2 • integerBox 2 (angleSeed d (innerRadius v.1))

def endpointWindow (v : CellTag) (d : ℕ) (g : Point 2) : Finset (Point 2) :=
  orbitEndpointRegion (seedSet v d) g (tagWindow (angleTime d (innerRadius v.1)))

def AngularModelData (A : Finset (Point 2)) (C N d : ℕ) (theta : ℝ)
    (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (v t : CellTag) : Prop :=
  let m := model v
  let mt := model t
  let k := modelPivot mt
  let r := innerRadius v.1
  let R := innerRadius t.1
  (∑i,|m.1 i|)=1 ∧ (∑i,|mt.1 i|)=1 ∧
  |m.1 k-mt.1 k|≤1/128 ∧
  (∃j : Fin 4,theta≤|m.1 j/m.1 k-mt.1 j/mt.1 k|) ∧
  4096*d≤ r ∧ anglePhase d r≤ N ∧ anglePhase d R≤ N ∧
  leftWordBall v.2 (14*angleSeed d r+2*angleTime d r*d+anglePhase d r+1)⊆region v ∧
  leftWordBall v.2 (14*angleSeed d r+angleTime d R*d+anglePhase d R+1)⊆region t ∧
  C^6*(affineDisagreement A (region v) (modelAlpha m) (modelBeta m) 0 m.2).card<
    (anglePhase d r)^6 ∧
  C^6*(affineDisagreement A (region t) (modelAlpha mt) (modelBeta mt) 0 mt.2).card<
    (anglePhase d R)^6

def angularStops (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M C N : ℕ) (theta : ℝ)
    (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (parent : Point 2) (R rho : ℕ) : Finset CellTag :=
  (newRootStops B T Continue).filter (fun v =>
    v.2∈leftWordBall parent R ∧ innerRadius v.1≤ rho ∧
      AngularModelData A C N (156*M) theta model region v (oldTop B T Continue v))

def ownedTags (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M : ℕ) (hM : 1≤ M)
    (v : CellTag) (i : PaletteIndex M) : Finset (Point 2) :=
  (sourceOrbitRunTags A i.val (paletteProjection M hM i)).filter (fun p =>
    p∈endpointWindow v (156*M) i.val ∧
    p∉A ∧ p*i.val∈A ∧
    angleTime (156*M) (innerRadius v.1)<
      runLength (projectedOrbitSlice A p i.val (paletteProjection M hM i)) 0 ∧
    runLength (projectedOrbitSlice A p i.val (paletteProjection M hM i)) 0<
      2*angleTime (156*M) (innerRadius (oldTop B T Continue v).1) ∧
    crossingPoint A M hM i p∈innerCluster B v.1 v.2)

def angularCost (d : ℕ) : ℕ := 2*128^11*d^5

theorem seed_offset_card_le {m : ℕ} (P O : Finset (Point m))
    (g : Point m) (I : Finset ℤ)
    (hwit : ∀x∈P,∃k∈I,x*g^k∈O) :
    P.card≤ I.card*O.card := by
  have hsub : P⊆I.biUnion (fun k => O.image (fun p => p*g^(-k))) := by
    intro x hx
    obtain ⟨k,hk,hp⟩ := hwit x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨k,hk,Finset.mem_image.mpr ⟨x*g^k,hp,?_⟩⟩
    simp [mul_assoc]
  calc
    _≤(I.biUnion (fun k => O.image (fun p => p*g^(-k)))).card :=
      Finset.card_le_card hsub
    _≤∑k∈I,(O.image (fun p => p*g^(-k))).card := Finset.card_biUnion_le
    _≤∑_k∈I,O.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _=_ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem stop_owned_lower_bound
    (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M C N : ℕ)
    (hM : 1≤ M) (theta : ℝ) (htheta : 0< theta)
    (hscale : 16≤(M : ℝ)*theta)
    (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (parent : Point 2) (R rho : ℕ)
    (hreg : SourceRegularThrough A C N)
    (hboundary : ∀a∈B,a∈A ∧ ∃s : Letter 2,a*s.value∉A)
    (hcover : ∀v∈angularStops A B T Continue M C N theta model region parent R rho,
      ∀z∈leftWordBall v.2 (innerRadius v.1/8),
        z∈A → (∃s : Letter 2,z*s.value∉A) → z∈B)
    (v : CellTag)
    (hv : v∈angularStops A B T Continue M C N theta model region parent R rho) :
    ∃i : PaletteIndex M,
      (innerRadius v.1)^5≤ angularCost (156*M)*
        (ownedTags A B T Continue M hM v i).card := by
  obtain ⟨hvnew,_hcenter,_hrad,hdata⟩ := Finset.mem_filter.mp hv
  have hvnode := ((mem_newRootStops B T Continue v).mp hvnew).1
  have hvnet := ((mem_hierarchyNodes B T v.1 v.2).mp hvnode).2
  obtain ⟨ha,step,hout⟩ := hboundary v.2 (innerNet_subset B v.1 hvnet)
  dsimp only [AngularModelData] at hdata
  obtain ⟨hm,hmt,hclose,⟨j,hsep⟩,hmacro,hsN,hSN,hcontainC,hcontainT,hsmallC,hsmallT⟩ := hdata
  let t := oldTop B T Continue v
  let m := model v
  let mt := model t
  have hpivot := modelPivot_dominant mt hmt
  obtain ⟨g,hg,hpos,hneg,_hz,_hw⟩ := exists_opposed_palette_direction M hM theta
    htheta hscale mt.1 m.1 hmt hm (modelPivot mt) j hpivot hclose hsep
  let i : PaletteIndex M := ⟨g,hg⟩
  have hpos' : 1≤ directionalValue (modelAlpha m) (modelBeta m) g := hpos
  have hneg' : directionalValue (modelAlpha mt) (modelBeta mt) g≤-1 := hneg
  have hd : 1≤156*M := by omega
  have hword := paletteWord_spec M hM i
  have hR := oldTop_radius B T Continue v hvnew
  obtain ⟨hproj,_hcharge,_hphysical,hwitness⟩ := opposed_models_run_charge
    A (region v) (region t) C N (156*M) (innerRadius v.1) (innerRadius t.1)
    v.2 g step (paletteWord M hM i) hreg ha hout hd hmacro hR
    hword.2 hword.1 (modelAlpha m) (modelBeta m) (modelAlpha mt) (modelBeta mt) m.2 mt.2
    (model_mass m hm) (model_mass mt hmt) hpos' hneg' hsN hSN
    hcontainC hcontainT hsmallC hsmallT
  have howned : ∀x∈seedSet v (156*M),∃k∈tagWindow (angleTime (156*M) (innerRadius v.1)),
      x*g^k∈ownedTags A B T Continue M hM v i := by
    intro x hx
    obtain ⟨k,hkw,htag,_hbin,hlo,hhi,houtp,hinp,_hball,hzA,hzout,hzball⟩ :=
      hwitness x hx
    have hzB : crossingPoint A M hM i (x*g^k)∈B :=
      hcover v hv _ hzball hzA ⟨(insideWordCrossing A (paletteWord M hM i) (x*g^k)).2,hzout⟩
    have hzcell : crossingPoint A M hM i (x*g^k)∈innerCluster B v.1 v.2 :=
      innerCluster_inner B v.1 ⟨v.2,hvnet⟩ (Finset.mem_inter.mpr ⟨hzB,hzball⟩)
    have hwindow : x*g^k∈endpointWindow v (156*M) g :=
      (mem_orbitEndpointRegion (seedSet v (156*M)) g _ _).mpr ⟨x,hx,k,hkw,rfl⟩
    exact ⟨k,hkw,Finset.mem_filter.mpr ⟨htag,hwindow,houtp,hinp,hlo,hhi,hzcell⟩⟩
  have hcharge := seed_offset_card_le (seedSet v (156*M))
    (ownedTags A B T Continue M hM v i) g
    (tagWindow (angleTime (156*M) (innerRadius v.1))) howned
  rw [tagWindow_card] at hcharge
  obtain ⟨hq,_hQ,_he,_hs,_hS,hrq,_hqr⟩ := angle_scale_bounds hd hmacro hR
  have hq1 : 1≤ angleTime (156*M) (innerRadius v.1) := by omega
  have hqe : angleTime (156*M) (innerRadius v.1)≤
      128*angleSeed (156*M) (innerRadius v.1) := by
    exact L1CoarseScaleChoice.radius_le_double_M_scale (by norm_num : 1≤64) hq
  have hphys := physical_charge_bound hq1 hrq hqe
    (seed_card_lower v.2 (angleSeed (156*M) (innerRadius v.1))) hcharge
  exact ⟨i,hphys⟩

theorem owned_tag_overlap
    (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M : ℕ) (hM : 1≤ M)
    (S : Finset CellTag) (hS : S⊆newRootStops B T Continue)
    (i : PaletteIndex M) (p : Point 2) :
    (S.filter (fun v => p∈ownedTags A B T Continue M hM v i)).card≤2 := by
  let z := crossingPoint A M hM i p
  let L := runLength (projectedOrbitSlice A p i.val (paletteProjection M hM i)) 0
  apply card_le_two_of_no_three _ Prod.fst
  · intro u hu v hv he
    have hzu := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2.2.2.2.2.2
    have hzv := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2.2.2.2.2.2
    exact newRoot_same_level B u v z hzu hzv he
  · intro u hu v hv w hw huv hvw
    have huO := (Finset.mem_filter.mp hu).2
    have hvO := (Finset.mem_filter.mp hv).2
    have hwO := (Finset.mem_filter.mp hw).2
    obtain ⟨_hutag,_huw,_huout,_huin,_hulo,huhi,hzu⟩ := Finset.mem_filter.mp huO
    obtain ⟨_hvtag,_hvw,_hvout,_hvin,_hvlo,_hvhi,hzv⟩ := Finset.mem_filter.mp hvO
    obtain ⟨_hwtag,_hww,_hwout,_hwin,hwlo,_hwhi,hzw⟩ := Finset.mem_filter.mp hwO
    have hordered := newRoot_intervals_ordered B T Continue u v
      (hS (Finset.mem_filter.mp hu).1) (hS (Finset.mem_filter.mp hv).1) z hzu hzv huv
    have htopw : (oldTop B T Continue u).1< w.1 := by omega
    have hgrowth := angular_time_growth (show 1≤156*M by omega) htopw
    change 16*angleTime (156*M) (innerRadius (oldTop B T Continue u).1)≤
      angleTime (156*M) (innerRadius w.1) at hgrowth
    omega

theorem ownedTags_subset_global
    (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M : ℕ) (hM : 1≤ M)
    (v : CellTag) (i : PaletteIndex M)
    (parent : Point 2) (R rho : ℕ)
    (hcenter : v.2∈leftWordBall parent R) (hrad : innerRadius v.1≤ rho)
    (hmacro : 4096*(156*M)≤ innerRadius v.1) :
    ownedTags A B T Continue M hM v i⊆
      (sourceOrbitRunTags A i.val (paletteProjection M hM i))∩leftWordBall parent (R+rho) := by
  have hd : 1≤156*M := by omega
  have hownradius := endpoint_inner_radius hd hmacro
  have he : 1≤ angleSeed (156*M) (innerRadius v.1) :=
    (angle_scale_bounds hd hmacro (le_refl (16*innerRadius v.1))).2.2.1
  have hseed : seedSet v (156*M)⊆
      leftWordBall v.2 (14*angleSeed (156*M) (innerRadius v.1)) :=
    seed_subset_ball v.2 he
  have hw := (directionPalette_spec M hM i.val i.property).2.2
  have hwindow : endpointWindow v (156*M) i.val⊆
      leftWordBall v.2 (14*angleSeed (156*M) (innerRadius v.1)+
        angleTime (156*M) (innerRadius v.1)*(156*M)) := by
    apply orbitEndpointRegion_subset_leftWordBall _ _ _ _ hseed hw
    intro k hk
    have hki := Finset.mem_Ico.mp hk
    have habs : |k|≤(angleTime (156*M) (innerRadius v.1) : ℤ) :=
      abs_le.mpr ⟨hki.1,hki.2.le⟩
    have hn : (k.natAbs : ℤ)≤(angleTime (156*M) (innerRadius v.1) : ℤ) := by
      simpa only [Int.natCast_natAbs] using habs
    exact_mod_cast hn
  intro p hp
  obtain ⟨htag,hpwindow,_hout,_hin,_hlo,_hhi,_hcell⟩ := Finset.mem_filter.mp hp
  have hpnear := hwindow hpwindow
  have hsmallrad :
      14*angleSeed (156*M) (innerRadius v.1)+
        angleTime (156*M) (innerRadius v.1)*(156*M)≤ rho := by
    have hdiv := Nat.div_le_self (innerRadius v.1) 8
    nlinarith only [hownradius,hdiv,hrad]
  have hpv : p∈leftWordBall v.2 rho := L1AngularRunCharge.leftBall_mono v.2 hsmallrad hpnear
  exact Finset.mem_inter.mpr ⟨htag,leftWordBall_subset_of_center_mem hcenter hpv⟩

theorem global_tag_card_energy (A : Finset (Point 2)) (g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) {d : ℕ} (hword : g∈wordBall 2 d)
    (parent : Point 2) (L : ℕ) :
    (((sourceOrbitRunTags A g hg)∩leftWordBall parent L).card : ℝ)≤
      (d : ℝ)*leftHorizontalEnergy (cutIndicator A) parent (L+d) := by
  let J := (sourceOrbitRunTags A g hg).image (sourceRunScale A g hg)
  have hunion : J.biUnion (localSourceRunTags A g hg (leftWordBall parent L))=
      (sourceOrbitRunTags A g hg)∩leftWordBall parent L := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,_hj,hpj⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨htag,_hscale,hball⟩ := Finset.mem_filter.mp hpj
      exact Finset.mem_inter.mpr ⟨htag,hball⟩
    · intro hp
      obtain ⟨htag,hball⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_biUnion.mpr ⟨sourceRunScale A g hg p,
        Finset.mem_image_of_mem _ htag,Finset.mem_filter.mpr ⟨htag,rfl,hball⟩⟩
  have hdis : (J : Set ℕ).PairwiseDisjoint (localSourceRunTags A g hg (leftWordBall parent L)) := by
    intro j _ k _ hjk
    exact localSourceRunTags_disjoint A g hg (leftWordBall parent L) hjk
  have hcard :
      ((sourceOrbitRunTags A g hg)∩leftWordBall parent L).card=
        ∑j∈J,localSourceRunCharge A g hg (leftWordBall parent L) j := by
    rw [←hunion,Finset.card_biUnion hdis]
    rfl
  rw [hcard]
  simpa only [Nat.cast_sum] using local_source_run_word_energy_budget A parent g hg hword L J

theorem owned_tag_sum_bound
    (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M C N : ℕ) (hM : 1≤ M)
    (theta : ℝ) (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (parent : Point 2) (R rho : ℕ) (i : PaletteIndex M) :
    (∑v∈angularStops A B T Continue M C N theta model region parent R rho,
      (ownedTags A B T Continue M hM v i).card)≤
        2*((sourceOrbitRunTags A i.val (paletteProjection M hM i))∩
          leftWordBall parent (R+rho)).card := by
  let S := angularStops A B T Continue M C N theta model region parent R rho
  let U := (sourceOrbitRunTags A i.val (paletteProjection M hM i))∩leftWordBall parent (R+rho)
  have hS : S⊆newRootStops B T Continue := fun _ hv => (Finset.mem_filter.mp hv).1
  have hsub : ∀v∈S,ownedTags A B T Continue M hM v i⊆U := by
    intro v hv
    obtain ⟨_hvnew,hcenter,hrad,hdata⟩ := Finset.mem_filter.mp hv
    dsimp only [AngularModelData] at hdata
    obtain ⟨_hm,_hmt,_hclose,_hratio,hmacro,_hrest⟩ := hdata
    exact ownedTags_subset_global A B T Continue M hM v i parent R rho hcenter hrad hmacro
  calc
    _=∑p∈U,(S.filter (fun v => p∈ownedTags A B T Continue M hM v i)).card :=
      finite_incidence_card U S (fun v => ownedTags A B T Continue M hM v i) hsub
    _≤∑_p∈U,2 := Finset.sum_le_sum (fun p _ => owned_tag_overlap A B T Continue M hM S hS i p)
    _=_ := by simp [U,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]

theorem angular_stops_nat_bound
    (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M C N : ℕ)
    (hM : 1≤ M) (theta : ℝ) (htheta : 0< theta)
    (hscale : 16≤(M : ℝ)*theta)
    (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (parent : Point 2) (R rho : ℕ)
    (hreg : SourceRegularThrough A C N)
    (hboundary : ∀a∈B,a∈A ∧ ∃s : Letter 2,a*s.value∉A)
    (hcover : ∀v∈angularStops A B T Continue M C N theta model region parent R rho,
      ∀z∈leftWordBall v.2 (innerRadius v.1/8),
        z∈A → (∃s : Letter 2,z*s.value∉A) → z∈B) :
    (∑v∈angularStops A B T Continue M C N theta model region parent R rho,
      (innerRadius v.1)^5)≤
        angularCost (156*M)*2*∑i : PaletteIndex M,
          ((sourceOrbitRunTags A i.val (paletteProjection M hM i))∩
            leftWordBall parent (R+rho)).card := by
  let S := angularStops A B T Continue M C N theta model region parent R rho
  have hlocal (v : CellTag) (hv : v∈S) :
      (innerRadius v.1)^5≤ angularCost (156*M)*
        ∑i : PaletteIndex M,(ownedTags A B T Continue M hM v i).card := by
    obtain ⟨i,hi⟩ := stop_owned_lower_bound A B T Continue M C N hM theta htheta hscale
      model region parent R rho hreg hboundary hcover v hv
    have hs : (ownedTags A B T Continue M hM v i).card≤
        ∑j : PaletteIndex M,(ownedTags A B T Continue M hM v j).card :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((ownedTags A B T Continue M hM v j).card))
        (Finset.mem_univ i)
    exact hi.trans (Nat.mul_le_mul_left _ hs)
  calc
    _≤∑v∈S,angularCost (156*M)*∑i : PaletteIndex M,
        (ownedTags A B T Continue M hM v i).card := Finset.sum_le_sum hlocal
    _=angularCost (156*M)*(∑i : PaletteIndex M,∑v∈S,
        (ownedTags A B T Continue M hM v i).card) := by
      rw [←Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _≤ angularCost (156*M)*(∑i : PaletteIndex M,
        2*((sourceOrbitRunTags A i.val (paletteProjection M hM i))∩
          leftWordBall parent (R+rho)).card) := by
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum (fun i _ =>
        owned_tag_sum_bound A B T Continue M C N hM theta model region parent R rho i)
    _=_ := by rw [←Finset.mul_sum];ring

/-- All stops are summed; overlap and local charge cost have been derived. -/
theorem angular_stops_energy_bound
    (A B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (M C N : ℕ)
    (hM : 1≤ M) (theta : ℝ) (htheta : 0< theta)
    (hscale : 16≤(M : ℝ)*theta)
    (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (parent : Point 2) (R rho : ℕ)
    (hreg : SourceRegularThrough A C N)
    (hboundary : ∀a∈B,a∈A ∧ ∃s : Letter 2,a*s.value∉A)
    (hcover : ∀v∈angularStops A B T Continue M C N theta model region parent R rho,
      ∀z∈leftWordBall v.2 (innerRadius v.1/8),
        z∈A → (∃s : Letter 2,z*s.value∉A) → z∈B) :
    (∑v∈angularStops A B T Continue M C N theta model region parent R rho,
      (innerRadius v.1 : ℝ)^5)≤
        (angularCost (156*M) : ℝ)*2*((directionPalette M).card : ℝ)*
          ((156*M : ℕ) : ℝ)*
            leftHorizontalEnergy (cutIndicator A) parent (R+rho+156*M) := by
  let S := angularStops A B T Continue M C N theta model region parent R rho
  let E := leftHorizontalEnergy (cutIndicator A) parent (R+rho+156*M)
  have hnat := angular_stops_nat_bound A B T Continue M C N hM theta htheta hscale
    model region parent R rho hreg hboundary hcover
  have hcast :
      (∑v∈S,(innerRadius v.1 : ℝ)^5)≤
        (angularCost (156*M) : ℝ)*2*
          ∑i : PaletteIndex M,
            (((sourceOrbitRunTags A i.val (paletteProjection M hM i))∩
              leftWordBall parent (R+rho)).card : ℝ) := by
    exact_mod_cast hnat
  have hsum :
      (∑i : PaletteIndex M,
        (((sourceOrbitRunTags A i.val (paletteProjection M hM i))∩
          leftWordBall parent (R+rho)).card : ℝ))≤
      ((directionPalette M).card : ℝ)*((156*M : ℕ) : ℝ)*E := by
    calc
      _≤∑_i : PaletteIndex M,((156*M : ℕ) : ℝ)*E := by
        apply Finset.sum_le_sum
        intro i _
        exact global_tag_card_energy A i.val (paletteProjection M hM i)
          (directionPalette_spec M hM i.val i.property).2.2 parent (R+rho)
      _=_ := by
        have hc : Fintype.card (PaletteIndex M)=(directionPalette M).card := Fintype.card_coe _
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
        ring
  have hmul := mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ)≤(angularCost (156*M) : ℝ)*2)
  exact hcast.trans (by simpa only [E,mul_assoc] using hmul)

/-- Actual enlarged-boundary geometry, not an assumed endpoint-owner map. -/
theorem actual_boundary_coverage (A : Finset (Point 2)) (parent : Point 2)
    (R rho : ℕ) (hrho : rho≤ R) (v : CellTag)
    (hcenter : v.2∈leftWordBall parent R) (hrad : innerRadius v.1≤ rho)
    (z : Point 2) (hz : z∈leftWordBall v.2 (innerRadius v.1/8))
    (hzA : z∈A) (hout : ∃s : Letter 2,z*s.value∉A) :
    z∈actualBoundaryStarts A parent (100*R) := by
  have hzrho : z∈leftWordBall v.2 rho :=
    L1AngularRunCharge.leftBall_mono v.2 ((Nat.div_le_self _ _).trans hrad) hz
  have hzbig : z∈leftWordBall parent (100*R) :=
    L1AngularRunCharge.leftBall_mono parent (by omega)
      (leftWordBall_subset_of_center_mem hcenter hzrho)
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hzA,hzbig⟩,hout⟩

/-- The actual local source application, with the original explicit horizon. -/
theorem regular_actual_angular_packing
    (A : Finset (Point 2)) (C N T M : ℕ)
    (hM : 1≤ M) (theta : ℝ) (htheta : 0< theta)
    (hscale : 16≤(M : ℝ)*theta)
    (parent : Point 2) (R rho : ℕ) (hrho : rho≤ R)
    (Continue : ℕ → Point 2 → CellTag → Prop)
    (model : CellTag → VerticalModel) (region : CellTag → Finset (Point 2))
    (hreg : SourceRegularThrough A C N) (hN : R+rho+156*M≤ N) :
    (∑v∈angularStops A (actualBoundaryStarts A parent (100*R)) T Continue
        M C N theta model region parent R rho,(innerRadius v.1 : ℝ)^5)≤
      (angularCost (156*M) : ℝ)*2*((directionPalette M).card : ℝ)*
        ((156*M : ℕ) : ℝ)*(C : ℝ)^5*((R+rho+156*M : ℕ) : ℝ)^5 := by
  let B := actualBoundaryStarts A parent (100*R)
  have hb : ∀a∈B,a∈A ∧ ∃s : Letter 2,a*s.value∉A := by
    intro a ha
    obtain ⟨haAB,hcross⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_inter.mp haAB).1,hcross⟩
  have hcover : ∀v∈angularStops A B T Continue M C N theta model region parent R rho,
      ∀z∈leftWordBall v.2 (innerRadius v.1/8),
        z∈A → (∃s : Letter 2,z*s.value∉A) → z∈B := by
    intro v hv z hz hzA hout
    obtain ⟨_hv,hcenter,hrad,_hdata⟩ := Finset.mem_filter.mp hv
    exact actual_boundary_coverage A parent R rho hrho v hcenter hrad z hz hzA hout
  have h := angular_stops_energy_bound A B T Continue M C N hM theta htheta hscale
    model region parent R rho hreg hb hcover
  have he := hreg.2.2.1 parent (R+rho+156*M) (by omega) hN
  have hm := mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ)≤
      (angularCost (156*M) : ℝ)*2*((directionPalette M).card : ℝ)*((156*M : ℕ) : ℝ))
  exact h.trans (by simpa only [mul_assoc] using hm)

/-- One palette and every cost constant are fixed from theta BEFORE all cuts,
regularity parameters, stopping criteria, scales and actual model families. -/
theorem exists_uniform_actual_angular_packing (theta : ℝ) (htheta : 0< theta) :
    ∃M : ℕ,1≤ M ∧ 16≤(M : ℝ)*theta ∧
      ∀(A : Finset (Point 2))(C N T : ℕ)(parent : Point 2)(R rho : ℕ),
        rho≤ R → ∀(Continue : ℕ → Point 2 → CellTag → Prop)
          (model : CellTag → VerticalModel)(region : CellTag → Finset (Point 2)),
          SourceRegularThrough A C N → R+rho+156*M≤ N →
          (∑v∈angularStops A (actualBoundaryStarts A parent (100*R)) T Continue
              M C N theta model region parent R rho,(innerRadius v.1 : ℝ)^5)≤
            (angularCost (156*M) : ℝ)*2*((directionPalette M).card : ℝ)*
              ((156*M : ℕ) : ℝ)*(C : ℝ)^5*((R+rho+156*M : ℕ) : ℝ)^5 := by
  obtain ⟨M,hMt⟩ := exists_nat_gt (16/theta)
  have hM0 : (0 : ℝ)< M := (div_pos (by norm_num : (0 : ℝ)<16) htheta).trans hMt
  have hMn : 0< M := by exact_mod_cast hM0
  have hM : 1≤ M := by omega
  have hs : 16≤(M : ℝ)*theta := ((div_lt_iff₀ htheta).mp hMt).le
  refine ⟨M,hM,hs,?_⟩
  intro A C N T parent R rho hrho Continue model region hreg hN
  exact regular_actual_angular_packing A C N T M hM theta htheta hs parent R rho hrho
    Continue model region hreg hN

end
end RicciVerification.L1CoherentAngularPacking
end

#print axioms RicciVerification.L1CoherentAngularPacking.VerticalModel
#print axioms RicciVerification.L1CoherentAngularPacking.modelAlpha
#print axioms RicciVerification.L1CoherentAngularPacking.modelBeta
#print axioms RicciVerification.L1CoherentAngularPacking.model_coefficientVector
#print axioms RicciVerification.L1CoherentAngularPacking.model_mass
#print axioms RicciVerification.L1CoherentAngularPacking.modelPivot
#print axioms RicciVerification.L1CoherentAngularPacking.modelPivot_dominant
#print axioms RicciVerification.L1CoherentAngularPacking.parentNode
#print axioms RicciVerification.L1CoherentAngularPacking.oldTop
#print axioms RicciVerification.L1CoherentAngularPacking.newRootStops
#print axioms RicciVerification.L1CoherentAngularPacking.mem_newRootStops
#print axioms RicciVerification.L1CoherentAngularPacking.oldTop_valid
#print axioms RicciVerification.L1CoherentAngularPacking.pointCell_eq_of_member
#print axioms RicciVerification.L1CoherentAngularPacking.newRoot_same_level
#print axioms RicciVerification.L1CoherentAngularPacking.newRoot_intervals_ordered
#print axioms RicciVerification.L1CoherentAngularPacking.innerRadius_monotone
#print axioms RicciVerification.L1CoherentAngularPacking.angular_time_growth
#print axioms RicciVerification.L1CoherentAngularPacking.oldTop_radius
#print axioms RicciVerification.L1CoherentAngularPacking.card_le_two_of_no_three
#print axioms RicciVerification.L1CoherentAngularPacking.PaletteIndex
#print axioms RicciVerification.L1CoherentAngularPacking.paletteWord
#print axioms RicciVerification.L1CoherentAngularPacking.paletteWord_spec
#print axioms RicciVerification.L1CoherentAngularPacking.paletteProjection
#print axioms RicciVerification.L1CoherentAngularPacking.crossingPoint
#print axioms RicciVerification.L1CoherentAngularPacking.seedSet
#print axioms RicciVerification.L1CoherentAngularPacking.endpointWindow
#print axioms RicciVerification.L1CoherentAngularPacking.AngularModelData
#print axioms RicciVerification.L1CoherentAngularPacking.angularStops
#print axioms RicciVerification.L1CoherentAngularPacking.ownedTags
#print axioms RicciVerification.L1CoherentAngularPacking.angularCost
#print axioms RicciVerification.L1CoherentAngularPacking.seed_offset_card_le
#print axioms RicciVerification.L1CoherentAngularPacking.stop_owned_lower_bound
#print axioms RicciVerification.L1CoherentAngularPacking.owned_tag_overlap
#print axioms RicciVerification.L1CoherentAngularPacking.ownedTags_subset_global
#print axioms RicciVerification.L1CoherentAngularPacking.global_tag_card_energy
#print axioms RicciVerification.L1CoherentAngularPacking.owned_tag_sum_bound
#print axioms RicciVerification.L1CoherentAngularPacking.angular_stops_nat_bound
#print axioms RicciVerification.L1CoherentAngularPacking.angular_stops_energy_bound
#print axioms RicciVerification.L1CoherentAngularPacking.actual_boundary_coverage
#print axioms RicciVerification.L1CoherentAngularPacking.regular_actual_angular_packing
#print axioms RicciVerification.L1CoherentAngularPacking.exists_uniform_actual_angular_packing