module

public import RicciVerification.HeisenbergWideModelFamily
public import RicciVerification.L1TiltedBoundaryConcentration
public import RicciVerification.L1CrossingPlaneWitness
public import RicciVerification.L1NestedMarkedPacking
public import RicciVerification.L1BoundaryTube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-! Derived active tilted-model contraction on the ACTUAL inner hierarchy.

This implements a separately credited mathematical_review AI draft, with
primary elaboration fixes as recorded. The author participated in the
nested-net, finite sampling, plane-center, TwoModel and tilted-concentration
drafts and shared NY/CK planning, and is excluded from independent review of
these bodies and those authored imported implementations.

The geometric tilt condition is gamma!=0 and four actual physical
characteristic-center bounds <=2*rho*radius. At a positive scale it is
equivalent to dominantNormals rho for the genuine normalized pulled plane.
The actual model choice and strict wide approximation/error predicate are
reused from the separately authored HeisenbergWideModelFamily supplier.

K and W=5+14*(K+4) are chosen before the lag. For rho>=10 a fixed L>=1 is
chosen with M=16^L large enough for both the characteristic-tube horizon
and the actual lower radius gap. Only then are the positive error tolerance
and sampling cutoff chosen. The active mark is SUCCESSFUL approximation
AND geometric tilt AND radius>=cutoff. Failed active approximation is a
separate charged mark. No stability at smaller radii is asserted.

All fine centers are actual boundaryStarts A in the actual constructed
innerNet. The actual coarse fiber is a literal filtered innerNet/innerCluster
intersection. Separation, membership in the coarse word ball of radius 5R,
and its fifth-power mass identity are derived. For a failed parent,
original regularity and actual source boundary packing give the 6^5*B^10
bound. For a successful parent with a nonempty marked fine fiber, exact
model identities, crossing witnesses and TiltedBoundaryConcentration give
mass<=R^5/32. Its derived physical center proximity and coarse-cell outer
bound also FORCE the parent to be geometrically tilted. Neither propagation,
center proximity, contraction nor a fiber packing bound is assumed.

The resulting actual local inequality is instantiated in Root's finite
hierarchy accounting theorem, with its top-L-level remainder and the full
failed-active-model mass retained. Original SourceRegularThrough and the
displayed 5R+r<=N horizons are unchanged. No boundary-profile preservation,
small-boundary/corona/intrinsic-graph construction, bound for failed model
mass or top/bottom mass, or H5 NY endpoint is concluded.

Owned model choice, covariance, crossing/packing, hierarchy and accounting
suppliers retain their separately recorded provenance. Canonical finite
sums/filters, group operations, ordered powers, Archimedean choices and
proof-producing arithmetic retain the pinned Lean/Mathlib original
authorship and Apache 2.0 notices. No canonical source is copied or edited. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology Pointwise symmDiff BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1HierarchyTiltedContraction
noncomputable section
open Lattice L1Perimeter
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation HeisenbergSymmetricCoordinates
open HeisenbergTileRightActionLimits HeisenbergHalfspaceTileSampling
open HeisenbergWideModelFamily
open L1OrientedPlaneStability L1CharacteristicCenterStability
open L1CharacteristicCenterCovariance L1CrossingPlaneWitness
open L1UniformPlaneTileSampling L1TwoModelPlaneComparison
open L1TiltedBoundaryConcentration L1NestedInnerCells L1NestedMarkedPacking
attribute [local instance] Classical.propDecidable

def GeometricallyTilted (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma : ℝ)
    (a : Point 2) (r : ℕ) : Prop :=
  gamma≠0 ∧ ∀i : Fin 2,
    |(characteristicCenter alpha beta gamma).1 i-(a.x i : ℝ)|≤2*rho*(r : ℝ) ∧
      |(characteristicCenter alpha beta gamma).2 i-(a.y i : ℝ)|≤2*rho*(r : ℝ)

theorem innerRadius_add (j L : ℕ) :
    innerRadius (j+L)=16^L*innerRadius j := by
  unfold innerRadius
  rw [pow_add]
  ring

theorem fine_radius_le_coarse (j L : ℕ) : innerRadius j≤ innerRadius (j+L) := by
  have hM : 1≤16^L := one_le_pow₀ (by norm_num : (1 : ℕ)≤16)
  rw [innerRadius_add]
  simpa only [one_mul] using Nat.mul_le_mul hM (le_refl (innerRadius j))

theorem normalized_dominance_of_raw_ratios
    (alpha beta : Fin 2→ℝ) (gamma d rho : ℝ)
    (hf : coefficientFunctional alpha beta gamma≠0)
    (hA : ∀i,|alpha i|≤rho*|gamma|) (hB : ∀i,|beta i|≤rho*|gamma|) :
    (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1∈dominantNormals rho := by
  refine ⟨normalizedCoordinatePlane_unit _ hf _,?_⟩
  let N := ‖functionalNormal (euclideanFunctional (coefficientFunctional alpha beta gamma))‖
  have hcoef (i : Fin 5) :
      sourceCoefficient (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1 i=
        originalCoefficientVector alpha beta gamma i/N :=
    sourceCoefficient_normalized_affine alpha beta gamma d i
  have hraw (i : Fin 4) : |originalCoefficientVector alpha beta gamma i.castSucc|≤rho*|gamma| := by
    fin_cases i
    · change |alpha 0|≤rho*|gamma|
      exact hA 0
    · change |alpha 1|≤rho*|gamma|
      exact hA 1
    · change |beta 0|≤rho*|gamma|
      exact hB 0
    · change |beta 1|≤rho*|gamma|
      exact hB 1
  have hlast : originalCoefficientVector alpha beta gamma (4 : Fin 5)=gamma := rfl
  intro i
  change |sourceCoefficient
      (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1 i.castSucc|≤
    rho*|sourceCoefficient
      (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1 4|
  rw [hcoef i.castSucc,hcoef 4,hlast,abs_div,abs_div]
  calc
    _≤(rho*|gamma|)/|N| := div_le_div_of_nonneg_right (hraw i) (abs_nonneg N)
    _=rho*(|gamma|/|N|) := by ring

theorem tilted_pulled_dominance
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ)
    (a : Point 2) (r : ℕ) (hr : 1≤r)
    (ht : GeometricallyTilted rho alpha beta gamma a r) :
    (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify a)) (r : ℝ)).1∈
      dominantNormals rho := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  let q := pointEquiv 2 (realify a)
  let ap := recenterAlpha alpha gamma q (r : ℝ)
  let bp := recenterBeta beta gamma q (r : ℝ)
  let gp := recenterGamma gamma (r : ℝ)
  let dp := recenterConstant alpha beta gamma d q
  have hf : coefficientFunctional alpha beta gamma≠0 :=
    coefficientFunctional_ne_zero alpha beta gamma (Or.inr (Or.inr ht.1))
  have hf' : coefficientFunctional ap bp gp≠0 :=
    recenter_functional_ne_zero alpha beta gamma q (r : ℝ) hrp.ne' hf
  have he := effectiveHorizontalCoefficients_center alpha beta gamma ht.1 q
  have hgp : |gp|=(r : ℝ)^2*|gamma| := by
    simp only [gp,recenterGamma,abs_mul,abs_of_nonneg (sq_nonneg (r : ℝ))]
  have hA (i : Fin 2) : |ap i|≤rho*|gp| := by
    have hidentity := congrArg (fun u : HorizontalSpace 2 => u.1 i) he
    change alpha i-gamma*(a.y i : ℝ)/2=
      gamma*((characteristicCenter alpha beta gamma).2 i-(a.y i : ℝ))/2 at hidentity
    change |(r : ℝ)*(alpha i-gamma*(a.y i : ℝ)/2)|≤rho*|gp|
    rw [hidentity,abs_mul,abs_of_pos hrp,abs_div,abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ)<2),hgp]
    have h := mul_le_mul_of_nonneg_left (ht.2 i).2
      (mul_nonneg hrp.le (abs_nonneg gamma))
    nlinarith only [h]
  have hB (i : Fin 2) : |bp i|≤rho*|gp| := by
    have hidentity := congrArg (fun u : HorizontalSpace 2 => u.2 i) he
    change beta i+gamma*(a.x i : ℝ)/2=
      gamma*((a.x i : ℝ)-(characteristicCenter alpha beta gamma).1 i)/2 at hidentity
    change |(r : ℝ)*(beta i+gamma*(a.x i : ℝ)/2)|≤rho*|gp|
    rw [hidentity,abs_mul,abs_of_pos hrp,abs_div,abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ)<2),hgp,abs_sub_comm]
    have h := mul_le_mul_of_nonneg_left (ht.2 i).1
      (mul_nonneg hrp.le (abs_nonneg gamma))
    nlinarith only [h]
  exact normalized_dominance_of_raw_ratios ap bp gp dp rho hf' hA hB

theorem word_ball_horizontal_bounds (a b : Point 2) (D : ℕ)
    (hb : b∈leftWordBall a D) (i : Fin 2) :
    |(b.x i : ℝ)-(a.x i : ℝ)|≤(D : ℝ) ∧
      |(b.y i : ℝ)-(a.y i : ℝ)|≤(D : ℝ) := by
  have h := wordBall_coordinate_bounds ((mem_leftWordBall a b).mp hb)
  have hex : (a⁻¹*b).x i=b.x i-a.x i := by simp only [mul_x,inv_x];ring
  have hey : (a⁻¹*b).y i=b.y i-a.y i := by simp only [mul_y,inv_y];ring
  have hx : |b.x i-a.x i|≤(D : ℤ) := by simpa only [hex] using h.1 i
  have hy : |b.y i-a.y i|≤(D : ℤ) := by simpa only [hey] using h.2.1 i
  constructor
  · exact_mod_cast hx
  · exact_mod_cast hy

theorem parent_center_margin (rho r R : ℝ) (hrho : 10≤rho)
    (hr : 0≤r) (hR : 0≤R) (hgap : 2*r≤R) :
    (2*rho+1)*r+5*R≤2*rho*R := by
  have h1 := mul_le_mul_of_nonneg_left hgap
    (by linarith only [hrho] : (0 : ℝ)≤2*rho+1)
  have h2 := mul_nonneg (by linarith only [hrho] : (0 : ℝ)≤rho-11/2) hR
  nlinarith only [h1,h2]

theorem parent_tilted_of_fine_proximity
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma : ℝ)
    (a b : Point 2) (r R : ℕ) (hrho : 10≤rho) (hgap : 2*r≤R)
    (hg : gamma≠0) (hb : b∈leftWordBall a (5*R))
    (hnear : dist (characteristicCenter alpha beta gamma)
      (pointEquiv 2 (realify b)).1≤(2*rho+1)*(r : ℝ)) :
    GeometricallyTilted rho alpha beta gamma a R := by
  have hnonneg : 0≤(2*rho+1)*(r : ℝ) :=
    mul_nonneg (by linarith only [hrho] : (0 : ℝ)≤2*rho+1) (Nat.cast_nonneg r)
  have hcoordinates := horizontal_bounds_of_physical_distance b
    (characteristicCenter alpha beta gamma) ((2*rho+1)*(r : ℝ)) hnonneg hnear
  have hmargin := parent_center_margin rho (r : ℝ) (R : ℝ) hrho
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hgap)
  refine ⟨hg,?_⟩
  intro i
  have hword := word_ball_horizontal_bounds a b (5*R) hb i
  have hx := abs_sub_le ((characteristicCenter alpha beta gamma).1 i) (b.x i : ℝ) (a.x i : ℝ)
  have hy := abs_sub_le ((characteristicCenter alpha beta gamma).2 i) (b.y i : ℝ) (a.y i : ℝ)
  have hcx : |(characteristicCenter alpha beta gamma).1 i-(b.x i : ℝ)|≤(2*rho+1)*(r : ℝ) := by
    rw [abs_sub_comm]
    exact (hcoordinates i).1
  have hcy : |(characteristicCenter alpha beta gamma).2 i-(b.y i : ℝ)|≤(2*rho+1)*(r : ℝ) := by
    rw [abs_sub_comm]
    exact (hcoordinates i).2
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hword
  constructor <;> linarith only [hx,hy,hcx,hcy,hword.1,hword.2,hmargin]

theorem pulled_dominance_tilted
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ)
    (a : Point 2) (r : ℕ) (hr : 1≤r)
    (hd : (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify a)) (r : ℝ)).1∈
      dominantNormals rho) :
    GeometricallyTilted rho alpha beta gamma a r := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  let q := pointEquiv 2 (realify a)
  let ap := recenterAlpha alpha gamma q (r : ℝ)
  let bp := recenterBeta beta gamma q (r : ℝ)
  let gp := recenterGamma gamma (r : ℝ)
  let dp := recenterConstant alpha beta gamma d q
  have hgammaN := dominant_gamma_ne_zero rho _ hd
  have hg : gamma≠0 := root_gamma_ne_zero_of_recenteredPlane
    alpha beta gamma d q (r : ℝ) hrp.ne' hgammaN
  have hgp : gp≠0 := (recenterGamma_ne_zero_iff gamma (r : ℝ) hrp.ne').mpr hg
  have hcent : normalCenter
      (recenteredPlane alpha beta gamma d q (r : ℝ)).1=
        characteristicCenter ap bp gp :=
    normalCenter_normalized_affine ap bp gp dp hgp
  have hcov := characteristicCenter_sub_recenter alpha beta gamma hg q (r : ℝ) hrp.ne'
  refine ⟨hg,?_⟩
  intro i
  have hbounds := dominant_center_bounds rho _ hd i
  rw [hcent] at hbounds
  have hx := congrArg (fun u : HorizontalSpace 2 => u.1 i) hcov
  have hy := congrArg (fun u : HorizontalSpace 2 => u.2 i) hcov
  change (characteristicCenter alpha beta gamma).1 i-(a.x i : ℝ)=
    (r : ℝ)*(characteristicCenter ap bp gp).1 i at hx
  change (characteristicCenter alpha beta gamma).2 i-(a.y i : ℝ)=
    (r : ℝ)*(characteristicCenter ap bp gp).2 i at hy
  constructor
  · rw [hx,abs_mul,abs_of_pos hrp]
    have h := mul_le_mul_of_nonneg_left hbounds.1 hrp.le
    nlinarith only [h]
  · rw [hy,abs_mul,abs_of_pos hrp]
    have h := mul_le_mul_of_nonneg_left hbounds.2 hrp.le
    nlinarith only [h]

theorem geometric_tilt_iff_pulled_dominance
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ)
    (a : Point 2) (r : ℕ) (hr : 1≤r) :
    GeometricallyTilted rho alpha beta gamma a r ↔
      (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify a)) (r : ℝ)).1∈dominantNormals rho :=
  ⟨tilted_pulled_dominance rho alpha beta gamma d a r hr,
    pulled_dominance_tilted rho alpha beta gamma d a r hr⟩

/-- The literal identity needed by TwoModel is paid from actual covariance
and positive oriented normalization, rather than inserted as a premise. -/
theorem actual_model_clip_identity (m : AffineModel) (a b : Point 2)
    (r K P : ℕ) (hr : 1≤r)
    (hf : coefficientFunctional m.alpha m.beta m.gamma≠0)
    (hc : b • integerBox 2 ((K+4)*r)⊆a • integerBox 2 P) :
    recenteredClip b (integerBox 2 ((K+4)*r)) (modelCut m a P)=
      finitePlaneModel r K (modelPlane m b (r : ℝ)) := by
  apply recenteredClip_planar_eq_finitePlaneModel m.alpha m.beta m.gamma m.d a b r K P
    (modelPlane m b (r : ℝ)) hc
  intro x _hx
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  let q := pointEquiv 2 (realify b)
  let ap := recenterAlpha m.alpha m.gamma q (r : ℝ)
  let bp := recenterBeta m.beta m.gamma q (r : ℝ)
  let gp := recenterGamma m.gamma (r : ℝ)
  let dp := recenterConstant m.alpha m.beta m.gamma m.d q
  let f := coefficientFunctional ap bp gp
  have hf' : f≠0 := recenter_functional_ne_zero m.alpha m.beta m.gamma q (r : ℝ) hrp.ne' hf
  have hphase := normalizedCoordinatePlane_phase f hf' (-dp)
    (toSymmetric (normalizedLatticePoint (r : ℝ) x))
  change (modelPlane m b (r : ℝ)).2<
      pullbackFunctional (modelPlane m b (r : ℝ)).1
        (toSymmetric (normalizedLatticePoint (r : ℝ) x)) ↔
      -dp<f (toSymmetric (normalizedLatticePoint (r : ℝ) x)) at hphase
  rw [hphase]
  have hvalue := normalized_source_affine_value m.alpha m.beta m.gamma m.d b x (r : ℝ) hrp.ne'
  change f (toSymmetric (normalizedLatticePoint (r : ℝ) x))+
    symmetricAffineValue m.alpha m.beta m.gamma m.d b=
      symmetricAffineValue m.alpha m.beta m.gamma m.d (b*x) at hvalue
  have hdp : dp=symmetricAffineValue m.alpha m.beta m.gamma m.d b :=
    coordinateAffineValue_point m.alpha m.beta m.gamma m.d b
  rw [←hdp] at hvalue
  constructor <;> intro h <;> linarith only [h,hvalue]

def tiltedMark (W : ℕ) (delta : ℝ) (r0 : ℕ) (rho : ℝ)
    (A : Finset (Point 2)) (j : ℕ) (a : Point 2) : Prop :=
  r0≤ innerRadius j ∧ Good W delta A a (innerRadius j) ∧
    GeometricallyTilted rho
      (modelAt W delta A a (innerRadius j)).alpha
      (modelAt W delta A a (innerRadius j)).beta
      (modelAt W delta A a (innerRadius j)).gamma a (innerRadius j)

def failedMark (W : ℕ) (delta : ℝ) (r0 : ℕ)
    (A : Finset (Point 2)) (j : ℕ) (a : Point 2) : Prop :=
  r0≤ innerRadius j ∧ ¬Good W delta A a (innerRadius j)

def markedFineFiber (A : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) : Finset (Point 2) :=
  (innerNet (boundaryStarts A) j).filter
    (fun b => b∈innerCluster (boundaryStarts A) J a ∧ mark j b)

theorem mem_markedFineFiber (A : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a b : Point 2) :
    b∈markedFineFiber A mark j J a ↔
      b∈innerNet (boundaryStarts A) j ∧ b∈innerCluster (boundaryStarts A) J a ∧ mark j b := by
  simp only [markedFineFiber,Finset.mem_filter]

theorem markedFineFiber_separated (A : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) :
    WordSeparated (innerRadius j) (markedFineFiber A mark j J a) := by
  intro b hb c hc hbc
  exact innerNet_separated (boundaryStarts A) j b
    ((mem_markedFineFiber A mark j J a b).mp hb).1 c
    ((mem_markedFineFiber A mark j J a c).mp hc).1 hbc

theorem markedFineFiber_crossings (A : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) :
    ∀b∈markedFineFiber A mark j J a,b∈A ∧ ∃s : Letter 2,b*s.value∉A := by
  intro b hb
  have h := innerNet_subset (boundaryStarts A) j
    ((mem_markedFineFiber A mark j J a b).mp hb).1
  exact Finset.mem_filter.mp h

theorem markedFineFiber_outer (A : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) :
    ∀b∈markedFineFiber A mark j J a,b∈leftWordBall a (5*innerRadius J) := by
  intro b hb
  exact innerCluster_outer (boundaryStarts A) J a
    ((mem_markedFineFiber A mark j J a b).mp hb).2.1

theorem fiberMass_eq_actual_fiber (A : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) :
    fiberMass (boundaryStarts A) mark j J a=
      ((markedFineFiber A mark j J a).card : ℝ)*(innerRadius j : ℝ)^5 := by
  calc
    _=∑_b∈markedFineFiber A mark j J a,(innerRadius j : ℝ)^5 := by
      unfold fiberMass markedFineFiber nodeWeight
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hc : b∈innerCluster (boundaryStarts A) J a <;>
        by_cases hm : mark j b <;> simp only [hc,hm,ite_true,ite_false,and_self,and_false,false_and]
    _=_ := by simp

theorem universal_fiber_mass_bound {A : Finset (Point 2)} {B N : ℕ}
    (hreg : SourceRegularThrough A B N) (mark : ℕ→Point 2→Prop)
    (j L : ℕ) (a : Point 2)
    (hN : 5*innerRadius (j+L)+innerRadius j≤N) :
    fiberMass (boundaryStarts A) mark j (j+L) a≤
      (6 : ℝ)^5*(B : ℝ)^10*(innerRadius (j+L) : ℝ)^5 := by
  let S := markedFineFiber A mark j (j+L) a
  have hr : 1≤ innerRadius j := Nat.succ_le_iff.mpr (innerRadius_pos j)
  have hR := fine_radius_le_coarse j L
  have hp := sourceRegularThrough_boundary_packing hreg a hr hN
    (markedFineFiber_outer A mark j (j+L) a)
    (markedFineFiber_separated A mark j (j+L) a)
    (markedFineFiber_crossings A mark j (j+L) a)
  have hrad : 5*innerRadius (j+L)+innerRadius j≤6*innerRadius (j+L) := by omega
  have hNat : S.card*(innerRadius j)^5≤6^5*B^10*(innerRadius (j+L))^5 := by
    calc
      _≤B^10*(5*innerRadius (j+L)+innerRadius j)^5 := hp
      _≤B^10*(6*innerRadius (j+L))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 5)
      _=_ := by ring
  rw [fiberMass_eq_actual_fiber]
  exact_mod_cast hNat

theorem inactive_fiber_zero (W r0 : ℕ) (delta rho : ℝ)
    (A : Finset (Point 2)) (j J : ℕ) (a : Point 2) (h : ¬r0≤ innerRadius j) :
    fiberMass (boundaryStarts A) (tiltedMark W delta r0 rho A) j J a=0 := by
  unfold fiberMass nodeWeight tiltedMark
  simp only [h,false_and,ite_false,ite_self,Finset.sum_const_zero]

/-- All constants precede the cut. K/W precede rho and the lag; the lag is
fixed before the sampling cutoff and error tolerance. -/
theorem exists_actual_hierarchy_tilted_contraction :
    ∃K W : ℕ,1≤K ∧ W=5+14*(K+4) ∧
      ∀rho : ℝ,10≤rho → ∀B : ℕ,
        ∃C L r0 : ℕ,∃delta : ℝ,
          8≤C ∧ 2*rho+1≤(C : ℝ) ∧ 1≤L ∧ 1≤r0 ∧ 0<delta ∧
          56*C+1≤16^L ∧ 2*(56*C+1)*B^2≤16^L ∧
          (∀(A : Finset (Point 2))(N j : ℕ)(a : Point 2),
            SourceRegularThrough A B N →
            a∈innerNet (boundaryStarts A) (j+L) →
            5*innerRadius (j+L)+innerRadius j≤N →
            fiberMass (boundaryStarts A) (tiltedMark W delta r0 rho A) j (j+L) a≤
              (1/2 : ℝ)*nodeWeight (tiltedMark W delta r0 rho A) (j+L) a+
                ((6 : ℝ)^5*(B : ℝ)^10)*
                  nodeWeight (failedMark W delta r0 A) (j+L) a) ∧
          (∀(A : Finset (Point 2))(N T : ℕ),
            SourceRegularThrough A B N → L≤T →
            (∀j∈Finset.range (T-L),5*innerRadius (j+L)+innerRadius j≤N) →
            (∑j∈Finset.range T,
              levelMass (boundaryStarts A) (tiltedMark W delta r0 rho A) j)≤
              2*(∑j∈Finset.range L,
                levelMass (boundaryStarts A) (tiltedMark W delta r0 rho A) ((T-L)+j))+
                2*((6 : ℝ)^5*(B : ℝ)^10)*
                  (∑j∈Finset.range T,
                    levelMass (boundaryStarts A) (failedMark W delta r0 A) j)) := by
  let H0 := sourcePlaneWitnessRadius
  have hH0 : 0≤H0 := sourcePlaneWitnessRadius_pos.le
  obtain ⟨K,hK,hcover,hselected⟩ := exists_tilted_boundary_concentration H0 hH0
  let W : ℕ := 5+14*(K+4)
  have hWK : K+4≤W := by dsimp only [W];omega
  refine ⟨K,W,hK,rfl,?_⟩
  intro rho hrho B
  have hrho0 : 0≤rho := by linarith only [hrho]
  obtain ⟨C,hC8,hCrho,hcounter⟩ := hselected rho hrho0
  let target : ℕ := max 16 (max (56*C+1) (2*(56*C+1)*B^2))
  obtain ⟨L,hLarge⟩ := pow_unbounded_of_one_lt target (by norm_num : (1 : ℕ)<16)
  have hM16 : 16≤16^L := (le_max_left 16 _).trans hLarge.le
  have hMHorizon : 56*C+1≤16^L :=
    (le_max_left _ _).trans ((le_max_right 16 _).trans hLarge.le)
  have hMGap : 2*(56*C+1)*B^2≤16^L :=
    (le_max_right _ _).trans ((le_max_right 16 _).trans hLarge.le)
  have hL : 1≤L := by
    by_contra h
    have hz : L=0 := by omega
    simp only [hz,pow_zero] at hM16
    omega
  let M : ℕ := 16^L
  obtain ⟨rCount,deltaCount,hrCount,hdeltaCount,hCount⟩ := hcounter B M
  obtain ⟨rCenter,tauCenter,hrCenter,htauCenter,hCompare⟩ :=
    fixed_observation_center_comparison rho H0 hrho0 hH0 K hcover
  let r0 : ℕ := max rCount rCenter
  let delta : ℝ := min deltaCount
    (min (cappedErrorTolerance M tauCenter)
      (min (crossingErrorTolerance B M) (crossingErrorTolerance B 1)))
  have hdelta : 0<delta := lt_min hdeltaCount
    (lt_min (cappedErrorTolerance_pos M htauCenter)
      (lt_min (crossingErrorTolerance_pos B M) (crossingErrorTolerance_pos B 1)))
  have hdCount : delta≤deltaCount := min_le_left _ _
  have hdCenter : delta≤cappedErrorTolerance M tauCenter :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hdParent : delta≤crossingErrorTolerance B M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdChild : delta≤crossingErrorTolerance B 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr01 : 1≤r0 := hrCount.trans (le_max_left _ _)
  have hlocal :
      ∀(A : Finset (Point 2))(N j : ℕ)(a : Point 2),
        SourceRegularThrough A B N →
        a∈innerNet (boundaryStarts A) (j+L) →
        5*innerRadius (j+L)+innerRadius j≤N →
        fiberMass (boundaryStarts A) (tiltedMark W delta r0 rho A) j (j+L) a≤
          (1/2 : ℝ)*nodeWeight (tiltedMark W delta r0 rho A) (j+L) a+
            ((6 : ℝ)^5*(B : ℝ)^10)*nodeWeight (failedMark W delta r0 A) (j+L) a := by
    intro A N j a hreg _ha hN
    let r := innerRadius j
    let R := innerRadius (j+L)
    let mark := tiltedMark W delta r0 rho A
    let S := markedFineFiber A mark j (j+L) a
    let parent := modelAt W delta A a R
    have hr1 : 1≤r := Nat.succ_le_iff.mpr (innerRadius_pos j)
    have hRr : r≤R := fine_radius_le_coarse j L
    have hscale : R=M*r := innerRadius_add j L
    have hcap : R≤M*r := hscale.le
    have hgap : 2*(56*C+1)*B^2*r≤R := by
      rw [hscale]
      exact Nat.mul_le_mul hMGap (le_refl r)
    have h2r : 2*r≤R := by
      rw [hscale]
      exact Nat.mul_le_mul (by omega : 2≤M) (le_refl r)
    have hactiveParent : r0≤r → r0≤R := fun h => h.trans hRr
    have hrightNonneg :
        0≤(1/2 : ℝ)*nodeWeight mark (j+L) a+
          ((6 : ℝ)^5*(B : ℝ)^10)*nodeWeight (failedMark W delta r0 A) (j+L) a :=
      add_nonneg (mul_nonneg (by norm_num) (nodeWeight_nonneg mark (j+L) a))
        (mul_nonneg (by positivity) (nodeWeight_nonneg (failedMark W delta r0 A) (j+L) a))
    by_cases hactive : r0≤r
    · have hParentActive := hactiveParent hactive
      have hrCount' : rCount≤r := (le_max_left _ _).trans hactive
      have hrCenter' : rCenter≤r := (le_max_right _ _).trans hactive
      have hCross : ∀b∈S,b∈A ∧ ∃s : Letter 2,b*s.value∉A :=
        markedFineFiber_crossings A mark j (j+L) a
      have hOuter : ∀b∈S,b∈leftWordBall a (5*R) :=
        markedFineFiber_outer A mark j (j+L) a
      have hSep : WordSeparated r S := markedFineFiber_separated A mark j (j+L) a
      have hChildData (b : Point 2) (hb : b∈S) :
          Good W delta A b r ∧ GeometricallyTilted rho
            (modelAt W delta A b r).alpha (modelAt W delta A b r).beta
            (modelAt W delta A b r).gamma b r := by
        have h := ((mem_markedFineFiber A mark j (j+L) a b).mp hb).2.2
        exact h.2
      have hParentContain (b : Point 2) (hb : b∈S) :
          b • integerBox 2 ((K+4)*r)⊆modelRegion W a R := by
        apply observation_subset_parent_box a b r K (5*R) (W*R) hr1 (hOuter b hb)
        have hc := Nat.mul_le_mul_left (14*(K+4)) hRr
        calc
          5*R+14*((K+4)*r)=5*R+(14*(K+4))*r := by ring
          _≤5*R+(14*(K+4))*R := Nat.add_le_add (le_refl _) hc
          _=W*R := by dsimp only [W];ring
      have hChildContain (b : Point 2) :
          b • integerBox 2 ((K+4)*r)⊆modelRegion W b r :=
        observation_subset_child_box b r K (W*r) (Nat.mul_le_mul hWK (le_refl r))
      have hParentBall (b : Point 2) (hb : b∈S) :
          leftWordBall b (r+1)⊆modelRegion W a R :=
        (observation_contains_crossing_ball b r K hr1).trans (hParentContain b hb)
      have hChildBall (b : Point 2) :
          leftWordBall b (r+1)⊆modelRegion W b r :=
        (observation_contains_crossing_ball b r K hr1).trans (hChildContain b)
      have hrN : r≤N := (le_trans hRr (by omega : R≤5*R+r)).trans hN
      by_cases hGoodParent : Good W delta A a R
      · by_cases hS : S.Nonempty
        · have hEParent : modelError W A a R parent<delta*(R : ℝ)^6 := hGoodParent
          have hCommonParent :
              B^6*(affineDisagreement A (modelRegion W a R)
                parent.alpha parent.beta parent.gamma parent.d).card<r^6 := by
            apply common_parent_error_small hr1 hcap
            rw [←modelError_eq_affineDisagreement W A a R parent]
            exact hEParent.le.trans (mul_le_mul_of_nonneg_right hdParent (by positivity))
          have hChildError (b : Point 2) (hb : b∈S) :
              modelError W A b r (modelAt W delta A b r)<delta*(r : ℝ)^6 :=
            (hChildData b hb).1
          have hCommonChild (b : Point 2) (hb : b∈S) :
              B^6*(affineDisagreement A (modelRegion W b r)
                (modelAt W delta A b r).alpha (modelAt W delta A b r).beta
                (modelAt W delta A b r).gamma (modelAt W delta A b r).d).card<r^6 := by
            apply common_parent_error_small hr1 (show r≤1*r by omega)
            rw [←modelError_eq_affineDisagreement W A b r (modelAt W delta A b r)]
            exact (hChildError b hb).le.trans (mul_le_mul_of_nonneg_right hdChild (by positivity))
          have hParentWitness (b : Point 2) (hb : b∈S) :
              coefficientFunctional parent.alpha parent.beta parent.gamma≠0 ∧
                ‖(modelPlane parent b (r : ℝ)).1‖=1 ∧
                ∃x∈euclideanCube H0,⟪(modelPlane parent b (r : ℝ)).1,x⟫_ℝ=
                  (modelPlane parent b (r : ℝ)).2 := by
            obtain ⟨hbA,step,hbout⟩ := hCross b hb
            exact crossing_recenteredPlane_cube_witness hreg b step hbA hbout hr1 hrN
              parent.alpha parent.beta parent.gamma parent.d (hParentBall b hb) hCommonParent
          have hChildWitness (b : Point 2) (hb : b∈S) :
              coefficientFunctional (modelAt W delta A b r).alpha
                  (modelAt W delta A b r).beta (modelAt W delta A b r).gamma≠0 ∧
                ‖(modelPlane (modelAt W delta A b r) b (r : ℝ)).1‖=1 ∧
                ∃x∈euclideanCube H0,
                  ⟪(modelPlane (modelAt W delta A b r) b (r : ℝ)).1,x⟫_ℝ=
                    (modelPlane (modelAt W delta A b r) b (r : ℝ)).2 := by
            obtain ⟨hbA,step,hbout⟩ := hCross b hb
            exact crossing_recenteredPlane_cube_witness hreg b step hbA hbout hr1 hrN
              (modelAt W delta A b r).alpha (modelAt W delta A b r).beta
              (modelAt W delta A b r).gamma (modelAt W delta A b r).d (hChildBall b)
              (hCommonChild b hb)
          have hDominant (b : Point 2) (hb : b∈S) :
              (modelPlane (modelAt W delta A b r) b (r : ℝ)).1∈dominantNormals rho :=
            tilted_pulled_dominance rho (modelAt W delta A b r).alpha
              (modelAt W delta A b r).beta (modelAt W delta A b r).gamma
              (modelAt W delta A b r).d b r hr1 (hChildData b hb).2
          have hParentID (b : Point 2) (hb : b∈S) :
              recenteredClip b (integerBox 2 ((K+4)*r)) (modelCut parent a (W*R))=
                finitePlaneModel r K (modelPlane parent b (r : ℝ)) :=
            actual_model_clip_identity parent a b r K (W*R) hr1
              (hParentWitness b hb).1 (hParentContain b hb)
          have hChildID (b : Point 2) (hb : b∈S) :
              recenteredClip b (integerBox 2 ((K+4)*r))
                  (modelCut (modelAt W delta A b r) b (W*r))=
                finitePlaneModel r K (modelPlane (modelAt W delta A b r) b (r : ℝ)) :=
            actual_model_clip_identity (modelAt W delta A b r) b b r K (W*r) hr1
              (hChildWitness b hb).1 (hChildContain b)
          have hPECount :
              modelError W A a R parent≤deltaCount*(R : ℝ)^6 :=
            hEParent.le.trans (mul_le_mul_of_nonneg_right hdCount (by positivity))
          have hQECount (b : Point 2) (hb : b∈S) :
              modelError W A b r (modelAt W delta A b r)≤deltaCount*(r : ℝ)^6 :=
            (hChildError b hb).le.trans (mul_le_mul_of_nonneg_right hdCount (by positivity))
          have hPECenter :
              modelError W A a R parent≤cappedErrorTolerance M tauCenter*(R : ℝ)^6 :=
            hEParent.le.trans (mul_le_mul_of_nonneg_right hdCenter (by positivity))
          have hQECenter (b : Point 2) (hb : b∈S) :
              modelError W A b r (modelAt W delta A b r)≤
                cappedErrorTolerance M tauCenter*(r : ℝ)^6 :=
            (hChildError b hb).le.trans (mul_le_mul_of_nonneg_right hdCenter (by positivity))

          obtain ⟨b0,hb0⟩ := hS
          have hfParent : coefficientFunctional parent.alpha parent.beta parent.gamma≠0 :=
            (hParentWitness b0 hb0).1
          have hGoodHorizon : (56*C+1)*r≤N := by
            have hrad : (56*C+1)*r≤R := by
              rw [hscale]
              exact Nat.mul_le_mul hMHorizon (le_refl r)
            exact hrad.trans ((by omega : R≤5*R+r).trans hN)
          have hPacking := hCount r R N A S a (W*R)
            parent.alpha parent.beta parent.gamma parent.d
            (fun b => modelCut (modelAt W delta A b r) b (W*r))
            (fun b => modelRegion W b r)
            (fun b => modelPlane (modelAt W delta A b r) b (r : ℝ))
            hrCount' hcap hreg hGoodHorizon hfParent hSep hCross hDominant
            (fun b hb => (hChildWitness b hb).2.2)
            (fun b hb => (hParentWitness b hb).2.2)
            hParentContain (fun b _hb => hChildContain b)
            hParentID hChildID hPECount hQECount
          have hDecay : 32*(S.card*r^5)≤R^5 :=
            fixed_jump_fifth_power_decay hPacking.1 hgap
          have hDecayR : (32 : ℝ)*((S.card : ℝ)*(r : ℝ)^5)≤(R : ℝ)^5 := by
            exact_mod_cast hDecay
          have hPhysical (b : Point 2) (hb : b∈S) :
              parent.gamma≠0 ∧ dist (characteristicCenter parent.alpha parent.beta parent.gamma)
                (pointEquiv 2 (realify b)).1≤(2*rho+1)*(r : ℝ) :=
            hCompare M r R b A (modelCut parent a (W*R))
              (modelCut (modelAt W delta A b r) b (W*r))
              (modelRegion W a R) (modelRegion W b r)
              parent.alpha parent.beta parent.gamma parent.d
              (modelPlane (modelAt W delta A b r) b (r : ℝ))
              hrCenter' hcap hfParent (hDominant b hb)
              (hChildWitness b hb).2.2 (hParentWitness b hb).2.2
              (hParentContain b hb) (hChildContain b) (hParentID b hb) (hChildID b hb)
              hPECenter (hQECenter b hb)
          have hParentTilt : GeometricallyTilted rho parent.alpha parent.beta parent.gamma a R :=
            parent_tilted_of_fine_proximity rho parent.alpha parent.beta parent.gamma
              a b0 r R hrho h2r (hPhysical b0 hb0).1 (hOuter b0 hb0) (hPhysical b0 hb0).2
          have hParentMark : mark (j+L) a := ⟨hParentActive,hGoodParent,hParentTilt⟩
          have hFailedFalse : ¬failedMark W delta r0 A (j+L) a := by
            intro h
            exact h.2 hGoodParent
          have hMarkedWeight : nodeWeight mark (j+L) a=(R : ℝ)^5 := by
            rw [nodeWeight,if_pos hParentMark]
          have hFailedWeight : nodeWeight (failedMark W delta r0 A) (j+L) a=0 := by
            rw [nodeWeight,if_neg hFailedFalse]
          rw [hMarkedWeight,hFailedWeight,mul_zero,add_zero,fiberMass_eq_actual_fiber]
          change (S.card : ℝ)*(r : ℝ)^5≤(1/2 : ℝ)*(R : ℝ)^5
          have hRnonneg : 0≤(R : ℝ)^5 := by positivity
          nlinarith only [hDecayR,hRnonneg]
        · have hSEmpty : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          have hz : fiberMass (boundaryStarts A) mark j (j+L) a=0 := by
            rw [fiberMass_eq_actual_fiber]
            change (S.card : ℝ)*(r : ℝ)^5=0
            rw [hSEmpty,Finset.card_empty,Nat.cast_zero,zero_mul]
          rw [hz]
          exact hrightNonneg
      · have hParentMarkFalse : ¬mark (j+L) a := by
          intro h
          exact hGoodParent h.2.1
        have hFailedTrue : failedMark W delta r0 A (j+L) a := ⟨hParentActive,hGoodParent⟩
        have hMarkedWeight : nodeWeight mark (j+L) a=0 := by
          rw [nodeWeight,if_neg hParentMarkFalse]
        have hFailedWeight : nodeWeight (failedMark W delta r0 A) (j+L) a=(R : ℝ)^5 := by
          rw [nodeWeight,if_pos hFailedTrue]
        rw [hMarkedWeight,hFailedWeight,mul_zero,zero_add]
        exact universal_fiber_mass_bound hreg mark j L a hN
    · have hz : fiberMass (boundaryStarts A) mark j (j+L) a=0 :=
        inactive_fiber_zero W r0 delta rho A j (j+L) a hactive
      rw [hz]
      exact hrightNonneg
  refine ⟨C,L,r0,delta,hC8,hCrho,hL,hr01,hdelta,hMHorizon,hMGap,hlocal,?_⟩
  intro A N T hreg hLT hHorizons
  apply hierarchy_half_packing (boundaryStarts A) (tiltedMark W delta r0 rho A)
    (failedMark W delta r0 A) T L hLT ((6 : ℝ)^5*(B : ℝ)^10) (by positivity)
  intro j hj a ha
  exact hlocal A N j a hreg ha (hHorizons j hj)

end
end RicciVerification.L1HierarchyTiltedContraction
end

#print axioms RicciVerification.L1HierarchyTiltedContraction.GeometricallyTilted
#print axioms RicciVerification.L1HierarchyTiltedContraction.innerRadius_add
#print axioms RicciVerification.L1HierarchyTiltedContraction.fine_radius_le_coarse
#print axioms RicciVerification.L1HierarchyTiltedContraction.normalized_dominance_of_raw_ratios
#print axioms RicciVerification.L1HierarchyTiltedContraction.tilted_pulled_dominance
#print axioms RicciVerification.L1HierarchyTiltedContraction.word_ball_horizontal_bounds
#print axioms RicciVerification.L1HierarchyTiltedContraction.parent_center_margin
#print axioms RicciVerification.L1HierarchyTiltedContraction.parent_tilted_of_fine_proximity
#print axioms RicciVerification.L1HierarchyTiltedContraction.pulled_dominance_tilted
#print axioms RicciVerification.L1HierarchyTiltedContraction.geometric_tilt_iff_pulled_dominance
#print axioms RicciVerification.L1HierarchyTiltedContraction.actual_model_clip_identity
#print axioms RicciVerification.L1HierarchyTiltedContraction.tiltedMark
#print axioms RicciVerification.L1HierarchyTiltedContraction.failedMark
#print axioms RicciVerification.L1HierarchyTiltedContraction.markedFineFiber
#print axioms RicciVerification.L1HierarchyTiltedContraction.mem_markedFineFiber
#print axioms RicciVerification.L1HierarchyTiltedContraction.markedFineFiber_separated
#print axioms RicciVerification.L1HierarchyTiltedContraction.markedFineFiber_crossings
#print axioms RicciVerification.L1HierarchyTiltedContraction.markedFineFiber_outer
#print axioms RicciVerification.L1HierarchyTiltedContraction.fiberMass_eq_actual_fiber
#print axioms RicciVerification.L1HierarchyTiltedContraction.universal_fiber_mass_bound
#print axioms RicciVerification.L1HierarchyTiltedContraction.inactive_fiber_zero
#print axioms RicciVerification.L1HierarchyTiltedContraction.exists_actual_hierarchy_tilted_contraction
