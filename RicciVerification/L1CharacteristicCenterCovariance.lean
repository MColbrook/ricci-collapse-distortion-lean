module

public import RicciVerification.L1CharacteristicCenterStability
public import RicciVerification.L1AffinePhaseStability
public import RicciVerification.HeisenbergSymmetricCoordinates
public import RicciVerification.HeisenbergDilationAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual characteristic-center covariance and physical-scale consequences.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf. Earlier participation includes actual affine/LEFT-BCH and phase
localization suppliers, characteristic/polygon/NY planning and source reviews.
The author is excluded from independent review of these new bodies. The
initial draft preceded native execution. Subsequently the same author was
authorized to run one focused compile per changed source of THIS leaf using
cached imports, with separate receipts and preserved failed preimages. This
header asserts no successful check, ancestor rebuild or Comparator result.

The original source symmetricAffineValue is L+d, not L-d. Its exact continuous
extension is coefficientFunctional(alpha,beta,gamma)(toSymmetric q)+d.
For h mapped to a*delta_r(h), the actual coefficients are
  alpha'_j = r*(alpha_j-gamma*a.y_j/2),
  beta'_j  = r*(beta_j+gamma*a.x_j/2),
  gamma'   = r^2*gamma,     d' = F(a).
The separate L-c threshold convention is explicitly related below: its new
threshold is c-L(a). No sign, normal-coordinate or frame identification is
guessed. Exact lattice and normalized-lattice identities use the existing
actual point equivalence, realify, LEFT product and anisotropic dilation.

The affine identity holds for all real r, including zero. Nonverticality and
center covariance retain r!=0 and gamma!=0 exactly; the total characteristic
center definition at gamma=0 does not obey the covariance formula in general.
The generic physical bound keeps abs(r), with a positive-r specialization.

A final actual-plane comparison wrapper uses the existing characteristic
center modulus on the literal inner cube H and OPEN outer cube 5H+1.
The child normal belongs to dominantNormals(rho/2), since that convention
bounds its center by 2*(rho/2)=rho. The normalized recentered root plane is
only required to be nonconstant at input. Its NONVERTICALITY is DERIVED from
actual small plane-indicator disagreement, then transported to the original
root model. The tolerance is chosen before every child/root model, anchor
and positive scale. No finite-error-to-continuum comparison, coherence,
descendant prevalence, stopping region, corona or NY theorem is asserted.

The owned characteristic-center stability and normalization implementation is
separately credited to mathematical_review with primary elaboration fixes.
The exact symmetric-coordinate/dilation, lattice and finite source suppliers
retain their recorded provenance. Canonical finite-Pi/product norms, metric
triangle inequalities, real field/cast and proof-producing algebra APIs
retain their pinned Lean/Mathlib original contributors and Apache 2.0 notices.
No canonical implementation is copied or modified; no raw-point metric,
topology or measure instances or Euclidean/CC norm identity are installed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1CharacteristicCenterCovariance
noncomputable section
open Lattice L1Perimeter L1OrientedPlaneStability
open L1CharacteristicCenterStability
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergSymmetricCoordinates HeisenbergDilationAlgebra
attribute [local instance] Classical.propDecidable

def coordinateAffineValue (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (q : CoordinateSpace 2) : ℝ :=
  coefficientFunctional alpha beta gamma (toSymmetric q)+d

def recenterAlpha (alpha : Fin 2 → ℝ) (gamma : ℝ) (a : CoordinateSpace 2)
    (r : ℝ) : Fin 2 → ℝ :=
  fun j => r*(alpha j-gamma*a.1.2 j/2)

def recenterBeta (beta : Fin 2 → ℝ) (gamma : ℝ) (a : CoordinateSpace 2)
    (r : ℝ) : Fin 2 → ℝ :=
  fun j => r*(beta j+gamma*a.1.1 j/2)

def recenterGamma (gamma r : ℝ) : ℝ := r^2*gamma

def recenterConstant (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a : CoordinateSpace 2) : ℝ :=
  coordinateAffineValue alpha beta gamma d a

theorem coordinateAffineValue_point (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (p : Point 2) :
    coordinateAffineValue alpha beta gamma d (pointEquiv 2 (realify p))=
      symmetricAffineValue alpha beta gamma d p := by
  change coordinateAffineValue alpha beta gamma d
    ((fun j : Fin 2 => (p.x j : ℝ),fun j : Fin 2 => (p.y j : ℝ)),(p.z : ℝ))=_
  simp only [coordinateAffineValue,coefficientFunctional_apply,toSymmetric,
    horizontalPairing,symmetricAffineValue,doubledSymmetricZ,Fin.sum_univ_two]
  push_cast
  ring

/-- Exact LEFT affine pullback, including the additive constant F(a). -/
theorem coordinateAffineValue_left_dilation (alpha beta : Fin 2 → ℝ)
    (gamma d : ℝ) (a : CoordinateSpace 2) (r : ℝ) (h : CoordinateSpace 2) :
    coordinateAffineValue alpha beta gamma d (coordinateMul a (coordinateDilation r h))=
      coordinateAffineValue (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r)
        (recenterConstant alpha beta gamma d a) h := by
  simp only [coordinateAffineValue,recenterAlpha,recenterBeta,recenterGamma,
    recenterConstant,coefficientFunctional_apply,toSymmetric,horizontalPairing,
    coordinateMul,coordinateDilation,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

/-- For the alternative L-c convention, the threshold is c-L(a). -/
theorem recenter_threshold_identity (alpha beta : Fin 2 → ℝ) (gamma c : ℝ)
    (a : CoordinateSpace 2) (r : ℝ) (h : CoordinateSpace 2) :
    coefficientFunctional alpha beta gamma
        (toSymmetric (coordinateMul a (coordinateDilation r h)))-c=
      coefficientFunctional (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r) (toSymmetric h)-
        (c-coefficientFunctional alpha beta gamma (toSymmetric a)) := by
  have he := coordinateAffineValue_left_dilation alpha beta gamma (-c) a r h
  simp only [coordinateAffineValue,recenterConstant] at he
  linarith only [he]

theorem source_affine_left_recenter (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a h : Point 2) :
    symmetricAffineValue alpha beta gamma d (a*h)=
      symmetricAffineValue (fun j => alpha j-gamma*(a.y j : ℝ)/2)
        (fun j => beta j+gamma*(a.x j : ℝ)/2) gamma
        (symmetricAffineValue alpha beta gamma d a) h := by
  have he := symmetricAffineValue_mul_sub alpha beta gamma d a h
  change symmetricAffineValue alpha beta gamma d (a*h)=
    (∑j : Fin 2,(alpha j-gamma*(a.y j : ℝ)/2)*(h.x j : ℝ))+
    (∑j : Fin 2,(beta j+gamma*(a.x j : ℝ)/2)*(h.y j : ℝ))+
    gamma*((doubledSymmetricZ h : ℝ)/2)+symmetricAffineValue alpha beta gamma d a
  linarith only [he]

/-- Signed integer dilations also give a literal original-source identity. -/
theorem source_affine_integer_dilation (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a h : Point 2) (k : ℤ) :
    symmetricAffineValue alpha beta gamma d (a*integerDilate k h)=
      symmetricAffineValue
        (fun j => (k : ℝ)*(alpha j-gamma*(a.y j : ℝ)/2))
        (fun j => (k : ℝ)*(beta j+gamma*(a.x j : ℝ)/2))
        ((k : ℝ)^2*gamma) (symmetricAffineValue alpha beta gamma d a) h := by
  have he : coordinateMul (pointEquiv 2 (realify a))
      (coordinateDilation (k : ℝ) (pointEquiv 2 (realify h)))=
      pointEquiv 2 (realify (a*integerDilate k h)) := by
    rw [realify_mul,pointEquiv_mul,pointEquiv_realify_integerDilate]
  have h := coordinateAffineValue_left_dilation alpha beta gamma d
    (pointEquiv 2 (realify a)) (k : ℝ) (pointEquiv 2 (realify h))
  rw [he] at h
  have hA : recenterAlpha alpha gamma (pointEquiv 2 (realify a)) (k : ℝ)=
      (fun j => (k : ℝ)*(alpha j-gamma*(a.y j : ℝ)/2)) := rfl
  have hB : recenterBeta beta gamma (pointEquiv 2 (realify a)) (k : ℝ)=
      (fun j => (k : ℝ)*(beta j+gamma*(a.x j : ℝ)/2)) := rfl
  simpa only [recenterConstant,coordinateAffineValue_point,hA,hB,recenterGamma] using h

/-- Exact normalized integer phase supplier; no clipping or model identity is
assumed. The point h is normalized by the actual delta_(1/r). -/
theorem normalized_source_affine_value (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a h : Point 2) (r : ℝ) (hr : r≠0) :
    coordinateAffineValue
        (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) r)
        (recenterBeta beta gamma (pointEquiv 2 (realify a)) r)
        (recenterGamma gamma r) (symmetricAffineValue alpha beta gamma d a)
        (coordinateDilation r⁻¹ (pointEquiv 2 (realify h)))=
      symmetricAffineValue alpha beta gamma d (a*h) := by
  have hinv : coordinateDilation r
      (coordinateDilation r⁻¹ (pointEquiv 2 (realify h)))=
      pointEquiv 2 (realify h) := by
    simpa only [inv_inv] using coordinateDilation_inv_left (inv_ne_zero hr)
      (pointEquiv 2 (realify h))
  have hmul : coordinateMul (pointEquiv 2 (realify a)) (pointEquiv 2 (realify h))=
      pointEquiv 2 (realify (a*h)) := by rw [realify_mul,pointEquiv_mul]
  have h := coordinateAffineValue_left_dilation alpha beta gamma d
    (pointEquiv 2 (realify a)) r
    (coordinateDilation r⁻¹ (pointEquiv 2 (realify h)))
  rw [hinv,hmul] at h
  simpa only [recenterConstant,coordinateAffineValue_point] using h.symm

theorem recenterGamma_ne_zero_iff (gamma r : ℝ) (hr : r≠0) :
    recenterGamma gamma r≠0 ↔ gamma≠0 := by
  constructor
  · intro h hg
    apply h
    simp only [recenterGamma,hg,mul_zero]
  · intro hg
    exact mul_ne_zero (pow_ne_zero 2 hr) hg

/-- Nonconstant roots remain nonconstant; gamma may be zero at input. -/
theorem recenter_functional_ne_zero (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (a : CoordinateSpace 2) (r : ℝ) (hr : r≠0)
    (hf : coefficientFunctional alpha beta gamma≠0) :
    coefficientFunctional (recenterAlpha alpha gamma a r)
      (recenterBeta beta gamma a r) (recenterGamma gamma r)≠0 := by
  intro hzero
  obtain ⟨hA,hB,hG⟩ := (coefficientFunctional_eq_zero_iff
    (recenterAlpha alpha gamma a r) (recenterBeta beta gamma a r)
    (recenterGamma gamma r)).mp hzero
  have hg : gamma=0 := by
    by_contra hg
    exact ((recenterGamma_ne_zero_iff gamma r hr).mpr hg) hG
  have ha (j : Fin 2) : alpha j=0 := by
    have h : r*alpha j=0 := by
      simpa only [recenterAlpha,hg,zero_mul,zero_div,sub_zero] using hA j
    exact (mul_eq_zero.mp h).resolve_left hr
  have hb (j : Fin 2) : beta j=0 := by
    have h : r*beta j=0 := by
      simpa only [recenterBeta,hg,zero_mul,zero_div,add_zero] using hB j
    exact (mul_eq_zero.mp h).resolve_left hr
  exact hf ((coefficientFunctional_eq_zero_iff alpha beta gamma).mpr ⟨ha,hb,hg⟩)

theorem characteristicCenter_recenter (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (hg : gamma≠0) (a : CoordinateSpace 2) (r : ℝ) (hr : r≠0) :
    characteristicCenter (recenterAlpha alpha gamma a r)
      (recenterBeta beta gamma a r) (recenterGamma gamma r)=
        r⁻¹ • (characteristicCenter alpha beta gamma-a.1) := by
  apply Prod.ext <;> funext j <;>
    simp only [characteristicCenter,recenterAlpha,recenterBeta,recenterGamma,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul] <;>
    field_simp [hg,hr] <;> ring

theorem characteristicCenter_sub_recenter (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (hg : gamma≠0) (a : CoordinateSpace 2) (r : ℝ) (hr : r≠0) :
    characteristicCenter alpha beta gamma-a.1=
      r • characteristicCenter (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r) := by
  rw [characteristicCenter_recenter alpha beta gamma hg a r hr,smul_smul,
    mul_inv_cancel₀ hr,one_smul]

/-- Generic signed-scale geometric consequence, with the actual product norm. -/
theorem physical_center_bound (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (hg : gamma≠0) (a : CoordinateSpace 2) (r : ℝ) (hr : r≠0)
    (childCenter : HorizontalSpace 2) (rho epsilon : ℝ)
    (hchild : ‖childCenter‖ ≤ rho)
    (hclose : dist childCenter
      (characteristicCenter (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r)) ≤ epsilon) :
    dist (characteristicCenter alpha beta gamma) a.1 ≤ |r| *(rho+epsilon) := by
  let c := characteristicCenter (recenterAlpha alpha gamma a r)
    (recenterBeta beta gamma a r) (recenterGamma gamma r)
  have htri := dist_triangle c childCenter 0
  have hclose' : dist childCenter c ≤ epsilon := hclose
  have hnorm : ‖c‖ ≤ rho+epsilon := by
    rw [dist_zero_right,dist_zero_right,dist_comm c childCenter] at htri
    linarith only [htri,hchild,hclose']
  rw [dist_eq_norm,characteristicCenter_sub_recenter alpha beta gamma hg a r hr,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg r)

theorem physical_center_bound_of_pos (alpha beta : Fin 2 → ℝ) (gamma : ℝ)
    (hg : gamma≠0) (a : CoordinateSpace 2) (r : ℝ) (hr : 0 < r)
    (childCenter : HorizontalSpace 2) (rho epsilon : ℝ)
    (hchild : ‖childCenter‖ ≤ rho)
    (hclose : dist childCenter
      (characteristicCenter (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r)) ≤ epsilon) :
    dist (characteristicCenter alpha beta gamma) a.1 ≤ (rho+epsilon)*r := by
  simpa only [abs_of_pos hr,mul_comm] using physical_center_bound
    alpha beta gamma hg a r hr.ne' childCenter rho epsilon hchild hclose

theorem horizontal_norm_le (u : HorizontalSpace 2) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀j : Fin 2,|u.1 j| ≤ R ∧ |u.2 j| ≤ R) : ‖u‖ ≤ R := by
  have hx : dist u.1 (0 : CoordinateVector 2) ≤ R := by
    apply (dist_pi_le_iff hR).mpr
    intro j
    simpa only [Real.dist_eq,Pi.zero_apply,sub_zero] using (h j).1
  have hy : dist u.2 (0 : CoordinateVector 2) ≤ R := by
    apply (dist_pi_le_iff hR).mpr
    intro j
    simpa only [Real.dist_eq,Pi.zero_apply,sub_zero] using (h j).2
  have hu : dist u (0 : HorizontalSpace 2) ≤ R := by
    rw [Prod.dist_eq]
    exact max_le hx hy
  simpa only [dist_zero_right] using hu

def recenteredPlane (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a : CoordinateSpace 2) (r : ℝ) : PlaneParam :=
  normalizedCoordinatePlane
    (coefficientFunctional (recenterAlpha alpha gamma a r)
      (recenterBeta beta gamma a r) (recenterGamma gamma r))
    (-(recenterConstant alpha beta gamma d a))

theorem recenteredPlane_unit (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a : CoordinateSpace 2) (r : ℝ) (hr : r≠0)
    (hf : coefficientFunctional alpha beta gamma≠0) :
    ‖(recenteredPlane alpha beta gamma d a r).1‖=1 :=
  normalizedCoordinatePlane_unit _
    (recenter_functional_ne_zero alpha beta gamma a r hr hf) _

theorem normalGamma_normalized_affine (alpha beta : Fin 2 → ℝ) (gamma d : ℝ) :
    normalGamma (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1=
      gamma/‖functionalNormal (euclideanFunctional (coefficientFunctional alpha beta gamma))‖ := by
  simpa [normalGamma,originalCoefficientVector] using
    sourceCoefficient_normalized_affine alpha beta gamma d (4 : Fin 5)

/-- No nonverticality of the input root is assumed in this implication. -/
theorem root_gamma_ne_zero_of_recenteredPlane (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (a : CoordinateSpace 2) (r : ℝ) (hr : r≠0)
    (hG : normalGamma (recenteredPlane alpha beta gamma d a r).1≠0) :
    gamma≠0 := by
  have hg' : recenterGamma gamma r≠0 := by
    intro hz
    apply hG
    change normalGamma (normalizedCoordinatePlane
      (coefficientFunctional (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r))
      (-(recenterConstant alpha beta gamma d a))).1=0
    rw [normalGamma_normalized_affine,hz,zero_div]
  exact (recenterGamma_ne_zero_iff gamma r hr).mp hg'

/-- Actual local-L1 plane comparison derives root nonverticality and transports
the child-unit center bound back to the physical root coordinates. -/
theorem exists_physical_center_modulus (rho H epsilon : ℝ)
    (hrho : 0 ≤ rho) (hH : 0 ≤ H) (hepsilon : 0 < epsilon) :
    ∃delta : ℝ,0 < delta ∧
      ∀ (child : PlaneParam) (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
        (a : CoordinateSpace 2) (r : ℝ),
        0 < r → coefficientFunctional alpha beta gamma≠0 →
        child.1∈dominantNormals (rho/2) →
        (∃x∈euclideanCube H,⟪child.1,x⟫_ℝ=child.2) →
        (∃x∈euclideanCube H,
          ⟪(recenteredPlane alpha beta gamma d a r).1,x⟫_ℝ=
            (recenteredPlane alpha beta gamma d a r).2) →
        (∫x in openEuclideanCube (5*H+1),
          ‖planeIndicator child x-planeIndicator (recenteredPlane alpha beta gamma d a r) x‖
          ∂volume)<delta →
        gamma≠0 ∧ dist (characteristicCenter alpha beta gamma) a.1 ≤ (rho+epsilon)*r := by
  obtain ⟨eta,heta,_hfloor,hmod⟩ :=
    exists_uniform_characteristic_center_modulus (rho/2) (by positivity)
  obtain ⟨delta,hdelta,hdeltaMod⟩ := hmod H epsilon hH hepsilon
  refine ⟨delta,hdelta,?_⟩
  intro child alpha beta gamma d a r hr hf hchild hbc hbq herr
  let q := recenteredPlane alpha beta gamma d a r
  have hqUnit : ‖q.1‖=1 := recenteredPlane_unit alpha beta gamma d a r hr.ne' hf
  obtain ⟨_hqFloor,_hchildGamma,hqGamma,_hclose,_hchildBound,hqBound⟩ :=
    hdeltaMod child q hchild hqUnit hbc hbq herr
  have hg : gamma≠0 :=
    root_gamma_ne_zero_of_recenteredPlane alpha beta gamma d a r hr.ne' hqGamma
  have hg' : recenterGamma gamma r≠0 :=
    (recenterGamma_ne_zero_iff gamma r hr.ne').mpr hg
  have hcenter : normalCenter q.1=
      characteristicCenter (recenterAlpha alpha gamma a r)
        (recenterBeta beta gamma a r) (recenterGamma gamma r) :=
    normalCenter_normalized_affine (recenterAlpha alpha gamma a r)
      (recenterBeta beta gamma a r) (recenterGamma gamma r)
      (recenterConstant alpha beta gamma d a) hg'
  have hnormQ : ‖normalCenter q.1‖ ≤ rho+epsilon := by
    apply horizontal_norm_le _ _ (add_nonneg hrho hepsilon.le)
    intro j
    have h := hqBound j
    constructor <;> linarith only [h.1,h.2]
  rw [hcenter] at hnormQ
  refine ⟨hg,?_⟩
  rw [dist_eq_norm,characteristicCenter_sub_recenter alpha beta gamma hg a r hr.ne',
    norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnormQ hr.le

end
end RicciVerification.L1CharacteristicCenterCovariance
end

#print axioms RicciVerification.L1CharacteristicCenterCovariance.coordinateAffineValue
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenterAlpha
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenterBeta
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenterGamma
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenterConstant
#print axioms RicciVerification.L1CharacteristicCenterCovariance.coordinateAffineValue_point
#print axioms RicciVerification.L1CharacteristicCenterCovariance.coordinateAffineValue_left_dilation
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenter_threshold_identity
#print axioms RicciVerification.L1CharacteristicCenterCovariance.source_affine_left_recenter
#print axioms RicciVerification.L1CharacteristicCenterCovariance.source_affine_integer_dilation
#print axioms RicciVerification.L1CharacteristicCenterCovariance.normalized_source_affine_value
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenterGamma_ne_zero_iff
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenter_functional_ne_zero
#print axioms RicciVerification.L1CharacteristicCenterCovariance.characteristicCenter_recenter
#print axioms RicciVerification.L1CharacteristicCenterCovariance.characteristicCenter_sub_recenter
#print axioms RicciVerification.L1CharacteristicCenterCovariance.physical_center_bound
#print axioms RicciVerification.L1CharacteristicCenterCovariance.physical_center_bound_of_pos
#print axioms RicciVerification.L1CharacteristicCenterCovariance.horizontal_norm_le
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenteredPlane
#print axioms RicciVerification.L1CharacteristicCenterCovariance.recenteredPlane_unit
#print axioms RicciVerification.L1CharacteristicCenterCovariance.normalGamma_normalized_affine
#print axioms RicciVerification.L1CharacteristicCenterCovariance.root_gamma_ne_zero_of_recenteredPlane
#print axioms RicciVerification.L1CharacteristicCenterCovariance.exists_physical_center_modulus
