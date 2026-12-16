module

public import RicciVerification.L1OrientedPlaneStability
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derived characteristic-center stability for actual normalized planes.

This implements a separately credited unexecuted mathematical_review AI
draft, with primary elaboration fixes as recorded. The author participated
in the oriented-plane, coordinate/CLE, source coefficient and NY/CK strategy
and is excluded from independent review of this implementation and the
reviewer's authored imported suppliers. No Lean, native checks, SSH,
logs or Comparator were run by the draft author.

All normals are actual unit vectors in the genuine Euclidean PlaneSpace.
The five SOURCE coefficients are precisely the actual inner evaluations
against the owned CLE images of sourceBasis. Their spanning/separation is
proved below from an explicit five-term decomposition; it is not a premise.

For rho>=0, the actual compact set dominantNormals rho requires each of the
four horizontal absolute coefficients to be <=rho times the central absolute
coefficient. If gamma=0 this forces ALL five coefficients to vanish, hence
the normal to vanish, contradicting its unit norm. Compact minimization
therefore constructs eta(rho)>0 before every normal. The family is genuinely
nonempty, by the normalized actual pure-central functional.

The actual characteristic center has horizontal coordinates
(-2*beta/gamma,2*alpha/gamma), bounded coordinatewise by 2*rho for the first
normal. An elementary quotient estimate pays stability with either sign
of gamma. The tolerance is min(eta/4,epsilon*eta/(8*(rho+1))).
Closeness of all source coefficients then DERIVES
|gamma_second|>eta/2; no nonvertical premise is imposed on the second plane.

The final delta comes from the already proved actual local-L1 plane modulus,
with both boundaries meeting the literal inner cube(H) and disagreement
measured on the literal OPEN outer cube(5H+1). Eta precedes H/epsilon, and
delta precedes BOTH oriented plane pairs. There is no assumed coefficient
lower bound or desired center-stability conclusion in the hypotheses.

The center distance uses the existing ordinary product/finite-Pi norm on
HorizontalSpace 2. No CC metric identification, isometry of the paid CLE,
Carleson prevalence, coherent corona or critical H5 NY bound is asserted.
Owned oriented-plane/CLE and canonical compactness, Haar, finite product,
inner-product and ordered-field suppliers retain their original recorded
authorship and pinned Lean/Mathlib Apache 2.0 licenses. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1CharacteristicCenterStability
noncomputable section
open RicciVerification.L1OrientedPlaneStability
open RicciVerification.HeisenbergCoordinateMeasure
attribute [local instance] Classical.propDecidable

/-- Actual spanning in the OWNED ordinary symmetric coordinate space. -/
theorem sourceBasis_decomposition (q : CoordinateSpace 2) :
    q=q.1.1 0 • sourceBasis 0+q.1.1 1 • sourceBasis 1+
      q.1.2 0 • sourceBasis 2+q.1.2 1 • sourceBasis 3+q.2 • sourceBasis 4 := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      fin_cases j <;> simp [sourceBasis,smul_eq_mul]
    · funext j
      fin_cases j <;> simp [sourceBasis,smul_eq_mul]
  · simp [sourceBasis,smul_eq_mul]

theorem functional_zero_of_sourceBasis
    (f : CoordinateSpace 2→L[ℝ]ℝ) (h : ∀i : Fin 5,f (sourceBasis i)=0) :
    f=0 := by
  apply ContinuousLinearMap.ext
  intro q
  change f q=0
  rw [sourceBasis_decomposition q]
  simp only [map_add,map_smul,h,smul_zero,zero_add]

/-- Actual sourceBasis/CLE spanning separates ALL five real normal coordinates. -/
theorem sourceCoefficient_zero_imp (n : PlaneSpace)
    (h : ∀i : Fin 5,sourceCoefficient n i=0) : n=0 := by
  let f : CoordinateSpace 2→L[ℝ]ℝ :=
    (innerSL ℝ n).comp
      RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.toContinuousLinearMap
  have hf : f=0 := by
    apply functional_zero_of_sourceBasis
    intro i
    exact h i
  have he := congrArg
    (fun g : CoordinateSpace 2→L[ℝ]ℝ =>
      g (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm n)) hf
  change ⟪n,RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm n)⟫_ℝ=0 at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact inner_self_eq_zero.mp he

theorem continuous_sourceCoefficient (i : Fin 5) :
    Continuous (fun n : PlaneSpace => sourceCoefficient n i) :=
  continuous_id.inner continuous_const

def normalAlpha (n : PlaneSpace) : Fin 2→ℝ := ![sourceCoefficient n 0,sourceCoefficient n 1]
def normalBeta (n : PlaneSpace) : Fin 2→ℝ := ![sourceCoefficient n 2,sourceCoefficient n 3]
def normalGamma (n : PlaneSpace) : ℝ := sourceCoefficient n 4
def normalCenter (n : PlaneSpace) : HorizontalSpace 2 :=
  characteristicCenter (normalAlpha n) (normalBeta n) (normalGamma n)


/-- The adapter's center is the ORIGINAL affine center after actual positive
normalization. No fifth-coordinate/isometry identification is used. -/
theorem normalCenter_normalized_affine
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (hgamma : gamma≠0) :
    normalCenter (normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).1=
      characteristicCenter alpha beta gamma := by
  let f : CoordinateSpace 2→L[ℝ]ℝ := coefficientFunctional alpha beta gamma
  have hf : f≠0 := coefficientFunctional_ne_zero alpha beta gamma (Or.inr (Or.inr hgamma))
  let n : PlaneSpace := (normalizedCoordinatePlane f (-d)).1
  let N : ℝ := ‖functionalNormal (euclideanFunctional f)‖
  have hN : N≠0 := norm_ne_zero_iff.mpr
    (functionalNormal_ne_zero _ (euclideanFunctional_ne_zero f hf))
  have hcoef (i : Fin 5) :
      sourceCoefficient n i=originalCoefficientVector alpha beta gamma i/N :=
    sourceCoefficient_normalized_affine alpha beta gamma d i
  change normalCenter n=characteristicCenter alpha beta gamma
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [normalCenter,characteristicCenter,normalAlpha,normalBeta,normalGamma,
      hcoef,originalCoefficientVector] <;>
    field_simp [hN,hgamma] <;> ring

/-- Actual closed coefficient inequalities on the actual unit sphere. -/
def dominantNormals (rho : ℝ) : Set PlaneSpace :=
  {n | ‖n‖=1 ∧ ∀j : Fin 4,
    |sourceCoefficient n j.castSucc|≤rho * |normalGamma n|}

theorem isCompact_dominantNormals (rho : ℝ) : IsCompact (dominantNormals rho) := by
  have hclosed : IsClosed
      {n : PlaneSpace | ∀j : Fin 4,|sourceCoefficient n j.castSucc|≤rho * |normalGamma n|} := by
    have he : {n : PlaneSpace | ∀j : Fin 4,
        |sourceCoefficient n j.castSucc|≤rho * |normalGamma n|}=
        ⋂j : Fin 4,{n : PlaneSpace | |sourceCoefficient n j.castSucc|≤rho * |normalGamma n|} := by
      ext n
      simp
    rw [he]
    exact isClosed_iInter (fun j =>
      isClosed_le (continuous_sourceCoefficient j.castSucc).abs
        (continuous_const.mul (continuous_sourceCoefficient 4).abs))
  have he : dominantNormals rho=Metric.sphere (0 : PlaneSpace) 1∩
      {n : PlaneSpace | ∀j : Fin 4,|sourceCoefficient n j.castSucc|≤rho * |normalGamma n|} := by
    ext n
    simp only [dominantNormals,Set.mem_setOf_eq,Set.mem_inter_iff,
      Metric.mem_sphere,dist_zero_right]
  rw [he]
  exact (isCompact_sphere (0 : PlaneSpace) 1).inter_right hclosed

/-- Gamma cannot vanish: the defining inequalities then kill every coefficient. -/
theorem dominant_gamma_ne_zero (rho : ℝ) (n : PlaneSpace)
    (hn : n∈dominantNormals rho) : normalGamma n≠0 := by
  intro hgamma
  have hhor (j : Fin 4) : sourceCoefficient n j.castSucc=0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    simpa only [hgamma,abs_zero,mul_zero] using hn.2 j
  have hall : ∀i : Fin 5,sourceCoefficient n i=0 := by
    intro i
    fin_cases i
    · exact hhor 0
    · exact hhor 1
    · exact hhor 2
    · exact hhor 3
    · exact hgamma
  have hz := sourceCoefficient_zero_imp n hall
  have hunit := hn.1
  rw [hz,norm_zero] at hunit
  norm_num at hunit

/-- Pure-central oriented normals give an actual member even at rho=0. -/
theorem dominantNormals_nonempty (rho : ℝ) (hrho : 0≤rho) :
    (dominantNormals rho).Nonempty := by
  let f : CoordinateSpace 2→L[ℝ]ℝ := coefficientFunctional (0 : Fin 2→ℝ) 0 1
  have hf : f≠0 := coefficientFunctional_ne_zero (0 : Fin 2→ℝ) 0 1
    (Or.inr (Or.inr (by norm_num)))
  let n : PlaneSpace := (normalizedCoordinatePlane f 0).1
  have hzero (j : Fin 4) : sourceCoefficient n j.castSucc=0 := by
    have h := sourceCoefficient_normalized_affine (0 : Fin 2→ℝ) 0 1 0 j.castSucc
    fin_cases j <;> simpa [n,f,originalCoefficientVector] using h
  refine ⟨n,normalizedCoordinatePlane_unit f hf 0,?_⟩
  intro j
  rw [hzero j,abs_zero]
  exact mul_nonneg hrho (abs_nonneg _)

/-- Compactness DERIVES a common positive floor; it is not a hypothesis. -/
theorem exists_dominant_gamma_floor (rho : ℝ) (hrho : 0≤rho) :
    ∃eta : ℝ,0<eta ∧ ∀n∈dominantNormals rho,eta≤|normalGamma n| := by
  obtain ⟨n,hn,hmin⟩ :=
    (isCompact_dominantNormals rho).exists_isMinOn
      (dominantNormals_nonempty rho hrho) (continuous_sourceCoefficient 4).abs.continuousOn
  refine ⟨|normalGamma n|,abs_pos.mpr (dominant_gamma_ne_zero rho n hn),?_⟩
  intro m hm
  exact hmin hm

theorem dominant_horizontal_bounds (rho : ℝ) (n : PlaneSpace)
    (hn : n∈dominantNormals rho) (j : Fin 2) :
    |normalAlpha n j|≤rho * |normalGamma n| ∧
      |normalBeta n j|≤rho * |normalGamma n| := by
  fin_cases j
  · exact ⟨hn.2 0,hn.2 2⟩
  · exact ⟨hn.2 1,hn.2 3⟩

/-- The FIRST characteristic center is in the explicit horizontal cube(2rho). -/
theorem dominant_center_bounds (rho : ℝ) (n : PlaneSpace)
    (hn : n∈dominantNormals rho) (j : Fin 2) :
    |(normalCenter n).1 j|≤2*rho ∧ |(normalCenter n).2 j|≤2*rho := by
  have hg : 0< |normalGamma n| := abs_pos.mpr (dominant_gamma_ne_zero rho n hn)
  have hhor := dominant_horizontal_bounds rho n hn j
  have hX : |(normalCenter n).1 j|=2 * |normalBeta n j|/|normalGamma n| := by
    change |-2*normalBeta n j/normalGamma n|=2 * |normalBeta n j|/|normalGamma n|
    rw [abs_div,abs_mul]
    norm_num
  have hY : |(normalCenter n).2 j|=2 * |normalAlpha n j|/|normalGamma n| := by
    change |2*normalAlpha n j/normalGamma n|=2 * |normalAlpha n j|/|normalGamma n|
    rw [abs_div,abs_mul]
    norm_num
  rw [hX,hY]
  constructor
  · apply (div_le_iff₀ hg).mpr
    nlinarith only [hhor.2]
  · apply (div_le_iff₀ hg).mpr
    nlinarith only [hhor.1]

theorem horizontal_differences_of_source_close (n m : PlaneSpace) (sigma : ℝ)
    (h : ∀i : Fin 5,|sourceCoefficient n i-sourceCoefficient m i|≤sigma)
    (j : Fin 2) :
    |normalAlpha n j-normalAlpha m j|≤sigma ∧
      |normalBeta n j-normalBeta m j|≤sigma := by
  fin_cases j
  · exact ⟨h 0,h 2⟩
  · exact ⟨h 1,h 3⟩

/-- Exact signed quotient control, anchored at the FIRST ratio bound.
No sign of either nonzero denominator is prescribed. -/
theorem quotient_ratio_difference_le (rho sigma a b g h : ℝ)
    (hrho : 0≤rho) (hsigma : 0≤sigma) (hg : g≠0) (hh : h≠0)
    (haratio : |a|≤rho * |g|) (hab : |a-b|≤sigma) (hgh : |g-h|≤sigma) :
    |a/g-b/h|≤(1+rho)*sigma/|h| := by
  have hratio : |a/g|≤rho := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hg)).mpr haratio
  have hhg : |h-g|≤sigma := by
    rw [abs_sub_comm]
    exact hgh
  have he : a/g-b/h=(a-b+(a/g)*(h-g))/h := by
    field_simp [hg,hh] <;> ring
  have hnum : |a-b+(a/g)*(h-g)|≤(1+rho)*sigma := by
    calc
      _≤|a-b|+|(a/g)*(h-g)| := abs_add_le _ _
      _=|a-b|+|a/g| * |h-g| := by rw [abs_mul]
      _≤sigma+rho*sigma :=
        add_le_add hab (mul_le_mul hratio hhg (abs_nonneg _) hrho)
      _=_ := by ring
  rw [he,abs_div]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg h)

theorem doubled_quotient_difference_le (rho sigma eta a b g h : ℝ)
    (hrho : 0≤rho) (hsigma : 0≤sigma) (heta : 0<eta)
    (hg : g≠0) (hh : h≠0) (hfloor : eta/2≤|h|)
    (haratio : |a|≤rho * |g|) (hab : |a-b|≤sigma) (hgh : |g-h|≤sigma) :
    |2*a/g-2*b/h|≤4*(rho+1)*sigma/eta := by
  have hq := quotient_ratio_difference_le rho sigma a b g h hrho hsigma hg hh haratio hab hgh
  have he : 2*a/g-2*b/h=2*(a/g-b/h) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  calc
    _≤2*((1+rho)*sigma/|h|) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _=(2*(rho+1)*sigma)/|h| := by ring
    _≤4*(rho+1)*sigma/eta := by
      apply (div_le_div_iff₀ (abs_pos.mpr hh) heta).mpr
      have hm := mul_le_mul_of_nonneg_left hfloor
        (mul_nonneg (by positivity : 0≤4*(rho+1)) hsigma)
      nlinarith only [hm]

/-- Weak coefficient closeness suffices to keep the second gamma nonzero. -/
theorem close_gamma_lower (eta sigma g h : ℝ) (heta : 0<eta)
    (hfirst : eta≤|g|) (hsmall : sigma≤eta/4) (hclose : |g-h|≤sigma) :
    eta/2< |h| := by
  have htriangle : |g|≤|g-h|+|h| := by
    calc
      _=|(g-h)+h| := by congr 1;ring
      _≤_ := abs_add_le _ _
  linarith only [htriangle,hfirst,hsmall,hclose,heta]

theorem center_tolerance_bound (rho sigma eta epsilon : ℝ)
    (hrho : 0≤rho) (heta : 0<eta)
    (hsmall : sigma≤epsilon*eta/(8*(rho+1))) :
    4*(rho+1)*sigma/eta≤epsilon/2 := by
  have hden : 0<8*(rho+1) := by positivity
  have hm : sigma*(8*(rho+1))≤epsilon*eta :=
    (le_div_iff₀ hden).mp hsmall
  apply (div_le_iff₀ heta).mpr
  nlinarith only [hm]

/-- The quotient geometry is paid from actual coefficient data.
The second normal has NO gamma!=0 premise. -/
theorem centers_close_of_coefficients
    (rho sigma eta epsilon : ℝ) (hrho : 0≤rho) (hsigma : 0≤sigma)
    (heta : 0<eta) (hepsilon : 0<epsilon)
    (hsmallGamma : sigma≤eta/4)
    (hsmallCenter : sigma≤epsilon*eta/(8*(rho+1)))
    (n m : PlaneSpace) (hn : n∈dominantNormals rho)
    (hfirst : eta≤|normalGamma n|)
    (hclose : ∀i : Fin 5,|sourceCoefficient n i-sourceCoefficient m i|≤sigma) :
    eta/2< |normalGamma m| ∧ normalGamma n≠0 ∧ normalGamma m≠0 ∧
      dist (normalCenter n) (normalCenter m)<epsilon ∧
      (∀j : Fin 2,|(normalCenter n).1 j|≤2*rho ∧ |(normalCenter n).2 j|≤2*rho) ∧
      (∀j : Fin 2,|(normalCenter m).1 j|≤2*rho+epsilon ∧
        |(normalCenter m).2 j|≤2*rho+epsilon) := by
  have hgammaClose : |normalGamma n-normalGamma m|≤sigma := hclose 4
  have hmFloor : eta/2< |normalGamma m| :=
    close_gamma_lower eta sigma _ _ heta hfirst hsmallGamma hgammaClose
  have hnGamma : normalGamma n≠0 := dominant_gamma_ne_zero rho n hn
  have hmGamma : normalGamma m≠0 := abs_pos.mp
    (lt_trans (by linarith only [heta] : (0 : ℝ)<eta/2) hmFloor)
  have hfinalBound := center_tolerance_bound rho sigma eta epsilon hrho heta hsmallCenter
  have hcoordinate (j : Fin 2) :
      |(normalCenter n).1 j-(normalCenter m).1 j|≤epsilon/2 ∧
        |(normalCenter n).2 j-(normalCenter m).2 j|≤epsilon/2 := by
    have hratio := dominant_horizontal_bounds rho n hn j
    have hdiff := horizontal_differences_of_source_close n m sigma hclose j
    have hX := doubled_quotient_difference_le rho sigma eta
      (normalBeta n j) (normalBeta m j) (normalGamma n) (normalGamma m)
      hrho hsigma heta hnGamma hmGamma hmFloor.le hratio.2 hdiff.2 hgammaClose
    have hY := doubled_quotient_difference_le rho sigma eta
      (normalAlpha n j) (normalAlpha m j) (normalGamma n) (normalGamma m)
      hrho hsigma heta hnGamma hmGamma hmFloor.le hratio.1 hdiff.1 hgammaClose
    constructor
    · change |(-2*normalBeta n j/normalGamma n)-(-2*normalBeta m j/normalGamma m)|≤epsilon/2
      have he : (-2*normalBeta n j/normalGamma n)-(-2*normalBeta m j/normalGamma m)=
          -(2*normalBeta n j/normalGamma n-2*normalBeta m j/normalGamma m) := by ring
      rw [he,abs_neg]
      exact hX.trans hfinalBound
    · exact hY.trans hfinalBound
  have hXdist : dist (normalCenter n).1 (normalCenter m).1≤epsilon/2 := by
    apply (dist_pi_le_iff (by linarith only [hepsilon] : (0 : ℝ)≤epsilon/2)).mpr
    intro j
    simpa only [Real.dist_eq] using (hcoordinate j).1
  have hYdist : dist (normalCenter n).2 (normalCenter m).2≤epsilon/2 := by
    apply (dist_pi_le_iff (by linarith only [hepsilon] : (0 : ℝ)≤epsilon/2)).mpr
    intro j
    simpa only [Real.dist_eq] using (hcoordinate j).2
  have hdist : dist (normalCenter n) (normalCenter m)<epsilon := by
    have hle : dist (normalCenter n) (normalCenter m)≤epsilon/2 := by
      rw [Prod.dist_eq]
      exact max_le hXdist hYdist
    exact hle.trans_lt (by linarith only [hepsilon])
  refine ⟨hmFloor,hnGamma,hmGamma,hdist,dominant_center_bounds rho n hn,?_⟩
  intro j
  have hfirstBound := dominant_center_bounds rho n hn j
  have hdiff := hcoordinate j
  have htriX : |(normalCenter m).1 j|≤
      |(normalCenter n).1 j-(normalCenter m).1 j|+|(normalCenter n).1 j| := by
    have h := abs_sub_le ((normalCenter m).1 j) ((normalCenter n).1 j) (0 : ℝ)
    simpa only [sub_zero,abs_sub_comm] using h
  have htriY : |(normalCenter m).2 j|≤
      |(normalCenter n).2 j-(normalCenter m).2 j|+|(normalCenter n).2 j| := by
    have h := abs_sub_le ((normalCenter m).2 j) ((normalCenter n).2 j) (0 : ℝ)
    simpa only [sub_zero,abs_sub_comm] using h
  constructor
  · linarith only [htriX,hfirstBound.1,hdiff.1,hepsilon]
  · linarith only [htriY,hfirstBound.2,hdiff.2,hepsilon]

/-- Eta is chosen before H/epsilon; delta is then chosen before BOTH planes.
Only the first plane satisfies the bounded-center ratio. The second plane
may be vertical at input; actual small disagreement forces it nonvertical. -/
theorem exists_uniform_characteristic_center_modulus (rho : ℝ) (hrho : 0≤rho) :
    ∃eta : ℝ,0<eta ∧
      (∀n∈dominantNormals rho,eta≤|normalGamma n|) ∧
      ∀H epsilon : ℝ,0≤H → 0<epsilon →
        ∃delta : ℝ,0<delta ∧ ∀p q : PlaneParam,
          p.1∈dominantNormals rho → ‖q.1‖=1 →
          (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
          (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
          (∫x in openEuclideanCube (5*H+1),‖planeIndicator p x-planeIndicator q x‖ ∂volume)<delta →
            eta/2< |normalGamma q.1| ∧ normalGamma p.1≠0 ∧ normalGamma q.1≠0 ∧
            dist (normalCenter p.1) (normalCenter q.1)<epsilon ∧
            (∀j : Fin 2,|(normalCenter p.1).1 j|≤2*rho ∧ |(normalCenter p.1).2 j|≤2*rho) ∧
            (∀j : Fin 2,|(normalCenter q.1).1 j|≤2*rho+epsilon ∧
              |(normalCenter q.1).2 j|≤2*rho+epsilon) := by
  obtain ⟨eta,heta,hfloor⟩ := exists_dominant_gamma_floor rho hrho
  refine ⟨eta,heta,hfloor,?_⟩
  intro H epsilon hH hepsilon
  let sigma : ℝ := min (eta/4) (epsilon*eta/(8*(rho+1)))
  have hsigma : 0<sigma := lt_min
    (by linarith only [heta]) (div_pos (mul_pos hepsilon heta) (by positivity))
  have hsGamma : sigma≤eta/4 := min_le_left _ _
  have hsCenter : sigma≤epsilon*eta/(8*(rho+1)) := min_le_right _ _
  obtain ⟨delta,hdelta,hmod⟩ := exists_uniform_source_coefficient_cube_modulus H sigma hH hsigma
  refine ⟨delta,hdelta,?_⟩
  intro p q hp hq hbp hbq herr
  have hcoefficient := (hmod p q hp.1 hq hbp hbq herr).1
  exact centers_close_of_coefficients rho sigma eta epsilon hrho hsigma.le heta hepsilon
    hsGamma hsCenter p.1 q.1 hp (hfloor p.1 hp)
      (fun i => (hcoefficient i).le)

end
end RicciVerification.L1CharacteristicCenterStability
end

#print axioms RicciVerification.L1CharacteristicCenterStability.sourceBasis_decomposition
#print axioms RicciVerification.L1CharacteristicCenterStability.functional_zero_of_sourceBasis
#print axioms RicciVerification.L1CharacteristicCenterStability.sourceCoefficient_zero_imp
#print axioms RicciVerification.L1CharacteristicCenterStability.continuous_sourceCoefficient
#print axioms RicciVerification.L1CharacteristicCenterStability.normalAlpha
#print axioms RicciVerification.L1CharacteristicCenterStability.normalBeta
#print axioms RicciVerification.L1CharacteristicCenterStability.normalGamma
#print axioms RicciVerification.L1CharacteristicCenterStability.normalCenter
#print axioms RicciVerification.L1CharacteristicCenterStability.normalCenter_normalized_affine
#print axioms RicciVerification.L1CharacteristicCenterStability.dominantNormals
#print axioms RicciVerification.L1CharacteristicCenterStability.isCompact_dominantNormals
#print axioms RicciVerification.L1CharacteristicCenterStability.dominant_gamma_ne_zero
#print axioms RicciVerification.L1CharacteristicCenterStability.dominantNormals_nonempty
#print axioms RicciVerification.L1CharacteristicCenterStability.exists_dominant_gamma_floor
#print axioms RicciVerification.L1CharacteristicCenterStability.dominant_horizontal_bounds
#print axioms RicciVerification.L1CharacteristicCenterStability.dominant_center_bounds
#print axioms RicciVerification.L1CharacteristicCenterStability.horizontal_differences_of_source_close
#print axioms RicciVerification.L1CharacteristicCenterStability.quotient_ratio_difference_le
#print axioms RicciVerification.L1CharacteristicCenterStability.doubled_quotient_difference_le
#print axioms RicciVerification.L1CharacteristicCenterStability.close_gamma_lower
#print axioms RicciVerification.L1CharacteristicCenterStability.center_tolerance_bound
#print axioms RicciVerification.L1CharacteristicCenterStability.centers_close_of_coefficients
#print axioms RicciVerification.L1CharacteristicCenterStability.exists_uniform_characteristic_center_modulus
