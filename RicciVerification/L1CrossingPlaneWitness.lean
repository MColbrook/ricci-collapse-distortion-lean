module

public import RicciVerification.L1CharacteristicCenterCovariance
public import RicciVerification.L1AffineBoundaryLocalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One fixed Euclidean cube witnesses every actual normalized crossing plane.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf and excluded from independent review of its bodies. Earlier participation
includes the affine, phase/crossing, covariance, characteristic/polygon/NY
suppliers and planning. Initial draft authoring is source-only. Any subsequent
authorized focused compile is a separately receipted development check of
THIS leaf with cached imports; this header asserts no accepted proof run,
ancestor rebuild, whole-closure audit or Comparator result.

The fixed radius is
  H0 = 1 + 2*(norm(E0)+norm(E1)+norm(E2)+norm(E3)) + 8*norm(E4),
where Ei is the ACTUAL sourceEvaluationVector i in Euclidean PlaneSpace.
It is constructed before every cut, regularity coefficient/horizon, crossing,
scale, affine model, lag or error tolerance. No isometry of the source CLE is
assumed: Cauchy--Schwarz bounds each actual source coefficient of a unit normal
by norm(Ei).

At a crossing b, original regularity at r<=N and the one finite model error
give abs(F(b))<=V_b(r+1). The ratio r>=1 implies r+1<=2r, giving
  abs(F(b)) <= 2*sum(abs(alpha')) + 2*sum(abs(beta')) + 8*abs(gamma'),
for the EXACT LEFT-recentered, delta_r-pulled coefficients. Dividing by the
actual nonzero normalization denominator derives abs(level)<=H0-1.
The point level*unitnormal is then an actual boundary point in the Euclidean
ball H0 and hence the literal Euclidean cube H0.

Model nonconstancy is DERIVED: if every linear coefficient vanished, the
infinite model phase would be constant. Phase stability applied at b and
b*step with the SAME error set would contradict the actual crossing.
Thus constant empty/full alternatives are ruled out without an added
nonconstancy hypothesis. Both applications use radius r; only geometric
containment uses r+1. Vertical and nonvertical nonconstant planes are allowed.

Owned original regularity, exact crossing localization, covariance and
normalization interfaces retain their separately credited provenance.
The fixed source basis and CLE are the genuine previously constructed maps.
Canonical inner-product/norm, finite sums, scalar/field/cast and proof-producing
arithmetic APIs retain their pinned Lean/Mathlib original contributors and
Apache 2.0 notices. No canonical implementation is copied or modified.
No lag-dependent radius, assumed boundary witness, CC/Euclidean distance
identity, finite-to-continuum sampling theorem, corona or NY conclusion is
introduced.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option Elab.async false
open Set
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1CrossingPlaneWitness
noncomputable section
open RicciVerification.Lattice L1Perimeter L1OrientedPlaneStability
open L1AffineBoundaryLocalization L1CharacteristicCenterCovariance
open HeisenbergCoordinateMeasure
attribute [local instance] Classical.propDecidable

def sourcePlaneWitnessRadius : ℝ :=
  1+2*(‖sourceEvaluationVector 0‖+‖sourceEvaluationVector 1‖+
    ‖sourceEvaluationVector 2‖+‖sourceEvaluationVector 3‖)+8*‖sourceEvaluationVector 4‖

theorem sourcePlaneWitnessRadius_pos : 0 < sourcePlaneWitnessRadius := by
  unfold sourcePlaneWitnessRadius
  positivity

theorem sourceCoefficient_abs_le_basis_norm (n : PlaneSpace) (hn : ‖n‖=1)
    (i : Fin 5) : |sourceCoefficient n i| ≤ ‖sourceEvaluationVector i‖ := by
  change |⟪n,sourceEvaluationVector i⟫_ℝ| ≤ ‖sourceEvaluationVector i‖
  calc
    _ ≤ ‖n‖*‖sourceEvaluationVector i‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hn,one_mul]

/-- A constant infinite model phase is incompatible with an actual crossing
and the SAME finite error, using original regularity at both endpoints. -/
theorem crossing_functional_ne_zero
    {A T : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hout : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hcontain : leftWordBall b (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6) :
    coefficientFunctional alpha beta gamma≠0 := by
  intro hz
  obtain ⟨hA,hB,hG⟩ := (coefficientFunctional_eq_zero_iff alpha beta gamma).mp hz
  have hF (x : Point 2) : symmetricAffineValue alpha beta gamma d x=d := by
    simp only [symmetricAffineValue,hA,hB,hG,zero_mul,Finset.sum_const_zero,
      zero_add,add_zero]
  let P : Point 2 → Prop := fun _ => 0 < d
  have hbad (x : Point 2) (hx : x∈T) (hdiff : ¬(x∈A ↔ P x)) :
      x∈affineDisagreement A T alpha beta gamma d := by
    apply (mem_affineDisagreement A T alpha beta gamma d x).mpr
    refine ⟨hx,?_⟩
    rw [hF x]
    exact hdiff
  have hbase : leftWordBall b r ⊆ T := by
    intro x hx
    exact hcontain ((mem_leftWordBall b x).mpr
      (wordBall_mono (Nat.le_succ r) ((mem_leftWordBall b x).mp hx)))
  have hend : leftWordBall (b*step.value) r ⊆ T := by
    intro x hx
    exact hcontain (leftWordBall_right_letter_subset b step r hx)
  have hbasePhase : b∈A ↔ P b :=
    sourceRegularThrough_phase_stability hreg b hr hrN P
      (fun _ _ => Iff.rfl) (fun x hx hdiff => hbad x (hbase hx) hdiff) hsmall
  have hendPhase : b*step.value∈A ↔ P (b*step.value) :=
    sourceRegularThrough_phase_stability hreg (b*step.value) hr hrN P
      (fun _ _ => Iff.rfl) (fun x hx hdiff => hbad x (hend hx) hdiff) hsmall
  have hbP : P b := hbasePhase.mp hb
  have heP : P (b*step.value) := hbP
  exact hout (hendPhase.mpr heP)

/-- r>=1 pays the fixed factors 2 and 8, without a lag ratio. -/
theorem affineWordVariation_le_rescaled_coefficients
    (alpha beta : Fin 2 → ℝ) (gamma : ℝ) (b : Point 2)
    (r : ℕ) (hr : 1 ≤ r) :
    affineWordVariation alpha beta gamma b (r+1) ≤
      2*(∑j : Fin 2,|(r : ℝ)*(alpha j-gamma*(b.y j : ℝ)/2)|)+
      2*(∑j : Fin 2,|(r : ℝ)*(beta j+gamma*(b.x j : ℝ)/2)|)+
      8*|(r : ℝ)^2*gamma| := by
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hratio : ((r+1 : ℕ) : ℝ) ≤ 2*(r : ℝ) := by
    push_cast
    linarith only [hr1]
  have hX : (∑j : Fin 2,|(r : ℝ)*(alpha j-gamma*(b.y j : ℝ)/2)|)=
      (r : ℝ)*(∑j : Fin 2,|alpha j-gamma*(b.y j : ℝ)/2|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul,abs_of_nonneg hr0]
  have hY : (∑j : Fin 2,|(r : ℝ)*(beta j+gamma*(b.x j : ℝ)/2)|)=
      (r : ℝ)*(∑j : Fin 2,|beta j+gamma*(b.x j : ℝ)/2|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul,abs_of_nonneg hr0]
  have hG : |(r : ℝ)^2*gamma|=(r : ℝ)^2*|gamma| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (r : ℝ))]
  have hK : 0 ≤ (∑j : Fin 2,|alpha j-gamma*(b.y j : ℝ)/2|)+
      (∑j : Fin 2,|beta j+gamma*(b.x j : ℝ)/2|) := by positivity
  have hlin := mul_le_mul_of_nonneg_right hratio hK
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (r+1)) hratio 2
  have hquad := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2*|gamma|)
  rw [hX,hY,hG]
  unfold affineWordVariation
  nlinarith only [hlin,hquad]

theorem crossing_rescaled_residual_le
    {A T : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hout : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hcontain : leftWordBall b (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6) :
    |symmetricAffineValue alpha beta gamma d b| ≤
      2*(∑j : Fin 2,|(r : ℝ)*(alpha j-gamma*(b.y j : ℝ)/2)|)+
      2*(∑j : Fin 2,|(r : ℝ)*(beta j+gamma*(b.x j : ℝ)/2)|)+
      8*|(r : ℝ)^2*gamma| :=
  (sourceRegularThrough_affine_crossing_localization hreg b step hb hout hr hrN
    alpha beta gamma d hcontain hsmall).trans
      (affineWordVariation_le_rescaled_coefficients alpha beta gamma b r hr)

/-- The normalization denominator is the ACTUAL Riesz/CLE normal norm. -/
theorem normalized_affine_level_bound (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hf : coefficientFunctional alpha beta gamma≠0)
    (hres : |d| ≤ 2*(∑j : Fin 2,|alpha j|)+2*(∑j : Fin 2,|beta j|)+8*|gamma|) :
    |(normalizedCoordinatePlane (coefficientFunctional alpha beta gamma) (-d)).2| ≤
      sourcePlaneWitnessRadius-1 := by
  let f := coefficientFunctional alpha beta gamma
  let q := normalizedCoordinatePlane f (-d)
  let D : ℝ := ‖functionalNormal (euclideanFunctional f)‖
  have hD : 0 < D := norm_pos_iff.mpr
    (functionalNormal_ne_zero _ (euclideanFunctional_ne_zero f hf))
  have hunit : ‖q.1‖=1 := normalizedCoordinatePlane_unit f hf (-d)
  have hraw (i : Fin 5) :
      |originalCoefficientVector alpha beta gamma i| ≤ D*‖sourceEvaluationVector i‖ := by
    have hc : sourceCoefficient q.1 i=originalCoefficientVector alpha beta gamma i/D :=
      sourceCoefficient_normalized_affine alpha beta gamma d i
    have hsource := sourceCoefficient_abs_le_basis_norm q.1 hunit i
    have hratio : |originalCoefficientVector alpha beta gamma i|/D ≤
        ‖sourceEvaluationVector i‖ := by
      simpa only [hc,abs_div,abs_of_pos hD] using hsource
    simpa only [mul_comm] using (div_le_iff₀ hD).mp hratio
  have h0 := hraw 0
  have h1 := hraw 1
  have h2 := hraw 2
  have h3 := hraw 3
  have h4 := hraw 4
  simp [originalCoefficientVector] at h0 h1 h2 h3 h4
  have hres' : |d| ≤ 2*(|alpha 0|+|alpha 1|)+
      2*(|beta 0|+|beta 1|)+8*|gamma| := by
    simpa only [Fin.sum_univ_two] using hres
  have hdbound : |d| ≤ D*(sourcePlaneWitnessRadius-1) := by
    unfold sourcePlaneWitnessRadius
    nlinarith only [hres',h0,h1,h2,h3,h4]
  change |(-d)/D| ≤ sourcePlaneWitnessRadius-1
  rw [abs_div,abs_neg,abs_of_pos hD]
  exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hdbound)

/-- The boundary point is constructed, rather than supplied as an input. -/
theorem unit_plane_cube_witness (q : PlaneParam) (hn : ‖q.1‖=1)
    (hlevel : |q.2| ≤ sourcePlaneWitnessRadius-1) :
    ∃x∈euclideanCube sourcePlaneWitnessRadius,⟪q.1,x⟫_ℝ=q.2 := by
  let x : PlaneSpace := q.2 • q.1
  have hxnorm : ‖x‖=|q.2| := by
    change ‖q.2 • q.1‖=|q.2|
    rw [norm_smul,Real.norm_eq_abs,hn,mul_one]
  have hxball : x∈Metric.ball (0 : PlaneSpace) sourcePlaneWitnessRadius := by
    rw [Metric.mem_ball,dist_zero_right,hxnorm]
    linarith only [hlevel]
  refine ⟨x,ball_subset_euclideanCube _ hxball,?_⟩
  change ⟪q.1,q.2 • q.1⟫_ℝ=q.2
  rw [real_inner_smul_right,unit_inner_self hn,mul_one]

/-- Original crossing and finite error derive nonconstancy, unit norm and the
fixed level bound for the ACTUAL pulled-back plane. -/
theorem crossing_recenteredPlane_bounds
    {A T : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hout : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hcontain : leftWordBall b (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6) :
    coefficientFunctional alpha beta gamma≠0 ∧
      ‖(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1‖=1 ∧
      |(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).2| ≤
        sourcePlaneWitnessRadius-1 := by
  have hf := crossing_functional_ne_zero hreg b step hb hout hr hrN
    alpha beta gamma d hcontain hsmall
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  let a := pointEquiv 2 (realify b)
  let ap := recenterAlpha alpha gamma a (r : ℝ)
  let bp := recenterBeta beta gamma a (r : ℝ)
  let gp := recenterGamma gamma (r : ℝ)
  let dp := recenterConstant alpha beta gamma d a
  have hA : ap=(fun j => (r : ℝ)*(alpha j-gamma*(b.y j : ℝ)/2)) := rfl
  have hB : bp=(fun j => (r : ℝ)*(beta j+gamma*(b.x j : ℝ)/2)) := rfl
  have hG : gp=(r : ℝ)^2*gamma := rfl
  have hres : |dp| ≤ 2*(∑j : Fin 2,|ap j|)+2*(∑j : Fin 2,|bp j|)+8*|gp| := by
    have h := crossing_rescaled_residual_le hreg b step hb hout hr hrN
      alpha beta gamma d hcontain hsmall
    simpa only [dp,a,recenterConstant,coordinateAffineValue_point,hA,hB,hG] using h
  have hf' : coefficientFunctional ap bp gp≠0 :=
    recenter_functional_ne_zero alpha beta gamma a (r : ℝ) hrpos.ne' hf
  refine ⟨hf,recenteredPlane_unit alpha beta gamma d a (r : ℝ) hrpos.ne' hf,?_⟩
  exact normalized_affine_level_bound ap bp gp dp hf' hres

theorem crossing_recenteredPlane_cube_witness
    {A T : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hout : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hcontain : leftWordBall b (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6) :
    coefficientFunctional alpha beta gamma≠0 ∧
      ‖(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1‖=1 ∧
      ∃x∈euclideanCube sourcePlaneWitnessRadius,
        ⟪(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1,x⟫_ℝ=
          (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).2 := by
  obtain ⟨hf,hn,hlevel⟩ := crossing_recenteredPlane_bounds hreg b step hb hout hr hrN
    alpha beta gamma d hcontain hsmall
  exact ⟨hf,hn,unit_plane_cube_witness _ hn hlevel⟩

/-- ONE radius is chosen before all cuts, regularity data, scales and models. -/
theorem exists_uniform_crossing_plane_witness :
    ∃H0 : ℝ,0 < H0 ∧
      ∀ (A T : Finset (Point 2)) (B N r : ℕ) (b : Point 2) (step : Letter 2)
        (alpha beta : Fin 2 → ℝ) (gamma d : ℝ),
        SourceRegularThrough A B N → b∈A → b*step.value∉A →
        1 ≤ r → r ≤ N → leftWordBall b (r+1) ⊆ T →
        B^6*(affineDisagreement A T alpha beta gamma d).card < r^6 →
        coefficientFunctional alpha beta gamma≠0 ∧
          ‖(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1‖=1 ∧
          ∃x∈euclideanCube H0,
            ⟪(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1,x⟫_ℝ=
              (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).2 := by
  refine ⟨sourcePlaneWitnessRadius,sourcePlaneWitnessRadius_pos,?_⟩
  intro A T B N r b step alpha beta gamma d hreg hb hout hr hrN hcontain hsmall
  exact crossing_recenteredPlane_cube_witness hreg b step hb hout hr hrN
    alpha beta gamma d hcontain hsmall

end
end RicciVerification.L1CrossingPlaneWitness
end

#print axioms RicciVerification.L1CrossingPlaneWitness.sourcePlaneWitnessRadius
#print axioms RicciVerification.L1CrossingPlaneWitness.sourcePlaneWitnessRadius_pos
#print axioms RicciVerification.L1CrossingPlaneWitness.sourceCoefficient_abs_le_basis_norm
#print axioms RicciVerification.L1CrossingPlaneWitness.crossing_functional_ne_zero
#print axioms RicciVerification.L1CrossingPlaneWitness.affineWordVariation_le_rescaled_coefficients
#print axioms RicciVerification.L1CrossingPlaneWitness.crossing_rescaled_residual_le
#print axioms RicciVerification.L1CrossingPlaneWitness.normalized_affine_level_bound
#print axioms RicciVerification.L1CrossingPlaneWitness.unit_plane_cube_witness
#print axioms RicciVerification.L1CrossingPlaneWitness.crossing_recenteredPlane_bounds
#print axioms RicciVerification.L1CrossingPlaneWitness.crossing_recenteredPlane_cube_witness
#print axioms RicciVerification.L1CrossingPlaneWitness.exists_uniform_crossing_plane_witness
