module

public import RicciVerification.CompactPoleProjection
public import RicciVerification.CompactVolumeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform global round-product lower bound for the actual compact
metric. The central coefficient is bounded below by1/4 (not byS/4):
its added kappa and the denominator cancel. Together with the already
proved horizontal and pole estimates this gives a genuine positive
unnormalized volume lower bound, without assuming pointed convergence.
Canonical product metrics and relative-volume density comparisons reuse
Mathlib and Tau Ceti contributors' pinned Apache-2.0 proofs. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem ambient_weights_lower {p m : ℕ} {S : ℝ} (hS : 16 ≤ S) (q : Manifold p m) :
    1 ≤ αSquared S (inclusion q) ∧ (1/4:ℝ) ≤ βSquared S (inclusion q) := by
  have hs : 0 < S := by linarith
  let r : ℝ := Real.sqrt (latitudeSquared S (inclusion q))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrS : r ≤ S := by
    have he := pole_height_sq_add_tail_norm_sq q.1
    have ht : ‖poleTail p (q.1 : PoleAmbient p)‖^2 ≤ 1 := by
      nlinarith [sq_nonneg ((q.1 : PoleAmbient p) 0)]
    have hb := mul_le_mul_of_nonneg_left ht (sq_nonneg S)
    have hlat := latitudeSquared_eq_tail_norm S (inclusion q)
    simp only [inclusion] at hlat
    rw [←hlat] at hb
    have heq : r^2 = latitudeSquared S (inclusion q) :=
      Real.sq_sqrt (latitudeSquared_nonneg S _)
    simp only [inclusion] at heq
    nlinarith
  have hU : paperU r = compactU S (inclusion q) := by
    change 1+(Real.sqrt (latitudeSquared S (inclusion q)))^2 = _
    rw [Real.sq_sqrt (latitudeSquared_nonneg S _)];rfl
  have ha : paperA r = A S (inclusion q) := by
    simp only [paperA,paperL,A,compactL,hU]
  constructor
  · have hk := κ_div_a_square_le_one hS hr hrS
    have hka : κ S ≤ (paperA r)^2 := (div_le_one (sq_pos_of_pos (paperA_pos r))).mp hk
    apply (le_div_iff₀ (κ_pos hs)).mpr
    simpa only [one_mul,ha] using hka
  · have hb := B_pos S (inclusion q)
    have hk := κ_pos hs
    apply (le_div_iff₀ (by positivity : 0 < 4*(κ S)^2)).mpr
    nlinarith [sq_nonneg (B S (inclusion q))]

 theorem tensor_ge_quarter_roundProduct {p m : ℕ} {S : ℝ} (hS : 16 ≤ S)
    (q : Manifold p m) (v : Ambient p m) :
    (1/4:ℝ)*(inner ℝ v.1 v.1+inner ℝ v.2 v.2) ≤ tensor S (inclusion q) v v := by
  obtain ⟨ha,hb⟩ := ambient_weights_lower hS q
  have hp := pole_weight_lower (show 1 ≤ S by linarith) q
  have hpn := real_inner_self_nonneg (x := v.1)
  have hhn := real_inner_self_nonneg (x := horizontal (inclusion q) v)
  have hzn := mul_self_nonneg (η (inclusion q) v)
  have hP := mul_le_mul_of_nonneg_right hp hpn
  have hH := mul_le_mul_of_nonneg_right ha hhn
  have hZ := mul_le_mul_of_nonneg_right hb hzn
  have hK : 0 ≤ (S^4*K S (inclusion q))*(v.1 0*v.1 0) := by
    exact mul_nonneg (mul_nonneg (by positivity) (K_pos S _).le) (mul_self_nonneg _)
  have he : inner ℝ (horizontal (inclusion q) v) (horizontal (inclusion q) v)+
      η (inclusion q) v*η (inclusion q) v = inner ℝ v.2 v.2 := by
    rw [horizontal_inner q v v];ring
  rw [tensor_decomposition]
  have hp4 : (1/4:ℝ)*inner ℝ v.1 v.1 ≤
      (S^2*D S (inclusion q))*inner ℝ v.1 v.1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (1/4:ℝ) ≤ S/2) hpn).trans hP
  linarith

 def volumeRoundProductMetric (p m : ℕ) :=
    (volumePoleRoundMetric p).prodTangentSpace (volumeHopfRoundMetric m)

 theorem volumeRoundProductMetric_inner {p m : ℕ} (q : Manifold p m)
    (u v : TangentSpace (model p m) q) :
    (volumeRoundProductMetric p m).inner q u v =
      inner ℝ (mvfderiv (model p m) inclusion q u).1 (mvfderiv (model p m) inclusion q v).1+
      inner ℝ (mvfderiv (model p m) inclusion q u).2 (mvfderiv (model p m) inclusion q v).2 := by
  rw [volumeRoundProductMetric,ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [volumePoleRoundMetric_inner,volumeHopfRoundMetric_inner,
    tangentSpaceProdEquiv_apply,inclusion_mvfderiv]

 theorem riemannianMetric_ge_quarter_roundProduct {p m : ℕ} {S : ℝ} (hS : 16 ≤ S)
    (q : Manifold p m) (u : TangentSpace (model p m) q) :
    (1/4:ℝ)*(volumeRoundProductMetric p m).inner q u u ≤
      (riemannianMetric p m S (by linarith)).inner q u u := by
  rw [volumeRoundProductMetric_inner,riemannianMetric_inner]
  exact tensor_ge_quarter_roundProduct hS q _

 theorem roundProduct_volume_le {p m : ℕ} {S : ℝ} (hS : 16 ≤ S) :
    Geometry.metricVolume (volumeRoundProductMetric p m) ≤
      (2:ℝ)^(p+2*m+2)*Geometry.metricVolume (riemannianMetric p m S (by linarith)) := by
  have h := Geometry.metricVolume_le_of_inner_le (riemannianMetric p m S (by linarith))
    (volumeRoundProductMetric p m) (by norm_num : (0:ℝ) ≤ 2)
    (fun q u => by have h := riemannianMetric_ge_quarter_roundProduct hS q u; nlinarith)
  have hd : p+1+(2*m+1) = p+2*m+2 := by omega
  simpa only [Module.finrank_prod,finrank_euclideanSpace_fin,hd] using h

#print axioms ambient_weights_lower
#print axioms tensor_ge_quarter_roundProduct
#print axioms riemannianMetric_ge_quarter_roundProduct
#print axioms roundProduct_volume_le

end
end RicciVerification.Compact
