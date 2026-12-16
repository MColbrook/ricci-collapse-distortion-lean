module

public import RicciVerification.CompactHeightBound
public import RicciVerification.CompactFibreWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A genuine global anisotropic upper comparison for the source metric:
the first round sphere is bounded with squared factor S^2 and the Hopf
round sphere with squared factor S. This includes both poles. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 theorem ambient_weights_le_radius {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (q : Ambient p m) :
    αSquared S q ≤ S ∧ βSquared S q ≤ S := by
  let r : ℝ := Real.sqrt (latitudeSquared S q)
  have hU : paperU r = compactU S q := by
    change 1 + (Real.sqrt (latitudeSquared S q))^2 = 1 + latitudeSquared S q
    rw [Real.sq_sqrt (latitudeSquared_nonneg S q)]
  have ha : paperA r = A S q := by simp only [paperA, paperL, A, compactL, hU]
  have hb : paperB r = B S q := by simp only [paperB, paperL, B, compactL, hU]
  constructor
  · simpa only [αSquared, ← ha] using horizontalWeight_le_radius hS r
  · simpa only [βSquared, ← hb] using verticalWeight_le_radius hS r

 theorem pole_tensor_le_round {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (v : Ambient p m)
    (hv : inner ℝ (q.1 : PoleAmbient p) v.1 = 0) :
    (S^2*D S (inclusion q))*inner ℝ v.1 v.1 +
      (S^4*K S (inclusion q))*(v.1 0*v.1 0) ≤ S^2*inner ℝ v.1 v.1 := by
  have hlat : latitudeSquared S (inclusion q) =
      S^2*(1-((q.1 : PoleAmbient p) 0)^2) := by
    rw [latitudeSquared_eq_tail_norm]
    change S^2*‖poleTail p (q.1 : PoleAmbient p)‖^2 = _
    have he := pole_height_sq_add_tail_norm_sq q.1
    nlinarith
  have hcs := mul_le_mul_of_nonneg_left (pole_height_tangent_sq_le q.1 v.1 hv)
    (mul_nonneg (pow_nonneg hS.le 4) (K_pos S (inclusion q)).le)
  have hid := D_add_latitudeSquared_mul_K S (inclusion q)
  calc
    _ ≤ (S^2*D S (inclusion q))*inner ℝ v.1 v.1 +
        (S^4*K S (inclusion q))*((1-((q.1 : PoleAmbient p) 0)^2)*inner ℝ v.1 v.1) := by
      nlinarith only [hcs]
    _ = S^2*(D S (inclusion q)+K S (inclusion q)*latitudeSquared S (inclusion q))*
        inner ℝ v.1 v.1 := by rw [hlat]; ring
    _ = _ := by rw [hid, mul_one]

 theorem tensor_le_roundProduct {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (v : Ambient p m)
    (hv : inner ℝ (q.1 : PoleAmbient p) v.1 = 0) :
    tensor S (inclusion q) v v ≤ S^2*inner ℝ v.1 v.1 + S*inner ℝ v.2 v.2 := by
  have hs : 0 < S := by linarith
  obtain ⟨ha,hb⟩ := ambient_weights_le_radius hS (inclusion q)
  have hH := mul_le_mul_of_nonneg_right ha
    (real_inner_self_nonneg (x := horizontal (inclusion q) v))
  have hZ := mul_le_mul_of_nonneg_right hb (mul_self_nonneg (η (inclusion q) v))
  have hP := pole_tensor_le_round hs q v hv
  have hh : inner ℝ (horizontal (inclusion q) v) (horizontal (inclusion q) v) +
      η (inclusion q) v*η (inclusion q) v = inner ℝ v.2 v.2 := by
    rw [horizontal_inner q v v]
    ring
  rw [tensor_decomposition]
  calc
    _ ≤ S^2*inner ℝ v.1 v.1 +
        S*inner ℝ (horizontal (inclusion q) v) (horizontal (inclusion q) v) +
        S*(η (inclusion q) v*η (inclusion q) v) := by linarith only [hP,hH,hZ]
    _ = S^2*inner ℝ v.1 v.1 + S*(inner ℝ (horizontal (inclusion q) v)
        (horizontal (inclusion q) v)+η (inclusion q) v*η (inclusion q) v) := by ring
    _ = _ := by rw [hh]

 theorem riemannianMetric_le_roundProduct {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (u : TangentSpace (model p m) q) :
    (riemannianMetric p m S (by linarith)).inner q u u ≤
      S^2*inner ℝ ((mvfderiv (model p m) inclusion q u).1)
        ((mvfderiv (model p m) inclusion q u).1) +
      S*inner ℝ ((mvfderiv (model p m) inclusion q u).2)
        ((mvfderiv (model p m) inclusion q u).2) := by
  rw [riemannianMetric_inner]
  apply tensor_le_roundProduct hS
  rw [inclusion_mvfderiv]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere q.1 u.1

#print axioms ambient_weights_le_radius
#print axioms tensor_le_roundProduct
#print axioms riemannianMetric_le_roundProduct

end
end RicciVerification.Compact
