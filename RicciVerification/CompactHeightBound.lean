module

public import RicciVerification.CompactCharts

/-! A genuine dual estimate for the height differential of the compact
metric. The estimate is valid at both poles and is the differential input
for the lower meridian-distance bound. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

theorem pole_inner_tail {p : ℕ} (q v : PoleAmbient p) :
    inner ℝ q v = q 0 * v 0 + inner ℝ (poleTail p q) (poleTail p v) := by
  calc
    inner ℝ q v = inner ℝ (poleAssemble p (q 0, poleTail p q))
        (poleAssemble p (v 0, poleTail p v)) := by rw [poleAssemble_tail, poleAssemble_tail]
    _ = _ := poleAssemble_inner _ _

 theorem pole_height_tangent_sq_le {p : ℕ} (q : PoleSphere p) (v : PoleAmbient p)
    (hv : inner ℝ (q : PoleAmbient p) v = 0) :
    (v 0) ^ 2 ≤ (1 - ((q : PoleAmbient p) 0) ^ 2) * inner ℝ v v := by
  have hunit := pole_height_sq_add_tail_norm_sq q
  have htail : inner ℝ (poleTail p (q : PoleAmbient p)) (poleTail p (q : PoleAmbient p)) =
      1 - ((q : PoleAmbient p) 0) ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  have horth : inner ℝ (poleTail p (q : PoleAmbient p)) (poleTail p v) =
      -((q : PoleAmbient p) 0 * v 0) := by
    rw [pole_inner_tail] at hv
    linarith
  have hsplit := pole_inner_tail v v
  have hcs := real_inner_mul_inner_self_le (poleTail p (q : PoleAmbient p)) (poleTail p v)
  rw [horth, htail] at hcs
  nlinarith

 theorem latitudeSquared_eq_tail_norm {p m : ℕ} (S : ℝ) (q : Ambient p m) :
    latitudeSquared S q = S ^ 2 * ‖poleTail p q.1‖ ^ 2 := by
  simp only [latitudeSquared, EuclideanSpace.real_norm_sq_eq, poleTail_apply, firstCoordinate_apply]

 theorem pole_height_dual_tensor {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (v : Ambient p m)
    (hv : inner ℝ (q.1 : PoleAmbient p) v.1 = 0) :
    S ^ 2 * (v.1 0) ^ 2 ≤
      (1 - ((q.1 : PoleAmbient p) 0) ^ 2) * tensor S (inclusion q) v v := by
  let x : ℝ := 1 - ((q.1 : PoleAmbient p) 0) ^ 2
  have hx : 0 ≤ x := by
    dsimp [x]
    nlinarith [pole_height_sq_add_tail_norm_sq q.1,
      sq_nonneg ‖poleTail p (q.1 : PoleAmbient p)‖]
  have hlat : latitudeSquared S (inclusion q) = S ^ 2 * x := by
    rw [latitudeSquared_eq_tail_norm]
    change S ^ 2 * ‖poleTail p (q.1 : PoleAmbient p)‖ ^ 2 = _
    have heq : ‖poleTail p (q.1 : PoleAmbient p)‖ ^ 2 = x := by
      dsimp [x]
      linarith [pole_height_sq_add_tail_norm_sq q.1]
    rw [heq]
  have hid := D_add_latitudeSquared_mul_K S (inclusion q)
  rw [hlat] at hid
  have hcs := mul_le_mul_of_nonneg_left (pole_height_tangent_sq_le q.1 v.1 hv)
    (mul_nonneg (sq_nonneg S) (D_pos S (inclusion q)).le)
  have hfirst : S ^ 2 * (v.1 0) ^ 2 ≤ x *
      ((S ^ 2 * D S (inclusion q)) * inner ℝ v.1 v.1 +
        (S ^ 4 * K S (inclusion q)) * (v.1 0 * v.1 0)) := by
    calc
      S ^ 2 * (v.1 0) ^ 2 = S ^ 2 *
          (D S (inclusion q) + K S (inclusion q) * (S ^ 2 * x)) * (v.1 0) ^ 2 := by rw [hid]; ring
      _ = S ^ 2 * D S (inclusion q) * (v.1 0) ^ 2 +
          x * (S ^ 4 * K S (inclusion q) * (v.1 0 * v.1 0)) := by ring
      _ ≤ S ^ 2 * D S (inclusion q) * (x * inner ℝ v.1 v.1) +
          x * (S ^ 4 * K S (inclusion q) * (v.1 0 * v.1 0)) :=
        add_le_add hcs (le_refl _)
      _ = _ := by ring
  have hnonnegH : 0 ≤ αSquared S (inclusion q) *
      inner ℝ (horizontal (inclusion q) v) (horizontal (inclusion q) v) :=
    mul_nonneg (αSquared_pos hS _).le real_inner_self_nonneg
  have hnonnegZ : 0 ≤ βSquared S (inclusion q) * (η (inclusion q) v * η (inclusion q) v) :=
    mul_nonneg (βSquared_pos hS _).le (mul_self_nonneg _)
  have hpoly : (S ^ 2 * D S (inclusion q)) * inner ℝ v.1 v.1 +
      (S ^ 4 * K S (inclusion q)) * (v.1 0 * v.1 0) ≤ tensor S (inclusion q) v v := by
    rw [tensor_decomposition]
    linarith
  exact hfirst.trans (mul_le_mul_of_nonneg_left hpoly hx)

/-- The estimate concerns the actual metric and actual derivative of the
sphere inclusion, including the two poles. -/
theorem height_dual_metric {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    S ^ 2 * ((mvfderiv (model p m) inclusion q u).1 0) ^ 2 ≤
      (1 - ((q.1 : PoleAmbient p) 0) ^ 2) * (riemannianMetric p m S hS).inner q u u := by
  rw [riemannianMetric_inner]
  apply pole_height_dual_tensor hS
  rw [inclusion_mvfderiv]
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere q.1 u.1

#print axioms pole_height_tangent_sq_le
#print axioms pole_height_dual_tensor
#print axioms height_dual_metric

end
end RicciVerification.Compact