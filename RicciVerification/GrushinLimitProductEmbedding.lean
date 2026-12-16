module

public import RicciVerification.GrushinLimitProductCoordinates
public import RicciVerification.GrushinRoundCompletedEmbedding

/-! An actual Euclidean embedding of the paper's Y_m with its genuine
L2 product metric. The completed Grushin map is supplied by the preceding
unconditional construction. One absolute distortion precedes EVERY m,
and the literal target has exactly2m+3 real coordinates. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
set_option Elab.async false
namespace RicciVerification.Blowdown

 def grushinProductMap (m : ℕ) (g : Grushin.HalfPlane → EuclideanSpace ℝ (Fin 3))
    (q : LimitSpace m) : GrushinProductTarget m :=
    grushinProductEuclideanIsometry m (WithLp.toLp 2 ((WithLp.ofLp q).1,g (WithLp.ofLp q).2))

 theorem grushinProductMap_dist_sq (m : ℕ) (g : Grushin.HalfPlane → EuclideanSpace ℝ (Fin 3))
    (x y : LimitSpace m) :
    (dist (grushinProductMap m g x) (grushinProductMap m g y))^2=
      (dist (WithLp.ofLp x).1 (WithLp.ofLp y).1)^2+(dist (g (WithLp.ofLp x).2) (g (WithLp.ofLp y).2))^2 := by
  simpa only [grushinProductMap,WithLp.ofLp_toLp] using grushinProductEuclideanIsometry_dist_sq m
    (WithLp.toLp 2 ((WithLp.ofLp x).1,g (WithLp.ofLp x).2))
    (WithLp.toLp 2 ((WithLp.ofLp y).1,g (WithLp.ofLp y).2))

 theorem grushinProductMap_bounds (m : ℕ) (D : ℝ) (hD : 1≤D)
    (g : Grushin.HalfPlane → EuclideanSpace ℝ (Fin 3))
    (hg : ∀a b : Grushin.HalfPlane,dist a b≤dist (g a) (g b) ∧ dist (g a) (g b)≤D*dist a b)
    (x y : LimitSpace m) :
    dist x y≤dist (grushinProductMap m g x) (grushinProductMap m g y) ∧
      dist (grushinProductMap m g x) (grushinProductMap m g y)≤D*dist x y := by
  have hs : (dist x y)^2=(dist (WithLp.ofLp x).1 (WithLp.ofLp y).1)^2+
      (dist (WithLp.ofLp x).2 (WithLp.ofLp y).2)^2 := by
    rw [limit_dist,Real.sq_sqrt (by positivity)]
  have ht := grushinProductMap_dist_sq m g x y
  have hb := hg (WithLp.ofLp x).2 (WithLp.ofLp y).2
  have hlSq := pow_le_pow_left₀ dist_nonneg hb.1 2
  have huSq := pow_le_pow_left₀ dist_nonneg hb.2 2
  have hD2 : (1 : ℝ)≤D^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1) hD 2
  have hHorizontal := mul_le_mul_of_nonneg_right hD2
    (sq_nonneg (dist (WithLp.ofLp x).1 (WithLp.ofLp y).1))
  constructor
  · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    nlinarith only [hs,ht,hlSq]
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith only [hD] : 0≤D) dist_nonneg)).mp
    nlinarith only [hs,ht,huSq,hHorizontal]

 theorem exists_grushin_limit_euclidean_embedding :
    ∃D : ℝ,1≤D ∧ ∀m : ℕ,∃f : LimitSpace m → EuclideanSpace ℝ (Fin (2*m+3)),
      Function.Injective f ∧ ∀x y : LimitSpace m,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤D*dist x y := by
  obtain ⟨D,hD,g,_hgInj,hg⟩ := Grushin.Wu.roundGrushin_euclidean_three_embedding
  refine ⟨D,hD,?_⟩
  intro m
  refine ⟨grushinProductMap m g,?_,grushinProductMap_bounds m D hD g hg⟩
  intro x y he
  have hd := (grushinProductMap_bounds m D hD g hg x y).1
  rw [he,dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

end RicciVerification.Blowdown
end

#print axioms RicciVerification.Blowdown.grushinProductMap
#print axioms RicciVerification.Blowdown.grushinProductMap_dist_sq
#print axioms RicciVerification.Blowdown.grushinProductMap_bounds
#print axioms RicciVerification.Blowdown.exists_grushin_limit_euclidean_embedding
