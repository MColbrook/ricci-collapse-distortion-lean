module

public import RicciVerification.BlowdownLimitSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Genuine L2 concatenation into exactly2m+3 Euclidean coordinates.
Mathlib's sumPiLpEquivProdLpPiLp and finite index isometries are reused,
not a continuous linear equivalence to the max-norm product. -/
@[expose] public section
noncomputable section
open Set Metric
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Blowdown

 abbrev GrushinProductFlat (m : ℕ) := WithLp 2 (Horizontal m × EuclideanSpace ℝ (Fin 3))

 abbrev GrushinProductTarget (m : ℕ) := EuclideanSpace ℝ (Fin (2*m+3))

 def grushinProductEuclideanIsometry (m : ℕ) : GrushinProductFlat m ≃ₗᵢ[ℝ] GrushinProductTarget m :=
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜:=ℝ) 2 (fun _ : Fin (2*m) ⊕ Fin 3 => ℝ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

 theorem grushinProductTarget_finrank (m : ℕ) : Module.finrank ℝ (GrushinProductTarget m)=2*m+3 := by
  simp only [GrushinProductTarget,finrank_euclideanSpace_fin]

 theorem grushinProductEuclideanIsometry_dist (m : ℕ) (a b : GrushinProductFlat m) :
    dist (grushinProductEuclideanIsometry m a) (grushinProductEuclideanIsometry m b)=
      Real.sqrt (dist (WithLp.ofLp a).1 (WithLp.ofLp b).1^2+dist (WithLp.ofLp a).2 (WithLp.ofLp b).2^2) := by
  rw [(grushinProductEuclideanIsometry m).dist_map,WithLp.prod_dist_eq_add (by norm_num : 0<(2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat,Real.sqrt_eq_rpow,WithLp.fst,WithLp.snd] <;> rfl

 theorem grushinProductEuclideanIsometry_dist_sq (m : ℕ) (a b : GrushinProductFlat m) :
    (dist (grushinProductEuclideanIsometry m a) (grushinProductEuclideanIsometry m b))^2=
      (dist (WithLp.ofLp a).1 (WithLp.ofLp b).1)^2+(dist (WithLp.ofLp a).2 (WithLp.ofLp b).2)^2 := by
  rw [grushinProductEuclideanIsometry_dist,Real.sq_sqrt (by positivity)]

end RicciVerification.Blowdown
end

#print axioms RicciVerification.Blowdown.GrushinProductFlat
#print axioms RicciVerification.Blowdown.GrushinProductTarget
#print axioms RicciVerification.Blowdown.grushinProductEuclideanIsometry
#print axioms RicciVerification.Blowdown.grushinProductTarget_finrank
#print axioms RicciVerification.Blowdown.grushinProductEuclideanIsometry_dist
#print axioms RicciVerification.Blowdown.grushinProductEuclideanIsometry_dist_sq
