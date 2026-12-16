module

public import RicciVerification.ReducedMetric
public import Mathlib.LinearAlgebra.StdBasis

/-! A genuine basis of the tangent model at every point, giving the
unscaled frame used by the Koszul and curvature computations. -/

@[expose] public section

open scoped BigOperators
namespace RicciVerification.Reduced
noncomputable section

abbrev FrameIndex (m : ℕ) := Fin 1 ⊕ (Fin m ⊕ (Fin m ⊕ Unit))

def frameEquiv {m : ℕ} (q : Space m) : Space m ≃ₗ[ℝ] Space m where
  toFun v := (v.1, v.2.1, v.2.2.1, v.2.2.2 + ∑ i, q.2.1 i * v.2.2.1 i)
  invFun v := (v.1, v.2.1, v.2.2.1, v.2.2.2 - ∑ i, q.2.1 i * v.2.2.1 i)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' v w := by
    ext <;> simp [mul_add, Finset.sum_add_distrib, add_assoc, add_left_comm]
  map_smul' c v := by
    ext <;> simp [mul_add, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

def coordinateBasis (m : ℕ) : Module.Basis (FrameIndex m) ℝ (Space m) :=
  (Pi.basisFun ℝ (Fin 1)).prod
    ((Pi.basisFun ℝ (Fin m)).prod
      ((Pi.basisFun ℝ (Fin m)).prod (Module.Basis.singleton Unit ℝ)))

def frameBasis {m : ℕ} (q : Space m) : Module.Basis (FrameIndex m) ℝ (Space m) :=
  (coordinateBasis m).map (frameEquiv q)

@[simp] theorem frameBasis_R {m : ℕ} (q : Space m) :
    frameBasis q (Sum.inl 0) = R q := by
  ext <;> simp [frameBasis, coordinateBasis, frameEquiv, R, Pi.basisFun_apply, Fin.eq_zero]

@[simp] theorem frameBasis_X {m : ℕ} (q : Space m) (i : Fin m) :
    frameBasis q (Sum.inr (Sum.inl i)) = X i q := by
  ext <;> simp [frameBasis, coordinateBasis, frameEquiv, X, Pi.basisFun_apply]

@[simp] theorem frameBasis_Y {m : ℕ} (q : Space m) (i : Fin m) :
    frameBasis q (Sum.inr (Sum.inr (Sum.inl i))) = Y i q := by
  classical
  ext <;> simp [frameBasis, coordinateBasis, frameEquiv, Pi.basisFun_apply, Pi.single_apply]

@[simp] theorem frameBasis_Z {m : ℕ} (q : Space m) :
    frameBasis q (Sum.inr (Sum.inr (Sum.inr ()))) = Z q := by
  ext <;> simp [frameBasis, coordinateBasis, frameEquiv, Z]

end
end RicciVerification.Reduced
