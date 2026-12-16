module

public import RicciVerification.GrushinLimitProductEmbedding
public import RicciVerification.FiniteSphereEmbedding

/-! ONE absolute distortion for all actual model families in the source
Proposition6.1: Y_m, finite round products, and both flat Euclidean cases.
The shared constant precedes every dimension and sphere radius. This
assembles embedding conclusions only; convergence is supplied separately. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
set_option Elab.async false
namespace RicciVerification.Blowdown

 def sphereEmbeddingTargetReindex (p m : ℕ) :
    SphereFlatTarget p m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (p+2*m+3)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))

 theorem all_limit_models_absolute_euclidean_embedding :
    ∃C : ℝ,1≤C ∧
      (∀m : ℕ,∃f : LimitSpace m → EuclideanSpace ℝ (Fin (2*m+3)),Function.Injective f ∧
        ∀x y,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dist x y) ∧
      (∀(p m : ℕ)(hp : p≠0)(σ : ℝ)(hσ : 0<σ),
        ∃f : SphereProductSpace p m → EuclideanSpace ℝ (Fin (p+2*m+3)),Function.Injective f ∧
          ∀x y,@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y≤dist (f x) (f y) ∧
            dist (f x) (f y)≤C*@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y) ∧
      (∀n : ℕ,∃f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),Function.Injective f ∧
        ∀x y,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dist x y) := by
  obtain ⟨D,hD,hY⟩ := exists_grushin_limit_euclidean_embedding
  let C := max D (Real.pi/2)
  have hDC : D≤C := le_max_left _ _
  have hπC : Real.pi/2≤C := le_max_right _ _
  refine ⟨C,hD.trans hDC,?_,?_,?_⟩
  · intro m
    obtain ⟨f,hfi,hf⟩ := hY m
    refine ⟨f,hfi,?_⟩
    intro x y
    exact ⟨(hf x y).1,(hf x y).2.trans (mul_le_mul_of_nonneg_right hDC dist_nonneg)⟩
  · intro p m hp σ hσ
    obtain ⟨f,hfi,hf⟩ := finite_sphere_euclidean_embedding (m:=m) hp hσ
    let e := sphereEmbeddingTargetReindex p m
    refine ⟨fun q => e (f q),e.injective.comp hfi,?_⟩
    intro x y
    rw [e.dist_map]
    exact ⟨(hf x y).1,(hf x y).2.trans (mul_le_mul_of_nonneg_right hπC
      (@dist_nonneg (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x y))⟩
  · intro n
    refine ⟨id,Function.injective_id,?_⟩
    intro x y
    refine ⟨le_refl _,?_⟩
    have hm := mul_le_mul_of_nonneg_right (hD.trans hDC) (dist_nonneg (x:=x) (y:=y))
    simpa only [one_mul,id_eq] using hm

end RicciVerification.Blowdown
end

#print axioms RicciVerification.Blowdown.sphereEmbeddingTargetReindex
#print axioms RicciVerification.Blowdown.all_limit_models_absolute_euclidean_embedding
