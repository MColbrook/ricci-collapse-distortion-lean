module

public import RicciVerification.PointedPolePullback
public import RicciVerification.PointedHopfPullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identification of the actual compact pointed-chart pullback with the
joint smooth family, including the Cartesian polar axis. The first
block uses the proved native meridian differential and axis extension;
the second block uses the actual Hopf differential in original real
Heisenberg coordinates. No tensor, chart or convergence identity is an
assumption. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem compact_tensor_split {p m : ℕ} (S : ℝ) (q : Compact.Manifold p m)
    (v w : Compact.Ambient p m) :
    Compact.tensor S (Compact.inclusion q) v w =
      Comparison.poleTensor S (q.1 : Compact.PoleAmbient p) v.1 w.1+
      Compact.αSquared S (Compact.inclusion q)*
        (inner ℝ v.2 w.2-Compact.η (Compact.inclusion q) v*Compact.η (Compact.inclusion q) w)+
      Compact.βSquared S (Compact.inclusion q)*
        (Compact.η (Compact.inclusion q) v*Compact.η (Compact.inclusion q) w) := by
  have hD : Compact.D S (Compact.inclusion q) =
      Compact.D S ((q.1 : Compact.PoleAmbient p),(0 : Compact.HopfAmbient 0)) := rfl
  have hK : Compact.K S (Compact.inclusion q) =
      Compact.K S ((q.1 : Compact.PoleAmbient p),(0 : Compact.HopfAmbient 0)) := rfl
  rw [Compact.tensor_on_spheres,Comparison.poleTensor_apply,hD,hK]

 theorem ambientMap_fderiv {p m : ℕ} {S : ℝ} (hS : 0 < S) (q v : Cartesian.Space p m) :
    fderiv ℝ (ambientMap S) q v =
      (fderiv ℝ (poleMap S) (firstLinear p m q) (firstLinear p m v),
        fderiv ℝ (hopfAmbientMap (Compact.κ S)) q v) := by
  have hp := ((poleMap_contDiff p S).differentiable (by simp) (firstLinear p m q)).hasFDerivAt.comp q
    (firstLinear p m).hasFDerivAt
  have hh := ((hopfAmbientMap_contDiff (p := p) (m := m) (Compact.κ_pos hS).le).differentiable
    (by simp) q).hasFDerivAt
  have hf : HasFDerivAt (ambientMap S)
      (((fderiv ℝ (poleMap S) (firstLinear p m q)).comp (firstLinear p m)).prod
        (fderiv ℝ (hopfAmbientMap (Compact.κ S)) q)) q := hp.prodMk hh
  rw [hf.fderiv,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]

 theorem pullbackTensor_split_diagonal {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q v : Cartesian.Space p m) :
    pullbackTensor S q v v =
      Comparison.poleTensor S (poleMap S (firstLinear p m q))
        (fderiv ℝ (poleMap S) (firstLinear p m q) (firstLinear p m v))
        (fderiv ℝ (poleMap S) (firstLinear p m q) (firstLinear p m v))+
      (capA (Compact.κ S,q)^2/Compact.κ S)*
        (‖fderiv ℝ (hopfAmbientMap (Compact.κ S)) q v‖^2-
          (inner ℂ (hopfAmbientMap (Compact.κ S) q)
            (fderiv ℝ (hopfAmbientMap (Compact.κ S)) q v)).im^2)+
      ((capB (Compact.κ S,q)+Compact.κ S)^2/(4*(Compact.κ S)^2))*
        (inner ℂ (hopfAmbientMap (Compact.κ S) q)
          (fderiv ℝ (hopfAmbientMap (Compact.κ S)) q v)).im^2 := by
  have h := compact_tensor_split S (sphereMap p m S hS q)
    (fderiv ℝ (ambientMap S) q v) (fderiv ℝ (ambientMap S) q v)
  have he : Compact.inclusion (sphereMap p m S hS q) = ambientMap S q := rfl
  rw [he] at h
  simp only [ambientMap_fderiv hS,Compact.η_eq_im_complexInner,Compact.αSquared,
    Compact.βSquared,capA_ambientMap hS,capB_ambientMap hS,real_inner_self_eq_norm_sq] at h
  have hp : ((sphereMap p m S hS q).1 : Compact.PoleAmbient p) =
      poleMap S (firstLinear p m q) := rfl
  have hh : (ambientMap S q).2 = hopfAmbientMap (Compact.κ S) q := rfl
  rw [hp,hh] at h
  simpa only [pullbackTensor,ContinuousLinearMap.bilinearComp_apply,ambientMap_fderiv hS,
    pow_two] using h

 theorem pullbackTensor_diagonal {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q v : Cartesian.Space p m) : pullbackTensor S q v v = family (Compact.κ S,q) v v := by
  have hs := pullbackTensor_split_diagonal hS q v
  have hp := congrArg (fun T => T (firstLinear p m v) (firstLinear p m v))
    (polePullback_eq hS (firstLinear p m q))
  simp only [polePullback,ContinuousLinearMap.bilinearComp_apply,poleFamily_apply,
    real_inner_self_eq_norm_sq] at hp
  have hh := hopf_group_pairing_diagonal (Compact.κ_pos hS)
    (capA (Compact.κ S,q)) (capB (Compact.κ S,q)) q v
  rw [family_apply]
  simp only [capD,capK,poleParameters,Compact.κ_square hS,real_inner_self_eq_norm_sq]
  linear_combination hs+hp+hh

 theorem family_symmetric {p m : ℕ} (z : ℝ × Cartesian.Space p m) (v w : Cartesian.Space p m) :
    family z v w = family z w v := by
  rw [family_apply,family_apply]
  simp only [real_inner_comm]
  ring

 theorem pullbackTensor_symmetric {p m : ℕ} (S : ℝ) (q v w : Cartesian.Space p m) :
    pullbackTensor S q v w = pullbackTensor S q w v := by
  exact Compact.tensor_symmetric S (ambientMap S q)
    (fderiv ℝ (ambientMap S) q v) (fderiv ℝ (ambientMap S) q w)

/-- The actual smooth compact metric pulled back by the actual full
pointed chart equals its jointly smooth Cartesian family at all points. -/
 theorem pullbackTensor_eq_family {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Cartesian.Space p m) : pullbackTensor S q = family (Compact.κ S,q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hv := pullbackTensor_diagonal hS q v
  have hw := pullbackTensor_diagonal hS q w
  have hsum := pullbackTensor_diagonal hS q (v+w)
  simp only [map_add,add_apply] at hsum
  rw [pullbackTensor_symmetric S q w v,family_symmetric (Compact.κ S,q) w v] at hsum
  linarith

 theorem native_chart_metric_eq_family {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q v w : Cartesian.Space p m) :
    (Compact.riemannianMetric p m S hS).inner (sphereMap p m S hS q)
      (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q
        ((NormedSpace.fromTangentSpace q).symm v))
      (mfderiv 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m) (sphereMap p m S hS) q
        ((NormedSpace.fromTangentSpace q).symm w)) = family (Compact.κ S,q) v w := by
  rw [←pullbackTensor_eq_native_inner hS,pullbackTensor_eq_family hS]

#print axioms compact_tensor_split
#print axioms pullbackTensor_diagonal
#print axioms pullbackTensor_eq_family
#print axioms native_chart_metric_eq_family

end
end RicciVerification.Pointed
