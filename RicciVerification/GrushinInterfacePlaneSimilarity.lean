module

public import RicciVerification.GrushinInterfaceHalfCoordinates
public import RicciVerification.GrushinChildPlaneSimilarity
public import RicciVerification.GrushinBilinearBandRadius
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The ACTUAL horizontal interface plane map is a surjective affine
Euclidean similarity of exact scale1/7. Orthogonality comes from the actual
finite frame certificates, not a product-norm identification. Surjectivity
reuses canonical finite-dimensional injective/surjective and affine-linear
transfer theorems (Mathlib contributors, Apache2). Kernel and outer radii
transport only for a supplied actual reference body; no paired-slice image
or common whole-tube kernel is assumed here. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iInterfacePlaneLinear (j : Fin 48) : CrossSpace→ₗ[ℝ]UnitSpace where
  toFun p := (p 0/7) • gridDirectionVector (iInterfaceTangent j)+(p 1/7) • gridDirectionVector (iInterfaceOtherHorizontal j)
  map_add' p q := by
    ext d
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  map_smul' a p := by
    ext d
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

 def iInterfacePlaneAffine (j : Fin 48) : CrossSpace→ᵃ[ℝ]CrossSpace :=
    crossCoordinatesLinear.toAffineMap.comp
      ((AffineMap.const ℝ CrossSpace (corePoint (iInterfacePoint j)))+(iInterfacePlaneLinear j).toAffineMap)

 theorem iInterfacePlaneAffine_apply (j : Fin 48) (p : CrossSpace) :
    iInterfacePlaneAffine j p=crossCoordinates (corePoint (iInterfacePoint j)+
      ((p 0/7) • gridDirectionVector (iInterfaceTangent j)+(p 1/7) • gridDirectionVector (iInterfaceOtherHorizontal j))) := rfl

 theorem iInterfaceRawPoint_cross (j : Fin 48) (x y b : ℝ) :
    crossCoordinates (iInterfaceRawPoint j x y b)=iInterfacePlaneAffine j (referenceBendPlane (x,y)) := by
  ext d
  fin_cases d <;>
    simp [iInterfaceRawPoint,iInterfacePlaneAffine,iInterfacePlaneLinear,crossCoordinatesLinear,crossCoordinates,
      gridDirectionVector,coordinateUnitVector,referenceBendPlane,PiLp.add_apply,PiLp.smul_apply] <;> ring

 theorem iInterfacePlaneAffine_dist (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) (p q : CrossSpace) :
    dist (iInterfacePlaneAffine j p) (iInterfacePlaneAffine j q)=dist p q/7 := by
  let T0 : ℝ := (gridCoord (iInterfaceTangent j) 0 : ℝ)
  let T1 : ℝ := (gridCoord (iInterfaceTangent j) 1 : ℝ)
  let W0 : ℝ := (gridCoord (iInterfaceOtherHorizontal j) 0 : ℝ)
  let W1 : ℝ := (gridCoord (iInterfaceOtherHorizontal j) 1 : ℝ)
  have hs := (source_i_interface_tangent_axis_codes j).2 hj
  have hTT : (gridCoord (iInterfaceTangent j) 0 : ℝ)^2+(gridCoord (iInterfaceTangent j) 1 : ℝ)^2=1 := by
    exact_mod_cast hs.2.1
  have hWW : (gridCoord (iInterfaceOtherHorizontal j) 0 : ℝ)^2+(gridCoord (iInterfaceOtherHorizontal j) 1 : ℝ)^2=1 := by
    exact_mod_cast hs.2.2.1
  have hTW : (gridCoord (iInterfaceTangent j) 0 : ℝ)*(gridCoord (iInterfaceOtherHorizontal j) 0 : ℝ)+
      (gridCoord (iInterfaceTangent j) 1 : ℝ)*(gridCoord (iInterfaceOtherHorizontal j) 1 : ℝ)=0 := by
    have h := hs.2.2.2
    change gridCoord (iInterfaceTangent j) 0*gridCoord (iInterfaceOtherHorizontal j) 0+
      gridCoord (iInterfaceTangent j) 1*gridCoord (iInterfaceOtherHorizontal j) 1+
      gridCoord (iInterfaceTangent j) 2*gridCoord (iInterfaceOtherHorizontal j) 2=0 at h
    rw [hj,zero_mul,add_zero] at h
    exact_mod_cast h
  change T0^2+T1^2=1 at hTT
  change W0^2+W1^2=1 at hWW
  change T0*W0+T1*W1=0 at hTW
  apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num : (0 : ℝ)≤7))).mp
  calc
    _ = (((p 0-q 0)/7)*T0+((p 1-q 1)/7)*W0)^2+
        (((p 0-q 0)/7)*T1+((p 1-q 1)/7)*W1)^2 := by
      simp only [iInterfacePlaneAffine_apply,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two,PiLp.sub_apply]
      change ((corePoint (iInterfacePoint j) 0+((p 0/7)*T0+(p 1/7)*W0))-
          (corePoint (iInterfacePoint j) 0+((q 0/7)*T0+(q 1/7)*W0)))^2+
        ((corePoint (iInterfacePoint j) 1+((p 0/7)*T1+(p 1/7)*W1))-
          (corePoint (iInterfacePoint j) 1+((q 0/7)*T1+(q 1/7)*W1)))^2=_
      ring
    _ = ((p 0-q 0)^2*(T0^2+T1^2)+(p 1-q 1)^2*(W0^2+W1^2)+
        2*(p 0-q 0)*(p 1-q 1)*(T0*W0+T1*W1))/49 := by ring
    _ = ((p 0-q 0)^2+(p 1-q 1)^2)/49 := by rw [hTT,hWW,hTW];ring
    _ = _ := by
      rw [div_pow,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      ring

 theorem iInterfacePlaneAffine_injective (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) :
    Function.Injective (iInterfacePlaneAffine j) := by
  intro p q he
  have h := iInterfacePlaneAffine_dist j hj p q
  rw [he,dist_self] at h
  exact dist_eq_zero.mp (by linarith : dist p q=0)

 theorem iInterfacePlaneAffine_surjective (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0) :
    Function.Surjective (iInterfacePlaneAffine j) := by
  apply (iInterfacePlaneAffine j).linear_surjective_iff.mp
  exact LinearMap.surjective_of_injective
    ((iInterfacePlaneAffine j).linear_injective_iff.mpr (iInterfacePlaneAffine_injective j hj))

 theorem iInterfacePlaneAffine_kernel_ball (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    {S : Set CrossSpace} {p c : CrossSpace} {ρ : ℝ}
    (hK : ∀x : CrossSpace,dist x p≤ρ → x∈S ∧ StarConvex ℝ x S)
    (hc : dist c (iInterfacePlaneAffine j p)≤ρ/7) :
    c∈iInterfacePlaneAffine j '' S ∧ StarConvex ℝ c (iInterfacePlaneAffine j '' S) := by
  obtain ⟨x,hx⟩ := iInterfacePlaneAffine_surjective j hj c
  have hd : dist x p≤ρ := by rw [←hx,iInterfacePlaneAffine_dist j hj] at hc;linarith
  have h := hK x hd
  have hs := StarConvex.affine_image (iInterfacePlaneAffine j) h.2
  rw [hx] at hs
  exact ⟨⟨x,h.1,hx⟩,hs⟩

 theorem iInterfacePlaneAffine_outer_radius (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    {S : Set CrossSpace} {p c : CrossSpace} {R : ℝ}
    (hR : ∀x∈S,dist x p≤R) (hc : c∈iInterfacePlaneAffine j '' S) :
    dist c (iInterfacePlaneAffine j p)≤R/7 := by
  obtain ⟨x,hx,rfl⟩ := hc
  rw [iInterfacePlaneAffine_dist j hj]
  exact div_le_div_of_nonneg_right (hR x hx) (by norm_num)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneLinear
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine_apply
#print axioms RicciVerification.Grushin.Wu.iInterfaceRawPoint_cross
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine_dist
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine_injective
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine_surjective
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine_kernel_ball
#print axioms RicciVerification.Grushin.Wu.iInterfacePlaneAffine_outer_radius
