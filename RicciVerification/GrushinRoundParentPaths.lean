module

public import RicciVerification.GrushinRoundClosedPathHit
public import RicciVerification.GrushinLBlockBilipschitz
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Quantitatively controlled paths inside BOTH literal parent blocks.
The L path pulls back through the genuine unbend, uses a straight segment
inside I, then applies the actual bend. Its bound uses the proved8 and212
Euclidean Lipschitz constants, hence1696<=3180. The ambient straight
segment between two L points is not assumed to remain in L. -/
@[expose] public section
noncomputable section
open Set Metric AffineMap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iBlock_lineMap_mem (x y : UnitSpace) (hx : x∈iBlock) (hy : y∈iBlock)
    (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : lineMap x y t∈iBlock := by
  have hinter {a b u v : ℝ} (hu : u∈Icc a b) (hv : v∈Icc a b) :
      (1-t)*u+t*v∈Icc a b := by
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.1),
        mul_nonneg ht.1 (sub_nonneg.mpr hv.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hv.2)]
  rw [lineMap_apply_module]
  exact ⟨hinter hx.1 hy.1,hinter hx.2.1 hy.2.1,hinter hx.2.2 hy.2.2⟩

 theorem lineMap_endpoint_dist_le (x y : UnitSpace) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    dist (lineMap x y t) x≤dist x y ∧ dist (lineMap x y t) y≤dist x y := by
  constructor
  · rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (dist_nonneg (x:=x) (y:=y))]
  · rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith only [mul_nonneg ht.1 (dist_nonneg (x:=x) (y:=y))]

 def roundPrototypeParentPath (k : Bool) (x y : UnitSpace) (t : ℝ) : UnitSpace :=
    if k then lBend (lineMap (lUnbend x) (lUnbend y) t) else lineMap x y t

 theorem continuous_roundPrototypeParentPath (k : Bool) (x y : UnitSpace) :
    Continuous (roundPrototypeParentPath k x y) := by
  cases k
  · exact (lipschitzWith_lineMap x y).continuous
  · exact continuous_lBend.comp (lipschitzWith_lineMap (lUnbend x) (lUnbend y)).continuous

 theorem roundPrototypeParentPath_endpoints (k : Bool) (x y : UnitSpace)
    (hx : x∈roundPrototypeParent k) (hy : y∈roundPrototypeParent k) :
    roundPrototypeParentPath k x y 0=x ∧ roundPrototypeParentPath k x y 1=y := by
  cases k
  · change lineMap x y (0 : ℝ)=x ∧ lineMap x y (1 : ℝ)=y
    simp only [lineMap_apply_zero,lineMap_apply_one,and_self]
  · change lBend (lineMap (lUnbend x) (lUnbend y) (0 : ℝ))=x ∧
      lBend (lineMap (lUnbend x) (lUnbend y) (1 : ℝ))=y
    rw [lineMap_apply_zero,lineMap_apply_one,lBend_lUnbend hx,lBend_lUnbend hy]
    exact ⟨rfl,rfl⟩

 theorem roundPrototypeParentPath_mem_and_bounds (k : Bool) (x y : UnitSpace)
    (hx : x∈roundPrototypeParent k) (hy : y∈roundPrototypeParent k)
    (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    roundPrototypeParentPath k x y t∈roundPrototypeParent k ∧
      dist (roundPrototypeParentPath k x y t) x≤3180*dist x y ∧
      dist (roundPrototypeParentPath k x y t) y≤3180*dist x y := by
  cases k
  · change lineMap x y t∈iBlock ∧ dist (lineMap x y t) x≤3180*dist x y ∧
      dist (lineMap x y t) y≤3180*dist x y
    have hd := lineMap_endpoint_dist_le x y t ht
    exact ⟨iBlock_lineMap_mem x y hx hy t ht,
      by nlinarith only [hd.1,dist_nonneg (x:=x) (y:=y)],
      by nlinarith only [hd.2,dist_nonneg (x:=x) (y:=y)]⟩
  · change lBend (lineMap (lUnbend x) (lUnbend y) t)∈lBlock ∧
      dist (lBend (lineMap (lUnbend x) (lUnbend y) t)) x≤3180*dist x y ∧
      dist (lBend (lineMap (lUnbend x) (lUnbend y) t)) y≤3180*dist x y
    have hu := lUnbend_mem_iBlock hx
    have hv := lUnbend_mem_iBlock hy
    have hseg := iBlock_lineMap_mem (lUnbend x) (lUnbend y) hu hv t ht
    have hd := lineMap_endpoint_dist_le (lUnbend x) (lUnbend y) t ht
    have hi := lUnbend_dist_le hx hy
    have hl := lBend_dist_le hseg hu
    have hr := lBend_dist_le hseg hv
    rw [lBend_lUnbend hx] at hl
    rw [lBend_lUnbend hy] at hr
    exact ⟨lBend_mem_lBlock hseg,
      by nlinarith only [hl,hd.1,hi,dist_nonneg (x:=x) (y:=y)],
      by nlinarith only [hr,hd.2,hi,dist_nonneg (x:=x) (y:=y)]⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iBlock_lineMap_mem
#print axioms RicciVerification.Grushin.Wu.lineMap_endpoint_dist_le
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParentPath
#print axioms RicciVerification.Grushin.Wu.continuous_roundPrototypeParentPath
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParentPath_endpoints
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParentPath_mem_and_bounds
