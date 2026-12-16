module

public import RicciVerification.GrushinCoreInverseBounds
public import TauCeti.Analysis.Convex.Lipschitz

/-! Absolute forward bounds for the actual finite Wu core homeomorphisms.
The canonical finite closed-cover Lipschitz theorem is used on the genuine
convex source cylinder. Together with the separate physical-box inverse
estimate this gives actual quantitative whole-core maps, not an extension. -/
@[expose] public section
noncomputable section
open Set
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem parameterCylinder_convex : Convex ℝ parameterCylinder := by
  intro x hx y hy a b ha hb hab
  have h0 := (convex_Icc (-3/7 : ℝ) (3/7)) hx.1 hy.1 ha hb hab
  have h1 := (convex_Icc (-3/7 : ℝ) (3/7)) hx.2.1 hy.2.1 ha hb hab
  have h2 := (convex_Icc (0 : ℝ) 49) hx.2.2 hy.2.2 ha hb hab
  exact ⟨h0,h1,h2⟩

namespace ClosedStripSystem
variable (s : ClosedStripSystem)

def gluedAmbient (q : UnitSpace) : UnitSpace := by
  classical
  exact if hq : q∈parameterCylinder then s.gluedMap ⟨q,hq⟩ else 0

theorem gluedAmbient_apply (q : UnitSpace) (hq : q∈parameterCylinder) :
    s.gluedAmbient q=s.gluedMap ⟨q,hq⟩ := by
  simp [gluedAmbient,hq]

/-- The actual closed finite glue has upper constant 8 on the complete cylinder. -/
theorem forward_global_bound
    (hbound : ∀j {q q' : UnitSpace},q∈parameterStrip j → q'∈parameterStrip j →
      dist (s.ambientMap j q) (s.ambientMap j q') ≤ 8*dist q q')
    (q q' : parameterCylinder) :
    dist (s.gluedHomeomorph q) (s.gluedHomeomorph q') ≤ 8*dist q q' := by
  have hf : LipschitzOnWith (8 : ℝ≥0) s.gluedAmbient parameterCylinder := by
    apply parameterCylinder_convex.lipschitzOnWith_of_finite_closed_cover parameterStrip
      parameterStrip_isClosed
    · exact parameterCylinder_cover.symm.subset
    · intro j
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [s.gluedAmbient_apply x hx.1,s.gluedAmbient_apply y hy.1,
        s.gluedMap_apply j _ hx.2,s.gluedMap_apply j _ hy.2]
      exact hbound j hx.2 hy.2
  have h := hf.dist_le_mul (q : UnitSpace) q.property (q' : UnitSpace) q'.property
  rw [s.gluedAmbient_apply _ q.property,s.gluedAmbient_apply _ q'.property] at h
  exact h

end ClosedStripSystem

theorem iCore_forward_bound (q q' : parameterCylinder) :
    dist (iClosedStripSystem.gluedHomeomorph q) (iClosedStripSystem.gluedHomeomorph q') ≤
      8*dist q q' := by
  exact iClosedStripSystem.forward_global_bound
    (fun j _ _ hq hq' => (iStripMap_dist_bounds j hq hq').1) q q'

theorem lCore_forward_bound (q q' : parameterCylinder) :
    dist (lClosedStripSystem.gluedHomeomorph q) (lClosedStripSystem.gluedHomeomorph q') ≤
      8*dist q q' := by
  exact lClosedStripSystem.forward_global_bound
    (fun j _ _ hq hq' => (lStripMap_dist_bounds j hq hq').1) q q'

theorem cylinderToBlock_dist_le (q q' : UnitSpace) :
    dist (cylinderToBlock q) (cylinderToBlock q') ≤ 7*dist q q' := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  simp only [dist_eq_norm,mul_pow,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [cylinderToBlock,stripPoint]
  nlinarith [sq_nonneg (q 0-q' 0),sq_nonneg (q 1-q' 1),sq_nonneg (q 2-q' 2)]

theorem blockToCylinder_dist_le (q q' : UnitSpace) :
    dist (blockToCylinder q) (blockToCylinder q') ≤ 7*dist q q' := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  simp only [dist_eq_norm,mul_pow,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [blockToCylinder,stripPoint]
  nlinarith [sq_nonneg (q 0-q' 0),sq_nonneg (q 1-q' 1),sq_nonneg (q 2-q' 2)]

/-- Genuine absolute bilateral bounds for the entire literal source cube/core map.
This constant bounds both directions; no common-scale distortion value is asserted. -/
theorem iThickCoreHomeomorph_bilipschitz (q q' : iBlock) :
    dist (iThickCoreHomeomorph q) (iThickCoreHomeomorph q') ≤ 8904*dist q q' ∧
      dist q q' ≤ 8904*dist (iThickCoreHomeomorph q) (iThickCoreHomeomorph q') := by
  let x := cylinderBlockHomeomorph.symm q
  let y := cylinderBlockHomeomorph.symm q'
  have hf := iCore_forward_bound x y
  have hxy : dist x y ≤ 7*dist q q' := blockToCylinder_dist_le q q'
  have hi := iCore_inverse_bound (iClosedStripSystem.gluedHomeomorph x)
    (iClosedStripSystem.gluedHomeomorph y)
  rw [iClosedStripSystem.gluedHomeomorph.symm_apply_apply,
    iClosedStripSystem.gluedHomeomorph.symm_apply_apply] at hi
  have hq : dist q q' ≤ 7*dist x y := by
    have h := cylinderToBlock_dist_le (x : UnitSpace) (y : UnitSpace)
    change dist (cylinderBlockHomeomorph x) (cylinderBlockHomeomorph y) ≤ 7*dist x y at h
    simpa only [x,y,cylinderBlockHomeomorph.apply_symm_apply] using h
  change dist (iClosedStripSystem.gluedHomeomorph x) (iClosedStripSystem.gluedHomeomorph y) ≤
      8904*dist q q' ∧ dist q q' ≤
      8904*dist (iClosedStripSystem.gluedHomeomorph x) (iClosedStripSystem.gluedHomeomorph y)
  constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q')]

/-- Genuine absolute bilateral bounds for the entire literal source cube/core map.
This constant bounds both directions; no common-scale distortion value is asserted. -/
theorem lThickCoreHomeomorph_bilipschitz (q q' : iBlock) :
    dist (lThickCoreHomeomorph q) (lThickCoreHomeomorph q') ≤ 8904*dist q q' ∧
      dist q q' ≤ 8904*dist (lThickCoreHomeomorph q) (lThickCoreHomeomorph q') := by
  let x := cylinderBlockHomeomorph.symm q
  let y := cylinderBlockHomeomorph.symm q'
  have hf := lCore_forward_bound x y
  have hxy : dist x y ≤ 7*dist q q' := blockToCylinder_dist_le q q'
  have hi := lCore_inverse_bound (lClosedStripSystem.gluedHomeomorph x)
    (lClosedStripSystem.gluedHomeomorph y)
  rw [lClosedStripSystem.gluedHomeomorph.symm_apply_apply,
    lClosedStripSystem.gluedHomeomorph.symm_apply_apply] at hi
  have hq : dist q q' ≤ 7*dist x y := by
    have h := cylinderToBlock_dist_le (x : UnitSpace) (y : UnitSpace)
    change dist (cylinderBlockHomeomorph x) (cylinderBlockHomeomorph y) ≤ 7*dist x y at h
    simpa only [x,y,cylinderBlockHomeomorph.apply_symm_apply] using h
  change dist (lClosedStripSystem.gluedHomeomorph x) (lClosedStripSystem.gluedHomeomorph y) ≤
      8904*dist q q' ∧ dist q q' ≤
      8904*dist (lClosedStripSystem.gluedHomeomorph x) (lClosedStripSystem.gluedHomeomorph y)
  constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q')]

end RicciVerification.Grushin.Wu
end
