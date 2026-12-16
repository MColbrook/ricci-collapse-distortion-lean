module

public import RicciVerification.GrushinRoundCapProjectionScaling

/-! Actual finite-leaf vertical-to-cap upper bounds use the genuine
FORWARD finite shell maps. One constant is chosen before both caps,
prototypes and points. Actual parent bounds also give an all-solid
Euclidean cap-distance bound28, independent of any metric embedding. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem roundPrototypeShell_forward_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q w : roundAnnulusCylinder),
      dist (roundPrototypeShell k q) (roundPrototypeShell k w)≤(C : ℝ)*dist (q : UnitSpace) (w : UnitSpace) := by
  obtain ⟨A,_hA,hfA,_hiA⟩ := iFiniteRoundShellHomeomorph_bilateral_lipschitz
  obtain ⟨B,_hB,hfB,_hiB⟩ := lFiniteRoundShellHomeomorph_bilateral_lipschitz
  let C : NNReal := max 2 (max A B)
  have hAC : A≤C := (le_max_left A B).trans (le_max_right 2 (max A B))
  have hBC : B≤C := (le_max_right A B).trans (le_max_right 2 (max A B))
  refine ⟨C,le_max_left _ _,?_⟩
  intro k q w
  cases k
  · exact (hfA.weaken hAC).dist_le_mul q w
  · exact (hfB.weaken hBC).dist_le_mul q w

 theorem roundSolidLimit_leaf_vertical_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖),
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q))≤(C : ℝ)*(q : UnitSpace) 2) ∧
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))≤(C : ℝ)*(1-(q : UnitSpace) 2)) := by
  obtain ⟨C,hC,hf⟩ := roundPrototypeShell_forward_uniform
  refine ⟨C,hC,?_⟩
  intro k q hr
  have hB : (1/49 : ℝ)≤‖crossCoordinates (roundSolidBottom q : UnitSpace)‖ := by rw [roundSolidBottom_cross];exact hr
  have hT : (1/49 : ℝ)≤‖crossCoordinates (roundSolidTop q : UnitSpace)‖ := by rw [roundSolidTop_cross];exact hr
  constructor
  · have h := hf k (roundSolidAsAnnulus q hr) (roundSolidAsAnnulus (roundSolidBottom q) hB)
    change dist (roundPrototypeShell k (roundSolidAsAnnulus q hr))
      (roundPrototypeShell k (roundSolidAsAnnulus (roundSolidBottom q) hB))≤
      (C : ℝ)*dist (q : UnitSpace) (roundSolidBottom q : UnitSpace) at h
    rwa [←roundSolidLimit_leaf k q hr,←roundSolidLimit_leaf k (roundSolidBottom q) hB,roundSolidBottom_distance] at h
  · have h := hf k (roundSolidAsAnnulus q hr) (roundSolidAsAnnulus (roundSolidTop q) hT)
    change dist (roundPrototypeShell k (roundSolidAsAnnulus q hr))
      (roundPrototypeShell k (roundSolidAsAnnulus (roundSolidTop q) hT))≤
      (C : ℝ)*dist (q : UnitSpace) (roundSolidTop q : UnitSpace) at h
    rwa [←roundSolidLimit_leaf k q hr,←roundSolidLimit_leaf k (roundSolidTop q) hT,roundSolidTop_distance] at h

 theorem roundSolidLimit_cap_distances_le (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q))≤28 ∧
      dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))≤28 := by
  have hq := roundPrototypeParent_norm (roundSolidLimit_mem k q)
  have hB := roundPrototypeParent_norm (roundSolidLimit_mem k (roundSolidBottom q))
  have hT := roundPrototypeParent_norm (roundSolidLimit_mem k (roundSolidTop q))
  have hb := dist_triangle (roundSolidLimit k q) 0 (roundSolidLimit k (roundSolidBottom q))
  have ht := dist_triangle (roundSolidLimit k q) 0 (roundSolidLimit k (roundSolidTop q))
  simp only [dist_zero_right,dist_zero_left] at hb ht
  constructor <;> linarith only [hq,hB,hT,hb,ht]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_forward_uniform
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_vertical_uniform
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_distances_le
