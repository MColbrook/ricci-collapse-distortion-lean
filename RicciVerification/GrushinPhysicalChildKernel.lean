module

public import RicciVerification.GrushinPhysicalChildSections

/-! True Euclidean kernel balls and outer radii for the ACTUAL original
bent child sections, under each model's complete-height margins. The exact
physical-slice equalities and actual surjective scale1/7 affine maps are
used in both directions. The original source label width is reference r/7.
No union-of-adjacent-children or whole-moving-family kernel is asserted.
Affine-image StarConvexity reuses Mathlib, Apache2. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iChildPlaneAffine_kernel_ball (j : Fin 49) {S : Set CrossSpace} {p c : CrossSpace} {ρ : ℝ}
    (hK : ∀x : CrossSpace,dist x p≤ρ → x∈S ∧ StarConvex ℝ x S)
    (hc : dist c (iChildPlaneAffine j p)≤ρ/7) :
    c∈iChildPlaneAffine j '' S ∧ StarConvex ℝ c (iChildPlaneAffine j '' S) := by
  obtain ⟨x,hx⟩ := iChildPlaneAffine_surjective j c
  have hd : dist x p≤ρ := by
    rw [←hx,iChildPlaneAffine_dist] at hc
    linarith
  have h := hK x hd
  have hs := StarConvex.affine_image (iChildPlaneAffine j) h.2
  rw [hx] at hs
  exact ⟨⟨x,h.1,hx⟩,hs⟩

 theorem iChildPlaneAffine_outer_radius (j : Fin 49) {S : Set CrossSpace} {p c : CrossSpace} {R : ℝ}
    (hR : ∀x∈S,dist x p≤R) (hc : c∈iChildPlaneAffine j '' S) :
    dist c (iChildPlaneAffine j p)≤R/7 := by
  obtain ⟨x,hx,rfl⟩ := hc
  rw [iChildPlaneAffine_dist]
  exact div_le_div_of_nonneg_right (hR x hx) (by norm_num)

 theorem iDeformedChildSection_verticalY_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1) (z : ℝ)
    (hlow : (7/99)*r≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z≤7+(7/99)*(7/2))
    {c : CrossSpace} (hd : dist c (iChildPlaneAffine j (referenceBendPlane (0,verticalSectionCoordinate (7/99) 0 (iChildSectionLevel (99/100) j z))))≤r/9900) :
    c∈iDeformedChildSection j r z ∧ StarConvex ℝ c (iDeformedChildSection j r z) := by
  rw [iDeformedChildSection_verticalY hr j hj hc z]
  apply iChildPlaneAffine_kernel_ball j (ρ:=(7/99)*r/100)
  · intro x hx
    exact referenceVerticalYSection_euclidean_kernel_ball hr0 hr (by norm_num) (by norm_num) hlow hhigh hx
  · simpa only [show ((7/99 : ℝ)*r/100)/7=r/9900 by ring] using hd

 theorem iDeformedChildSection_verticalY_outer {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=1) (z : ℝ)
    (hlow : (7/99)*r≤ iChildSectionLevel (99/100) j z)
    {c : CrossSpace} (hd : c∈iDeformedChildSection j r z) :
    dist c (iChildPlaneAffine j (referenceBendPlane (0,verticalSectionCoordinate (7/99) 0 (iChildSectionLevel (99/100) j z))))≤3*r/7 := by
  rw [iDeformedChildSection_verticalY hr j hj hc z] at hd
  apply iChildPlaneAffine_outer_radius j (R:=3*r) (hc:=hd)
  rintro p ⟨q,hq,rfl⟩
  exact referenceVerticalYSection_euclidean_outer_radius hr0 hr (by norm_num) (by norm_num) hlow hq

 theorem iDeformedChildSection_verticalZ_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2) (z : ℝ)
    (hlow : 0≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z≤7+(7/99)*(7/2)-(7/99)*r)
    {c : CrossSpace} (hd : dist c (iChildPlaneAffine j (referenceBendPlane (referenceVerticalZAxis (7/99) (iChildSectionLevel (99/100) j z))))≤r/9900) :
    c∈iDeformedChildSection j r z ∧ StarConvex ℝ c (iDeformedChildSection j r z) := by
  rw [iDeformedChildSection_verticalZ hr j hj hc z]
  apply iChildPlaneAffine_kernel_ball j (ρ:=(7/99)*r/100)
  · intro x hx
    exact referenceVerticalZSection_euclidean_kernel_ball hr0 hr (by norm_num) (by norm_num) hlow hhigh hx
  · simpa only [show ((7/99 : ℝ)*r/100)/7=r/9900 by ring] using hd

 theorem iDeformedChildSection_verticalZ_outer {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=2) (z : ℝ)
    (hhigh : iChildSectionLevel (99/100) j z≤7+(7/99)*(7/2)-(7/99)*r)
    {c : CrossSpace} (hd : c∈iDeformedChildSection j r z) :
    dist c (iChildPlaneAffine j (referenceBendPlane (referenceVerticalZAxis (7/99) (iChildSectionLevel (99/100) j z))))≤3*r/7 := by
  rw [iDeformedChildSection_verticalZ hr j hj hc z] at hd
  apply iChildPlaneAffine_outer_radius j (R:=3*r) (hc:=hd)
  rintro p ⟨q,hq,rfl⟩
  exact referenceVerticalZSection_euclidean_outer_radius hr0 hr (by norm_num) (by norm_num) hhigh hq

 theorem iDeformedChildSection_verticalX_kernel {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=0) (z : ℝ)
    (hlow : (7/99)*r≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z+(7/99)*r≤7)
    {c : CrossSpace} (hd : dist c (iChildPlaneAffine j (referenceBendPlane (referenceAxisPoint (iChildSectionLevel (99/100) j z))))≤r/9900) :
    c∈iDeformedChildSection j r z ∧ StarConvex ℝ c (iDeformedChildSection j r z) := by
  rw [iDeformedChildSection_verticalX hr j hj hc z]
  apply iChildPlaneAffine_kernel_ball j (ρ:=(7/99)*r/100)
  · intro x hx
    exact referenceHorizontalSection_euclidean_kernel hr0 hr (by norm_num) (by norm_num) hlow hhigh hx
  · simpa only [show ((7/99 : ℝ)*r/100)/7=r/9900 by ring] using hd

 theorem iDeformedChildSection_verticalX_outer {r : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j) (hc : iPhysicalHeightCode j=0) (z : ℝ)
    (hlow : 0≤ iChildSectionLevel (99/100) j z)
    (hhigh : iChildSectionLevel (99/100) j z≤7)
    {c : CrossSpace} (hd : c∈iDeformedChildSection j r z) :
    dist c (iChildPlaneAffine j (referenceBendPlane (referenceAxisPoint (iChildSectionLevel (99/100) j z))))≤5*r/7 := by
  rw [iDeformedChildSection_verticalX hr j hj hc z] at hd
  apply iChildPlaneAffine_outer_radius j (R:=5*r) (hc:=hd)
  rintro p ⟨q,hq,rfl⟩
  exact referenceHorizontalSection_euclidean_outer hr0 hr (by norm_num) (by norm_num) hlow hhigh hq

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine_kernel_ball
#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine_outer_radius
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalY_kernel
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalY_outer
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalZ_kernel
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalZ_outer
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalX_kernel
#print axioms RicciVerification.Grushin.Wu.iDeformedChildSection_verticalX_outer
