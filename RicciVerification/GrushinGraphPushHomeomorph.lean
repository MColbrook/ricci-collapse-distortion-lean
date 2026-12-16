module

public import RicciVerification.GrushinGraphPushBounds
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! A genuine ambient homeomorphism from a height-dependent square push.
Global inverse continuity follows from the proved uniform metric lower
bound and plane-wise surjectivity. The literal parent boundary is fixed.
The map addresses the axis graph; it does not prescribe a transverse tube
or complementary-shell framing. Mathlib's canonical embedding/homeomorphism
construction is reused with attribution (Mathlib contributors, Apache-2.0). -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem graphPush_inverse_constant_pos {a : ℝ} (ha : a<1) (K : NNReal) :
    0<((1+6/(1-a))*(1+(K : ℝ))+1) := by
  have hpos : 0<1-a := sub_pos.mpr ha
  positivity

 theorem graphPush_antilipschitz {v : ℝ→CrossSpace} {K : NNReal} {a : ℝ}
    (hLip : LipschitzWith K v) (ha : a<1) (hg : ∀z,crossGauge (v z)≤3*a)
    (hn : ∀z,‖v z‖≤6) :
    AntilipschitzWith ⟨((1+6/(1-a))*(1+(K : ℝ))+1),
      (graphPush_inverse_constant_pos ha K).le⟩ (graphPush v) := by
  apply AntilipschitzWith.of_le_mul_dist
  exact graphPush_dist_lower hLip ha hg hn

 theorem graphPush_isHomeomorph {v : ℝ→CrossSpace} {K : NNReal} {a : ℝ}
    (hLip : LipschitzWith K v) (ha : a<1) (hg : ∀z,crossGauge (v z)≤3*a)
    (hn : ∀z,‖v z‖≤6) : IsHomeomorph (graphPush v) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(graphPush_antilipschitz hLip ha hg hn).isEmbedding (graphPush_lipschitz hLip hn).continuous,
      graphPush_surjective ha hg⟩

/-- The actual global ambient map, with no assumed inverse continuity. -/
def graphPushHomeomorph {v : ℝ→CrossSpace} {K : NNReal} {a : ℝ}
    (hLip : LipschitzWith K v) (ha : a<1) (hg : ∀z,crossGauge (v z)≤3*a)
    (hn : ∀z,‖v z‖≤6) : ThreeSpace≃ₜThreeSpace :=
  (graphPush_isHomeomorph hLip ha hg hn).homeomorph (graphPush v)

@[simp] theorem graphPushHomeomorph_apply {v : ℝ→CrossSpace} {K : NNReal} {a : ℝ}
    (hLip : LipschitzWith K v) (ha : a<1) (hg : ∀z,crossGauge (v z)≤3*a)
    (hn : ∀z,‖v z‖≤6) (q : ThreeSpace) :
    graphPushHomeomorph hLip ha hg hn q=graphPush v q := rfl

 theorem graphPush_fixed_square {v : ℝ→CrossSpace} {q : ThreeSpace}
    (hq : 3≤crossGauge (crossCoordinates q)) : graphPush v q=q := by
  have hm : 1≤squarePushGauge (crossCoordinates q) := by
    unfold squarePushGauge
    linarith
  unfold graphPush push pushWeight
  rw [max_eq_right (sub_nonpos.mpr hm),zero_smul,zero_add]
  exact joinCrossHeight_crossCoordinates q

 theorem graphPush_fixed_zero {v : ℝ→CrossSpace} {q : ThreeSpace}
    (hq : v (q 2)=0) : graphPush v q=q := by
  simp only [graphPush,hq,push,smul_zero,zero_add]
  exact joinCrossHeight_crossCoordinates q

/-- The whole open rectangular box is contained in the actual parent interior. -/
theorem iBlock_strict_coordinates_mem_interior {q : ThreeSpace}
    (h0 : |q 0|<3) (h1 : |q 1|<3) (h2 : 0<q 2) (h3 : q 2<7) :
    q∈interior iBlock := by
  let S : Set ThreeSpace := {q | q 0∈Ioo (-3 : ℝ) 3 ∧ q 1∈Ioo (-3 : ℝ) 3 ∧ q 2∈Ioo (0 : ℝ) 7}
  have hS : IsOpen S :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))
  have hsub : S⊆iBlock := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩
  exact (hS.subset_interior_iff.mpr hsub) ⟨abs_lt.mp h0,abs_lt.mp h1,h2,h3⟩

/-- Every point outside the parent interior is fixed, including all six faces. -/
theorem graphPush_fixed_outside {v : ℝ→CrossSpace}
    (h0 : ∀z : ℝ,z≤0 → v z=0) (h7 : ∀z : ℝ,7≤z → v z=0)
    (q : ThreeSpace) (hq : q∉interior iBlock) : graphPush v q=q := by
  by_cases hz0 : q 2≤0
  · exact graphPush_fixed_zero (h0 _ hz0)
  by_cases hz7 : 7≤q 2
  · exact graphPush_fixed_zero (h7 _ hz7)
  by_cases hg : 3≤crossGauge (crossCoordinates q)
  · exact graphPush_fixed_square hg
  exfalso
  apply hq
  have hg' : max |q 0| |q 1|<3 := lt_of_not_ge hg
  exact iBlock_strict_coordinates_mem_interior (lt_of_le_of_lt (le_max_left _ _) hg')
    (lt_of_le_of_lt (le_max_right _ _) hg') (lt_of_not_ge hz0) (lt_of_not_ge hz7)

 theorem graphPushHomeomorph_image_parent {v : ℝ→CrossSpace} {K : NNReal} {a : ℝ}
    (hLip : LipschitzWith K v) (ha : a<1) (hg : ∀z,crossGauge (v z)≤3*a)
    (hn : ∀z,‖v z‖≤6) (h0 : ∀z : ℝ,z≤0 → v z=0) (h7 : ∀z : ℝ,7≤z → v z=0) :
    graphPushHomeomorph hLip ha hg hn '' iBlock=iBlock := by
  let H := graphPushHomeomorph hLip ha hg hn
  have hfix : ∀q∉iBlock,H q=q := fun q hq =>
    graphPush_fixed_outside h0 h7 q (fun hi => hq (interior_subset hi))
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hn'
    have he : H (H x)=H x := hfix (H x) hn'
    have he' : H x=x := H.injective he
    exact hn' (he'.symm ▸ hx)
  · intro hy
    obtain ⟨x,hx⟩ := H.surjective y
    refine ⟨x,?_,hx⟩
    by_contra hn'
    have he := hfix x hn'
    have hxy : x=y := he.symm.trans hx
    exact hn' (hxy.symm ▸ hy)

 theorem graphPush_vertical_axis (v : ℝ→CrossSpace) (z : ℝ) :
    graphPush v (joinCrossHeight 0 z)=joinCrossHeight (v z) z := by
  have h0 : push squarePushGauge (v z) (0 : CrossSpace)=v z := by
    rw [push,pushWeight,squarePushGauge_zero]
    simp
  change joinCrossHeight (push squarePushGauge (v z) (crossCoordinates (joinCrossHeight 0 z))) z=_
  rw [crossCoordinates_joinCrossHeight,h0]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.graphPush_inverse_constant_pos
#print axioms RicciVerification.Grushin.Wu.graphPush_antilipschitz
#print axioms RicciVerification.Grushin.Wu.graphPush_isHomeomorph
#print axioms RicciVerification.Grushin.Wu.graphPushHomeomorph
#print axioms RicciVerification.Grushin.Wu.graphPushHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.graphPush_fixed_square
#print axioms RicciVerification.Grushin.Wu.graphPush_fixed_zero
#print axioms RicciVerification.Grushin.Wu.iBlock_strict_coordinates_mem_interior
#print axioms RicciVerification.Grushin.Wu.graphPush_fixed_outside
#print axioms RicciVerification.Grushin.Wu.graphPushHomeomorph_image_parent
#print axioms RicciVerification.Grushin.Wu.graphPush_vertical_axis
