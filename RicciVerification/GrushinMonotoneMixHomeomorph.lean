module

public import RicciVerification.GrushinMonotoneMixBounds
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.Order.IntermediateValue

/-! A genuine ambient homeomorphism for every nondegenerate convex height
mixture with a directed-compatible scalar, fixed on the parent exterior.
Surjectivity is proved by the real intermediate value theorem on each
physical vertical segment. Inverse continuity follows from the actual
metric lower bound. Mathlib's canonical IVT and embedding/homeomorphism
construction are reused (Mathlib contributors, Apache-2.0).
All generic data hypotheses remain explicit in this module. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu

 theorem not_interior_iBlock_of_height_le_zero {q : ThreeSpace} (hz : q 2≤0) :
    q∉interior iBlock := by
  intro hi
  have hh := interior_mono (show iBlock⊆(fun x : ThreeSpace => x 2) ⁻¹' Ici 0 from
    fun _ hx => hx.2.2.1) hi
  have ho := (PiLp.isOpenMap_apply 2 (fun _ : Fin 3 => ℝ) 2).interior_preimage_subset_preimage_interior hh
  change q 2∈interior (Ici (0 : ℝ)) at ho
  rw [interior_Ici] at ho
  exact (not_lt_of_ge hz) ho

 theorem not_interior_iBlock_of_height_ge_seven {q : ThreeSpace} (hz : 7≤q 2) :
    q∉interior iBlock := by
  intro hi
  have hh := interior_mono (show iBlock⊆(fun x : ThreeSpace => x 2) ⁻¹' Iic 7 from
    fun _ hx => hx.2.2.2) hi
  have ho := (PiLp.isOpenMap_apply 2 (fun _ : Fin 3 => ℝ) 2).interior_preimage_subset_preimage_interior hh
  change q 2∈interior (Iic (7 : ℝ)) at ho
  rw [interior_Iic] at ho
  exact (not_lt_of_ge hz) ho

 theorem monotoneVerticalMix_fixed {h : ThreeSpace→ℝ} {δ : ℝ}
    (hfix : ∀q∉interior iBlock,h q=q 2) {q : ThreeSpace} (hq : q∉interior iBlock) :
    monotoneVerticalMix h δ q=q := by
  unfold monotoneVerticalMix
  rw [hfix q hq,show (1-δ)*q 2+δ*q 2=q 2 by ring]
  exact joinCrossHeight_crossCoordinates q

 theorem monotoneVerticalMix_strict_vertical {h : ThreeSpace→ℝ} {K : NNReal} {δ : ℝ}
    (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hδ0 : 0≤δ) (hδ1 : δ<1) {x y : ThreeSpace}
    (hxy : crossCoordinates x=crossCoordinates y) (hz : x 2<y 2) :
    monotoneVerticalMix h δ x 2<monotoneVerticalMix h δ y 2 := by
  have hd := hDir x y
  rw [directedHeightCost_zero_below hxy hz.le,mul_zero] at hd
  have hm := mul_le_mul_of_nonneg_left hd hδ0
  have hs := mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hz)
  simp only [monotoneVerticalMix_height]
  nlinarith

 theorem monotoneVerticalMix_surjective {h : ThreeSpace→ℝ} {L : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hfix : ∀q∉interior iBlock,h q=q 2)
    (hδ0 : 0≤δ) (hδ1 : δ≤1) : Function.Surjective (monotoneVerticalMix h δ) := by
  intro y
  by_cases hy0 : y 2≤0
  · exact ⟨y,monotoneVerticalMix_fixed hfix (not_interior_iBlock_of_height_le_zero hy0)⟩
  by_cases hy7 : 7≤y 2
  · exact ⟨y,monotoneVerticalMix_fixed hfix (not_interior_iBlock_of_height_ge_seven hy7)⟩
  let u := crossCoordinates y
  let F : ℝ→ℝ := fun t => monotoneVerticalMix h δ (joinCrossHeight u t) 2
  have hj : LipschitzWith 1 (fun t : ℝ => joinCrossHeight u t) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (joinCrossHeight u a) (joinCrossHeight u b)≤(1 : ℝ)*dist a b
    rw [dist_joinCrossHeight_same_cross,Real.dist_eq,one_mul]
  have hF : Continuous F :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      ((monotoneVerticalMix_lipschitz hLip hδ0 hδ1).continuous.comp hj.continuous)
  have hF0 : F 0=0 := by
    change monotoneVerticalMix h δ (joinCrossHeight u 0) 2=0
    rw [monotoneVerticalMix_fixed hfix (not_interior_iBlock_of_height_le_zero (by exact le_rfl))]
    rfl
  have hF7 : F 7=7 := by
    change monotoneVerticalMix h δ (joinCrossHeight u 7) 2=7
    rw [monotoneVerticalMix_fixed hfix (not_interior_iBlock_of_height_ge_seven (by exact le_rfl))]
    rfl
  have hy : y 2∈Icc (F 0) (F 7) := by
    rw [hF0,hF7]
    exact ⟨(lt_of_not_ge hy0).le,(lt_of_not_ge hy7).le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ)≤7) hF.continuousOn hy
  refine ⟨joinCrossHeight u t,?_⟩
  change joinCrossHeight (crossCoordinates (joinCrossHeight u t)) (F t)=y
  rw [crossCoordinates_joinCrossHeight,he]
  exact joinCrossHeight_crossCoordinates y

 theorem monotoneVerticalMix_antilipschitz {h : ThreeSpace→ℝ} {K : NNReal} {δ : ℝ}
    (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hδ0 : 0≤δ) (hδ1 : δ<1) :
    AntilipschitzWith ⟨1+(1+δ*(K : ℝ))/(1-δ),
      (monotoneVerticalMix_inverse_constant_pos (K:=K) hδ0 hδ1).le⟩ (monotoneVerticalMix h δ) := by
  apply AntilipschitzWith.of_le_mul_dist
  exact monotoneVerticalMix_lower hDir hδ0 hδ1

 theorem monotoneVerticalMix_isHomeomorph {h : ThreeSpace→ℝ} {L K : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hfix : ∀q∉interior iBlock,h q=q 2) (hδ0 : 0≤δ) (hδ1 : δ<1) :
    IsHomeomorph (monotoneVerticalMix h δ) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(monotoneVerticalMix_antilipschitz hDir hδ0 hδ1).isEmbedding
      (monotoneVerticalMix_lipschitz hLip hδ0 hδ1.le).continuous,
      monotoneVerticalMix_surjective hLip hfix hδ0 hδ1.le⟩

def monotoneVerticalMixHomeomorph {h : ThreeSpace→ℝ} {L K : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hfix : ∀q∉interior iBlock,h q=q 2) (hδ0 : 0≤δ) (hδ1 : δ<1) : ThreeSpace≃ₜThreeSpace :=
  (monotoneVerticalMix_isHomeomorph hLip hDir hfix hδ0 hδ1).homeomorph (monotoneVerticalMix h δ)

@[simp] theorem monotoneVerticalMixHomeomorph_apply {h : ThreeSpace→ℝ} {L K : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hfix : ∀q∉interior iBlock,h q=q 2) (hδ0 : 0≤δ) (hδ1 : δ<1) (q : ThreeSpace) :
    monotoneVerticalMixHomeomorph hLip hDir hfix hδ0 hδ1 q=monotoneVerticalMix h δ q := rfl

 theorem monotoneVerticalMixHomeomorph_image_parent {h : ThreeSpace→ℝ} {L K : NNReal} {δ : ℝ}
    (hLip : LipschitzWith L h) (hDir : ∀x y,h x-h y≤(K : ℝ)*directedHeightCost x y)
    (hfix : ∀q∉interior iBlock,h q=q 2) (hδ0 : 0≤δ) (hδ1 : δ<1) :
    monotoneVerticalMixHomeomorph hLip hDir hfix hδ0 hδ1 '' iBlock=iBlock := by
  let H := monotoneVerticalMixHomeomorph hLip hDir hfix hδ0 hδ1
  have hf : ∀q∉iBlock,H q=q := fun q hq =>
    monotoneVerticalMix_fixed hfix (fun hi => hq (interior_subset hi))
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hn
    have he : H (H x)=H x := hf (H x) hn
    have he' : H x=x := H.injective he
    exact hn (he'.symm ▸ hx)
  · intro hy
    obtain ⟨x,hx⟩ := H.surjective y
    refine ⟨x,?_,hx⟩
    by_contra hn
    have he := hf x hn
    have hxy : x=y := he.symm.trans hx
    exact hn (hxy.symm ▸ hy)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.not_interior_iBlock_of_height_le_zero
#print axioms RicciVerification.Grushin.Wu.not_interior_iBlock_of_height_ge_seven
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_fixed
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_strict_vertical
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_surjective
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_antilipschitz
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMix_isHomeomorph
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMixHomeomorph
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMixHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.monotoneVerticalMixHomeomorph_image_parent
