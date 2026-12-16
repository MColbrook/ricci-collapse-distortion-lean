module

public import RicciVerification.GrushinBilinearVerticalKernel
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! The ORIGINAL vertical-Z reference sections are exact affine reflections
of the vertical-Y sections. Both source height and projected coordinate
are reflected, preserving the correct endpoint margins. Canonical affine
image StarConvexity is reused (Mathlib contributors, Apache-2.0).
Euclidean radii are genuine L2 radii after the explicit linear plane map.
No physical signed child/interface bridge or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def referenceVerticalReflection : (ℝ×ℝ)→ᵃ[ℝ](ℝ×ℝ) :=
    (AffineMap.id ℝ ℝ).prodMap ((AffineMap.const ℝ ℝ (7/2))-AffineMap.id ℝ ℝ)

 theorem referenceVerticalReflection_apply (q : ℝ×ℝ) :
    referenceVerticalReflection q=(q.1,7/2-q.2) := rfl

 theorem referenceVerticalReflection_involution (q : ℝ×ℝ) :
    referenceVerticalReflection (referenceVerticalReflection q)=q := by
  rw [referenceVerticalReflection_apply,referenceVerticalReflection_apply]
  apply Prod.ext <;> dsimp <;> ring

 theorem referenceBendPlane_dist_reflect (p q : ℝ×ℝ) :
    dist (referenceBendPlane (referenceVerticalReflection p)) (referenceBendPlane (referenceVerticalReflection q))=
      dist (referenceBendPlane p) (referenceBendPlane q) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [referenceBendPlane_dist_sq,referenceBendPlane_dist_sq,
    referenceVerticalReflection_apply,referenceVerticalReflection_apply]
  dsimp
  ring

 def referenceVerticalZSection (r μ level : ℝ) : Set (ℝ×ℝ) :=
    {q | ∃u a t : ℝ,|u|≤r ∧ |a|≤r ∧ t∈Icc (0 : ℝ) 7 ∧
      t+μ*bendZ a t=level ∧ q=(u,bendY a t)}

 def referenceVerticalZAxis (μ level : ℝ) : ℝ×ℝ :=
    referenceVerticalReflection (0,verticalSectionCoordinate μ 0 (7+μ*(7/2)-level))

 theorem referenceVerticalZSection_eq_image (r μ level : ℝ) :
    referenceVerticalReflection '' referenceVerticalYSection r μ (7+μ*(7/2)-level)=
      referenceVerticalZSection r μ level := by
  apply Set.Subset.antisymm
  · rintro q ⟨p,hp,rfl⟩
    obtain ⟨u,a,t,hu,ha,ht,he,rfl⟩ := hp
    refine ⟨u,a,7-t,hu,ha,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_,?_⟩
    · rw [(bend_reflection a t).2]
      unfold verticalMixedHeight at he
      nlinarith
    · rw [referenceVerticalReflection_apply,(bend_reflection a t).1]
  · rintro q ⟨u,a,t,hu,ha,ht,he,rfl⟩
    refine ⟨(u,bendZ a (7-t)),?_,?_⟩
    · refine ⟨u,a,7-t,hu,ha,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_,rfl⟩
      unfold verticalMixedHeight
      rw [(bend_reflection a t).1]
      nlinarith
    · rw [referenceVerticalReflection_apply,(bend_reflection a t).2]
      apply Prod.ext <;> dsimp <;> ring

 theorem referenceVerticalZSection_kernel_near_axis {r μ level : ℝ} {c : ℝ×ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1)
    (hlow : 0≤level) (hhigh : level≤7+μ*(7/2)-μ*r)
    (hc0 : |c.1-(referenceVerticalZAxis μ level).1|≤μ*r/100)
    (hc1 : |c.2-(referenceVerticalZAxis μ level).2|≤μ*r/100) :
    c∈referenceVerticalZSection r μ level ∧ StarConvex ℝ c (referenceVerticalZSection r μ level) := by
  let L : ℝ := 7+μ*(7/2)-level
  have hL0 : μ*r≤L := by dsimp [L];linarith
  have hL7 : L≤7+μ*(7/2) := by dsimp [L];linarith
  have hc0' : |(referenceVerticalReflection c).1-0|≤μ*r/100 := hc0
  have hc1' : |(referenceVerticalReflection c).2-verticalSectionCoordinate μ 0 L|≤μ*r/100 := by
    change |(7/2-c.2)-verticalSectionCoordinate μ 0 L|≤μ*r/100
    rw [show (7/2-c.2)-verticalSectionCoordinate μ 0 L=
      -(c.2-(7/2-verticalSectionCoordinate μ 0 L)) by ring,abs_neg]
    exact hc1
  have hK := referenceVerticalYSection_kernel_near_axis hr0 hr hμ hμ1 hL0 hL7 hc0' hc1'
  have hm : c∈referenceVerticalReflection '' referenceVerticalYSection r μ L :=
    ⟨referenceVerticalReflection c,hK.1,referenceVerticalReflection_involution c⟩
  have hs := StarConvex.affine_image referenceVerticalReflection hK.2
  rw [referenceVerticalReflection_involution] at hs
  change c∈referenceVerticalReflection '' referenceVerticalYSection r μ (7+μ*(7/2)-level) at hm
  change StarConvex ℝ c (referenceVerticalReflection '' referenceVerticalYSection r μ (7+μ*(7/2)-level)) at hs
  rw [referenceVerticalZSection_eq_image] at hm hs
  exact ⟨hm,hs⟩

 theorem referenceVerticalZSection_euclidean_kernel_ball {r μ level : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1)
    (hlow : 0≤level) (hhigh : level≤7+μ*(7/2)-μ*r)
    (hc : dist c (referenceBendPlane (referenceVerticalZAxis μ level))≤μ*r/100) :
    c∈referenceBendPlane '' referenceVerticalZSection r μ level ∧
      StarConvex ℝ c (referenceBendPlane '' referenceVerticalZSection r μ level) := by
  have h0 := PiLp.norm_apply_le (c-referenceBendPlane (referenceVerticalZAxis μ level)) (0 : Fin 2)
  have h1 := PiLp.norm_apply_le (c-referenceBendPlane (referenceVerticalZAxis μ level)) (1 : Fin 2)
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h0 h1
  have hc0 : |c 0-(referenceVerticalZAxis μ level).1|≤μ*r/100 := h0.trans hc
  have hc1 : |c 1-(referenceVerticalZAxis μ level).2|≤μ*r/100 := h1.trans hc
  have hK := referenceVerticalZSection_kernel_near_axis (c:=(c 0,c 1)) hr0 hr hμ hμ1 hlow hhigh hc0 hc1
  have he : referenceBendPlane (c 0,c 1)=c := by
    ext j
    fin_cases j <;> rfl
  refine ⟨⟨(c 0,c 1),hK.1,he⟩,?_⟩
  have hstar := hK.2.linear_image referenceBendPlane
  rw [he] at hstar
  exact hstar

 theorem referenceVerticalZSection_euclidean_outer_radius {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1)
    (hhigh : level≤7+μ*(7/2)-μ*r) {q : ℝ×ℝ} (hq : q∈referenceVerticalZSection r μ level) :
    dist (referenceBendPlane q) (referenceBendPlane (referenceVerticalZAxis μ level))≤3*r := by
  rw [←referenceVerticalZSection_eq_image] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  change dist (referenceBendPlane (referenceVerticalReflection p))
    (referenceBendPlane (referenceVerticalReflection (0,verticalSectionCoordinate μ 0 (7+μ*(7/2)-level))))≤3*r
  rw [referenceBendPlane_dist_reflect]
  exact referenceVerticalYSection_euclidean_outer_radius hr0 hr hμ.le hμ1 (by linarith) hp

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceVerticalReflection
#print axioms RicciVerification.Grushin.Wu.referenceVerticalReflection_apply
#print axioms RicciVerification.Grushin.Wu.referenceVerticalReflection_involution
#print axioms RicciVerification.Grushin.Wu.referenceBendPlane_dist_reflect
#print axioms RicciVerification.Grushin.Wu.referenceVerticalZSection_eq_image
#print axioms RicciVerification.Grushin.Wu.referenceVerticalZSection_kernel_near_axis
#print axioms RicciVerification.Grushin.Wu.referenceVerticalZSection_euclidean_kernel_ball
#print axioms RicciVerification.Grushin.Wu.referenceVerticalZSection_euclidean_outer_radius
