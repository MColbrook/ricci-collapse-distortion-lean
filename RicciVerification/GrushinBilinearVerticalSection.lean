module

public import RicciVerification.GrushinBilinearVerticalHeight
public import RicciVerification.GrushinBilinearBandRadius

/-! Exact ORIGINAL reference-bend sections when Y is physical vertical.
Under the stated complete-height margins the section is a literal closed
rectangle in its two remaining coordinates. The existence of every source
height and transverse preimage is paid by IVT. This is a reference model;
actual signed physical child/interface identification remains separate. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def referenceVerticalYSection (r μ level : ℝ) : Set (ℝ×ℝ) :=
    {q | ∃u a t : ℝ,|u|≤r ∧ |a|≤r ∧ t∈Icc (0 : ℝ) 7 ∧
      verticalMixedHeight μ a t=level ∧ q=(u,bendZ a t)}

 theorem referenceVerticalYSection_eq_rectangle {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0≤μ)
    (hlow : μ*r≤level) (hhigh : level≤7+μ*(7/2)) :
    referenceVerticalYSection r μ level=
      Icc (-r) r ×ˢ Icc (verticalSectionCoordinate μ r level) (verticalSectionCoordinate μ (-r) level) := by
  ext q
  constructor
  · rintro ⟨u,a,t,hu,ha,ht,he,rfl⟩
    have hb := abs_le.mp ha
    have haH : a≤7/2 := by linarith
    have hma : μ*a≤level := (mul_le_mul_of_nonneg_left hb.2 hμ).trans hlow
    have hz := bendZ_of_verticalMixedHeight hμ haH he
    refine ⟨abs_le.mp hu,?_⟩
    rw [hz]
    exact ⟨verticalSectionCoordinate_antitone hμ hb.2 (by linarith) hlow,
      verticalSectionCoordinate_antitone hμ hb.1 haH hma⟩
  · intro hq
    have hc : ContinuousOn (fun a : ℝ => verticalSectionCoordinate μ a level) (Icc (-r) r) :=
      (continuous_verticalSectionCoordinate μ level).continuousOn
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (show -r≤r by linarith) hc hq.2
    have hma : μ*a≤level := (mul_le_mul_of_nonneg_left ha.2 hμ).trans hlow
    obtain ⟨t,ht,hphi⟩ := verticalMixedHeight_exists hma hhigh
    refine ⟨q.1,a,t,abs_le.mpr hq.1,abs_le.mpr ha,ht,hphi,?_⟩
    apply Prod.ext
    · rfl
    · exact ((bendZ_of_verticalMixedHeight hμ (by linarith [ha.2] : a≤7/2) hphi).trans he).symm

 theorem referenceVerticalYSection_convex {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0≤μ)
    (hlow : μ*r≤level) (hhigh : level≤7+μ*(7/2)) :
    Convex ℝ (referenceVerticalYSection r μ level) := by
  rw [referenceVerticalYSection_eq_rectangle hr0 hr hμ hlow hhigh]
  exact (convex_Icc (-r) r).prod (convex_Icc _ _)

 theorem referenceVerticalYSection_star_center {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0≤μ)
    (hlow : μ*r≤level) (hhigh : level≤7+μ*(7/2)) :
    StarConvex ℝ (0,verticalSectionCoordinate μ 0 level) (referenceVerticalYSection r μ level) := by
  apply (referenceVerticalYSection_convex hr0 hr hμ hlow hhigh).starConvex
  rw [referenceVerticalYSection_eq_rectangle hr0 hr hμ hlow hhigh]
  have hl0 : 0≤level := (mul_nonneg hμ hr0).trans hlow
  exact ⟨⟨by linarith,hr0⟩,
    ⟨verticalSectionCoordinate_antitone hμ hr0 (by linarith) hlow,
     verticalSectionCoordinate_antitone hμ (by linarith : -r≤0) (by norm_num) (by simpa using hl0)⟩⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceVerticalYSection_eq_rectangle
#print axioms RicciVerification.Grushin.Wu.referenceVerticalYSection_convex
#print axioms RicciVerification.Grushin.Wu.referenceVerticalYSection_star_center
