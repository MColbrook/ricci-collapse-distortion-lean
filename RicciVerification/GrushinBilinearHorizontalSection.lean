module

public import RicciVerification.GrushinBilinearBandRadius

/-! Exact fixed-height sections of the ORIGINAL reference bend when its
unchanged transverse coordinate is the physical vertical direction.
The mixed height equation is t+mu*u=lambda. Both signs of u describe the
same section because its full allowed interval is symmetric.
This reference-level model is proved by an exact existential elimination,
not identified with arbitrary physical child frames without a bridge.
No adjacent interface, moving radial family, framing or shell is asserted. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def referenceHorizontalSection (r μ level : ℝ) : Set (ℝ×ℝ) :=
  {q | ∃u a t : ℝ,|u|≤r ∧ |a|≤r ∧ t∈Icc (0 : ℝ) 7 ∧
    t+μ*u=level ∧ q=referenceBendPair (a,t)}

 theorem referenceHorizontalSection_eq_band {r μ level : ℝ} (hr : r≤3) (hμ : 0<μ) :
    referenceHorizontalSection r μ level=
      referenceBendBand r (max 0 (level-μ*r)) (min 7 (level+μ*r)) := by
  rw [referenceBendBand_eq_image hr (le_max_left _ _) (min_le_left _ _)]
  ext q
  constructor
  · rintro ⟨u,a,t,hu,ha,ht,he,rfl⟩
    have hb := abs_le.mp hu
    have hl := mul_le_mul_of_nonneg_left hb.1 hμ.le
    have hh := mul_le_mul_of_nonneg_left hb.2 hμ.le
    refine ⟨(a,t),⟨ha,?_,?_⟩,rfl⟩
    · exact max_le ht.1 (by linarith)
    · exact le_min ht.2 (by linarith)
  · rintro ⟨p,hp,rfl⟩
    have hl := (le_max_right _ _).trans hp.2.1
    have hh := hp.2.2.trans (min_le_right _ _)
    refine ⟨(level-p.2)/μ,p.1,p.2,?_,hp.1,
      ⟨(le_max_left _ _).trans hp.2.1,hp.2.2.trans (min_le_left _ _)⟩,?_,rfl⟩
    · rw [abs_div,abs_of_pos hμ]
      apply (div_le_iff₀ hμ).mpr
      apply abs_le.mpr
      constructor <;> linarith
    · field_simp [hμ.ne'] <;> ring

 theorem referenceHorizontalSection_star_center {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1) (hlevel0 : 0≤level) (hlevel7 : level≤7) :
    StarConvex ℝ (referenceAxisPoint level) (referenceHorizontalSection r μ level) := by
  rw [referenceHorizontalSection_eq_band hr hμ]
  apply referenceBendBand_star_center hr0 hr (mul_nonneg hμ.le hr0) _ hlevel0 hlevel7
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ1 hr0

/-- The nondegenerate local reference model has a TRUE Euclidean kernel
ball. Clipped endpoint sections are intentionally outside these hypotheses. -/
theorem referenceHorizontalSection_euclidean_kernel {r μ level : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hr0 : 0≤r) (hr : r≤3)
    (hμ : 0<μ) (hμ4 : μ≤1/4) (hlevel0 : μ*r≤level) (hlevel7 : level+μ*r≤7)
    (hc : dist c (referenceBendPlane (referenceAxisPoint level))≤μ*r/100) :
    c∈referenceBendPlane '' referenceHorizontalSection r μ level ∧
      StarConvex ℝ c (referenceBendPlane '' referenceHorizontalSection r μ level) := by
  rw [referenceHorizontalSection_eq_band hr hμ,
    max_eq_right (by linarith : 0≤level-μ*r),min_eq_right hlevel7]
  have hηr : μ*r≤r/4 := by
    have h := mul_le_mul_of_nonneg_right hμ4 hr0
    linarith
  exact referenceBendBand_euclidean_kernel_ball hr (mul_nonneg hμ.le hr0) hηr hlevel0 hlevel7 hc

 theorem referenceHorizontalSection_euclidean_outer {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1) (hlevel0 : 0≤level) (hlevel7 : level≤7)
    {q : ℝ×ℝ} (hq : q∈referenceHorizontalSection r μ level) :
    dist (referenceBendPlane q) (referenceBendPlane (referenceAxisPoint level))≤5*r := by
  rw [referenceHorizontalSection_eq_band hr hμ] at hq
  apply referenceBendBand_euclidean_outer_radius hr (mul_nonneg hμ.le hr0) _ hlevel0 hlevel7 hq
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ1 hr0

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceHorizontalSection_eq_band
#print axioms RicciVerification.Grushin.Wu.referenceHorizontalSection_star_center
#print axioms RicciVerification.Grushin.Wu.referenceHorizontalSection_euclidean_kernel
#print axioms RicciVerification.Grushin.Wu.referenceHorizontalSection_euclidean_outer
