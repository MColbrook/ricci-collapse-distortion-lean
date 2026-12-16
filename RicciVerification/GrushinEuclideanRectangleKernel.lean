module

public import RicciVerification.GrushinBilinearBandRadius
public import Mathlib.Analysis.Convex.Star

/-! True Euclidean rectangles, their convexity, EVERY-center kernel
balls and outer radii. Product max norms are not used as Euclidean norms.
Canonical StarConvexity and PiL2 coordinate bounds: Mathlib, Apache2. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def referenceSectionRectangle (r s level : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | |p 0|≤r ∧ |p 1-level|≤s}

 theorem referenceSectionRectangle_convex (r s level : ℝ) : Convex ℝ (referenceSectionRectangle r s level) := by
  intro x hx y hy a b ha hb hab
  have hbound {u v R : ℝ} (hu : |u|≤R) (hv : |v|≤R) : |a*u+b*v|≤R := by
    calc
      _ ≤ |a*u|+|b*v| := abs_add_le _ _
      _ = a*|u|+b*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*R+b*R := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = R := by rw [←add_mul,hab,one_mul]
  change |a*x 0+b*y 0|≤r ∧ |a*x 1+b*y 1-level|≤s
  refine ⟨hbound hx.1 hy.1,?_⟩
  rw [show a*x 1+b*y 1-level=a*(x 1-level)+b*(y 1-level) by rw [show b=1-a by linarith only [hab]];ring]
  exact hbound hx.2 hy.2

 theorem referenceSectionRectangle_kernel {r s level ρ : ℝ} (hρr : ρ≤r) (hρs : ρ≤s)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : dist c (referenceBendPlane (0,level))≤ρ) :
    c∈referenceSectionRectangle r s level ∧ StarConvex ℝ c (referenceSectionRectangle r s level) := by
  have h0 := PiLp.norm_apply_le (c-referenceBendPlane (0,level)) (0 : Fin 2)
  have h1 := PiLp.norm_apply_le (c-referenceBendPlane (0,level)) (1 : Fin 2)
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h0 h1
  change |c 0-(0 : ℝ)|≤dist c (referenceBendPlane (0,level)) at h0
  change |c 1-level|≤dist c (referenceBendPlane (0,level)) at h1
  have hm : c∈referenceSectionRectangle r s level :=
    ⟨by simpa only [sub_zero] using (h0.trans hc).trans hρr,(h1.trans hc).trans hρs⟩
  exact ⟨hm,(referenceSectionRectangle_convex r s level).starConvex hm⟩

 theorem referenceSectionRectangle_outer {r s level : ℝ} (hr : 0≤r) (hs : s≤r)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c∈referenceSectionRectangle r s level) :
    dist c (referenceBendPlane (0,level))≤2*r := by
  have h0 := (sq_le_sq₀ (abs_nonneg _) hr).mpr hc.1
  have h1 := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hc.2.trans hs)
  rw [sq_abs] at h0 h1
  have he : referenceBendPlane (c 0,c 1)=c := by ext d;fin_cases d <;> rfl
  have hd := referenceBendPlane_dist_sq (c 0,c 1) (0,level)
  rw [he] at hd
  dsimp only [Prod.fst,Prod.snd] at hd
  apply (sq_le_sq₀ dist_nonneg (show 0≤2*r by positivity)).mp
  nlinarith only [h0,h1,hd,sq_nonneg r]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceSectionRectangle_convex
#print axioms RicciVerification.Grushin.Wu.referenceSectionRectangle_kernel
#print axioms RicciVerification.Grushin.Wu.referenceSectionRectangle_outer
