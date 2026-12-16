module

public import Mathlib.Order.Monotone.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Glue quantitative secants across two closed interfaces, using the
canonical Mathlib monotone-union proofs (Yury Kudryashov and Sebastien
Gouezel, 2022, Apache2). No continuity or differentiability is assumed. -/
@[expose] public section
set_option autoImplicit false
namespace RicciVerification.Grushin.Wu
open Set

 theorem threeRegion_secant {Z : Type*} [LinearOrder Z]
    (a b : Z) (hab : a≤b) (f φ : Z→ℝ) (c : ℝ)
    (hlow : ∀x y,x≤y→y≤a→c*(φ y-φ x)≤f y-f x)
    (hmiddle : ∀x y,x≤y→a≤x→y≤b→c*(φ y-φ x)≤f y-f x)
    (hhigh : ∀x y,x≤y→b≤x→c*(φ y-φ x)≤f y-f x) :
    ∀x y,x≤y→c*(φ y-φ x)≤f y-f x := by
  let F : Z→ℝ := fun z => f z-c*φ z
  have hl : MonotoneOn F (Iic a) := by
    intro x hx y hy hxy
    have h := hlow x y hxy hy
    change f x-c*φ x≤f y-c*φ y
    linarith only [h]
  have hm : MonotoneOn F (Icc a b) := by
    intro x hx y hy hxy
    have h := hmiddle x y hxy hx.1 hy.2
    change f x-c*φ x≤f y-c*φ y
    linarith only [h]
  have hh : MonotoneOn F (Ici b) := by
    intro x hx y hy hxy
    have h := hhigh x y hxy hx
    change f x-c*φ x≤f y-c*φ y
    linarith only [h]
  have hright : MonotoneOn F (Ici a) := by
    rw [←Icc_union_Ici_eq_Ici hab]
    exact hm.union_right hh ⟨⟨hab,le_refl b⟩,fun x hx => hx.2⟩ isLeast_Ici
  have hfull : Monotone F := hl.Iic_union_Ici hright
  intro x y hxy
  have h := hfull hxy
  change f x-c*φ x≤f y-c*φ y at h
  linarith only [h]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.threeRegion_secant
