module

public import RicciVerification.Heisenberg
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An explicit two-leg H3 endpoint chart for the actual source law.
The marked first-leg y coordinate gives an inverse on the nonzero total
y-displacement patch. These are algebraic inverse identities; continuity,
Jacobian/Fubini null transfer and classification are separate obligations.
This implements an explicitly identified unexecuted mathematical_review
AI draft, whose author is excluded from independent body-review counts.
Pinned Mathlib finite sums, division, ring and linear arithmetic proofs
retain their original author and Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RicciVerification.H3TwoLeg
noncomputable section

abbrev Horizontal := ℝ × ℝ
abbrev Legs := Horizontal × Horizontal
abbrev MarkedEndpoint := HeisenbergPoint 1 × ℝ

def horizontalExp (v : Horizontal) : HeisenbergPoint 1 :=
  ⟨fun _ => v.1,fun _ => v.2,v.1*v.2/2⟩

def doubledSymmetric (g : HeisenbergPoint 1) : ℝ := 2*g.z-g.x 0*g.y 0

def endpoint (p : HeisenbergPoint 1) (v w : Horizontal) : HeisenbergPoint 1 :=
  heisenbergMul (heisenbergMul p (horizontalExp v)) (horizontalExp w)

def augmented (p : HeisenbergPoint 1) (vw : Legs) : MarkedEndpoint :=
  (endpoint p vw.1 vw.2,vw.1.2)

def recoverFirst (p g : HeisenbergPoint 1) (b : ℝ) : ℝ :=
  (doubledSymmetric g-doubledSymmetric p-
    (p.x 0*(g.y 0-p.y 0)-p.y 0*(g.x 0-p.x 0))+b*(g.x 0-p.x 0))/(g.y 0-p.y 0)

def inverse (p : HeisenbergPoint 1) (gb : MarkedEndpoint) : Legs :=
  let g := gb.1
  let b := gb.2
  let sx := g.x 0-p.x 0
  let sy := g.y 0-p.y 0
  let a := recoverFirst p g b
  ((a,b),(sx-a,sy-b))

theorem endpoint_x_sub (p : HeisenbergPoint 1) (v w : Horizontal) :
    (endpoint p v w).x 0-p.x 0=v.1+w.1 := by
  simp only [endpoint,heisenbergMul,horizontalExp]
  ring

theorem endpoint_y_sub (p : HeisenbergPoint 1) (v w : Horizontal) :
    (endpoint p v w).y 0-p.y 0=v.2+w.2 := by
  simp only [endpoint,heisenbergMul,horizontalExp]
  ring

theorem endpoint_doubledSymmetric (p : HeisenbergPoint 1) (v w : Horizontal) :
    doubledSymmetric (endpoint p v w)=doubledSymmetric p+
      p.x 0*(v.2+w.2)-p.y 0*(v.1+w.1)+v.1*w.2-v.2*w.1 := by
  simp only [doubledSymmetric,endpoint,heisenbergMul,horizontalExp,Fin.sum_univ_one]
  ring

theorem recoverFirst_endpoint (p : HeisenbergPoint 1) (v w : Horizontal)
    (h : v.2+w.2≠0) : recoverFirst p (endpoint p v w) v.2=v.1 := by
  simp only [recoverFirst,endpoint_doubledSymmetric,endpoint_x_sub,endpoint_y_sub]
  apply (div_eq_iff h).2
  ring

theorem inverse_augmented (p : HeisenbergPoint 1) (vw : Legs)
    (h : vw.1.2+vw.2.2≠0) : inverse p (augmented p vw)=vw := by
  rcases vw with ⟨v,w⟩
  change ((recoverFirst p (endpoint p v w) v.2,v.2),
    ((endpoint p v w).x 0-p.x 0-recoverFirst p (endpoint p v w) v.2,
      (endpoint p v w).y 0-p.y 0-v.2))=(v,w)
  simp only [recoverFirst_endpoint p v w h,endpoint_x_sub,endpoint_y_sub]
  apply Prod.ext
  · exact Prod.ext rfl rfl
  · apply Prod.ext <;> dsimp only <;> ring

theorem augmented_inverse (p : HeisenbergPoint 1) (gb : MarkedEndpoint)
    (h : gb.1.y 0-p.y 0≠0) : augmented p (inverse p gb)=gb := by
  rcases gb with ⟨g,b⟩
  let sx := g.x 0-p.x 0
  let sy := g.y 0-p.y 0
  let a := recoverFirst p g b
  have ha : a*sy=doubledSymmetric g-doubledSymmetric p-
      (p.x 0*sy-p.y 0*sx)+b*sx := by
    dsimp only [a,sx,sy,recoverFirst]
    exact div_mul_cancel₀ _ h
  have hx : (endpoint p (a,b) (sx-a,sy-b)).x 0=g.x 0 := by
    dsimp [endpoint,heisenbergMul,horizontalExp,sx]
    ring
  have hy : (endpoint p (a,b) (sx-a,sy-b)).y 0=g.y 0 := by
    dsimp [endpoint,heisenbergMul,horizontalExp,sy]
    ring
  have hD : doubledSymmetric (endpoint p (a,b) (sx-a,sy-b))=doubledSymmetric g := by
    rw [endpoint_doubledSymmetric]
    dsimp only
    calc
      _ = doubledSymmetric p+p.x 0*sy-p.y 0*sx+a*sy-b*sx := by ring
      _ = doubledSymmetric g := by rw [ha];ring
  have hz : (endpoint p (a,b) (sx-a,sy-b)).z=g.z := by
    unfold doubledSymmetric at hD
    rw [hx,hy] at hD
    linarith only [hD]
  have hpoint : endpoint p (a,b) (sx-a,sy-b)=g := by
    apply HeisenbergPoint.ext
    · funext i
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi] using hx
    · funext i
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi] using hy
    · exact hz
  change (endpoint p (a,b) (sx-a,sy-b),b)=(g,b)
  exact Prod.ext hpoint rfl

theorem augmented_patch_iff (p : HeisenbergPoint 1) (vw : Legs) :
    ((augmented p vw).1.y 0-p.y 0≠0) ↔ vw.1.2+vw.2.2≠0 := by
  change ((endpoint p vw.1 vw.2).y 0-p.y 0≠0) ↔ vw.1.2+vw.2.2≠0
  rw [endpoint_y_sub]

theorem inverse_patch_iff (p : HeisenbergPoint 1) (gb : MarkedEndpoint) :
    ((inverse p gb).1.2+(inverse p gb).2.2≠0) ↔ gb.1.y 0-p.y 0≠0 := by
  have he : (inverse p gb).1.2+(inverse p gb).2.2=gb.1.y 0-p.y 0 := by
    dsimp only [inverse]
    ring
  rw [he]

end
end RicciVerification.H3TwoLeg

#print axioms RicciVerification.H3TwoLeg.Horizontal
#print axioms RicciVerification.H3TwoLeg.Legs
#print axioms RicciVerification.H3TwoLeg.MarkedEndpoint
#print axioms RicciVerification.H3TwoLeg.horizontalExp
#print axioms RicciVerification.H3TwoLeg.doubledSymmetric
#print axioms RicciVerification.H3TwoLeg.endpoint
#print axioms RicciVerification.H3TwoLeg.augmented
#print axioms RicciVerification.H3TwoLeg.recoverFirst
#print axioms RicciVerification.H3TwoLeg.inverse
#print axioms RicciVerification.H3TwoLeg.endpoint_x_sub
#print axioms RicciVerification.H3TwoLeg.endpoint_y_sub
#print axioms RicciVerification.H3TwoLeg.endpoint_doubledSymmetric
#print axioms RicciVerification.H3TwoLeg.recoverFirst_endpoint
#print axioms RicciVerification.H3TwoLeg.inverse_augmented
#print axioms RicciVerification.H3TwoLeg.augmented_inverse
#print axioms RicciVerification.H3TwoLeg.augmented_patch_iff
#print axioms RicciVerification.H3TwoLeg.inverse_patch_iff
