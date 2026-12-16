module

public import RicciVerification.GrushinRadialNormalizationBounds
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Parameter-dependent inverse bounds for GENUINE homeomorphism families.
A proved same-parameter metric lower bound and forward height bound pay
both inverse terms. No inverse metric estimate is assumed separately,
and no joint continuity is inferred from individual continuity alone. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]

 theorem homeomorphFamily_inverse_joint (F : Z→(X≃ₜX)) {L D : ℝ} (hL : 0≤L)
    (hlower : ∀z x y,dist x y≤L*dist (F z x) (F z y))
    (hheight : ∀z w x,dist (F z x) (F w x)≤D*dist z w)
    (z w : Z) (x y : X) :
    dist ((F z).symm x) ((F w).symm y)≤L*dist x y+(L*D)*dist z w := by
  have h := hlower z ((F z).symm x) ((F w).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  have hh := hheight w z ((F w).symm y)
  rw [Homeomorph.apply_symm_apply,dist_comm w z] at hh
  have ht : dist x (F z ((F w).symm y))≤dist x y+D*dist z w :=
    (dist_triangle x y _).trans (add_le_add (le_refl _) hh)
  exact h.trans ((mul_le_mul_of_nonneg_left ht hL).trans_eq (by ring))

 theorem homeomorphFamily_inverse_joint_lipschitz (F : Z→(X≃ₜX)) {L C : NNReal}
    (hlower : ∀z x y,dist x y≤(L : ℝ)*dist (F z x) (F z y))
    (hjoint : LipschitzWith C (fun p : Z×X => F p.1 p.2)) :
    LipschitzWith (L+L*C) (fun p : Z×X => (F p.1).symm p.2) := by
  have hheight (z w : Z) (x : X) : dist (F z x) (F w x)≤(C : ℝ)*dist z w := by
    have h := hjoint.dist_le_mul (z,x) (w,x)
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using h
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := homeomorphFamily_inverse_joint F (show (0 : ℝ)≤L from L.coe_nonneg) hlower hheight p.1 q.1 p.2 q.2
  have hz : dist p.1 q.1≤dist p q := by change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_left _ _
  have hx : dist p.2 q.2≤dist p q := by change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_right _ _
  have h0 := mul_le_mul_of_nonneg_left hx (show (0 : ℝ)≤L from L.coe_nonneg)
  have h1 := mul_le_mul_of_nonneg_left hz (mul_nonneg (show (0 : ℝ)≤L from L.coe_nonneg) (show (0 : ℝ)≤C from C.coe_nonneg))
  exact h.trans ((add_le_add h0 h1).trans_eq (by simp only [NNReal.coe_add,NNReal.coe_mul];ring))

 theorem homeomorphFamily_inverse_joint_continuous (F : Z→(X≃ₜX)) {L C : NNReal}
    (hlower : ∀z x y,dist x y≤(L : ℝ)*dist (F z x) (F z y))
    (hjoint : LipschitzWith C (fun p : Z×X => F p.1 p.2)) :
    Continuous (fun p : Z×X => (F p.1).symm p.2) :=
    (homeomorphFamily_inverse_joint_lipschitz F hlower hjoint).continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.homeomorphFamily_inverse_joint
#print axioms RicciVerification.Grushin.Wu.homeomorphFamily_inverse_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.homeomorphFamily_inverse_joint_continuous
