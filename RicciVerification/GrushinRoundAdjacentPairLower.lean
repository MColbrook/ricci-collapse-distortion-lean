module

public import RicciVerification.GrushinRoundAdjacentLowerAlgebra
public import RicciVerification.GrushinRoundAdjacentSourceMetric

/-! Actual inverse weighted pair control for arbitrary points in two
adjacent closed children. The original signed normal gap, actual endpoint
escape, actual image-to-cap control and the filled common face are all
instantiated. No general interior-pair bound is a premise. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_adjacent_pair_lower :
    ∃A : ℝ,1≤A ∧ ∀(k : Bool)(i : Fin 48)(q p : roundSolidCylinder),
      (dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace))^2≤
        A*roundSolidPairWeight (roundSolidSourceChild i.castSucc q) (roundSolidSourceChild i.succ p)*
          (dist (roundSolidLimit k (roundSolidSourceChild i.castSucc q))
            (roundSolidLimit k (roundSolidSourceChild i.succ p)))^2 := by
  obtain ⟨L,B,hL,hB,hEndpoint⟩ := roundSolidLimit_child_endpoint_bounds
  obtain ⟨K,hK,hCap⟩ := roundSolidLimit_child_cap_pair_bounds
  let A := 3*K*(2*B+1)+2*L
  have hprod : 3≤K*(2*B+1) := by
    have hp := mul_nonneg (by linarith only [hK] : 0≤K-1) (by linarith only [hB] : 0≤2*B+1)
    nlinarith only [hp,hB]
  refine ⟨A,by dsimp [A];nlinarith only [hprod,hL],?_⟩
  intro k i q p
  let a := roundSolidSourceChild i.castSucc q
  let b := roundSolidSourceChild i.succ p
  let v := roundSolidSourceChild i.castSucc (roundSolidTop q)
  let w := roundSolidSourceChild i.castSucc (roundSolidTop p)
  let n := curveExit (curveChildKind (roundPrototypeCurveKind k) i.castSucc)
    (roundSolidChildReference roundSolidLimit k i.castSucc q)/7
  let m := curveEntry (roundSolidChildReference roundSolidLimit k i.succ p)/7
  have hn : 0≤n := div_nonneg (roundSolidChildReference_exit_nonneg roundSolidLimit
    (fun z t => roundSolidLimit_mem z t) k i.castSucc q) (by norm_num)
  have hm : 0≤m := div_nonneg (roundSolidChildReference_entry_nonneg roundSolidLimit
    (fun z t => roundSolidLimit_mem z t) k i.succ p) (by norm_num)
  have hgap : n+m≤dist (roundSolidLimit k a) (roundSolidLimit k b) := by
    have h := roundSolidLimit_adjacent_normal_gap k i q p
    dsimp only [n,m,a,b]
    linarith only [h]
  have hleft := (hEndpoint k i.castSucc q).2.1
  have hright := (hEndpoint k i.succ p).1
  have hv := (hEndpoint k i.castSucc q).2.2.2
  have hw : (dist (roundSolidLimit k w) (roundSolidLimit k b))^2≤B*m^2 := by
    rw [dist_comm (roundSolidLimit k w) (roundSolidLimit k b)]
    simpa only [w,b,roundSolidSourceChild_adjacent_cap] using (hEndpoint k i.succ p).2.2.1
  have hnorm := roundSolidSourceChild_adjacent_face_norms i q p
  have hcap := (hCap k i.castSucc (roundSolidTop q) (roundSolidTop p)
    (Or.inr (show (roundSolidTop p : UnitSpace) 2=1 from rfl))).1
  change (dist (v : UnitSpace) (w : UnitSpace))^2≤
    K*(‖crossCoordinates (v : UnitSpace)‖+‖crossCoordinates (w : UnitSpace)‖+
      dist (v : UnitSpace) (w : UnitSpace))*(dist (roundSolidLimit k v) (roundSolidLimit k w))^2 at hcap
  change (‖crossCoordinates (v : UnitSpace)‖=‖crossCoordinates (a : UnitSpace)‖) ∧
    (‖crossCoordinates (w : UnitSpace)‖=‖crossCoordinates (b : UnitSpace)‖) at hnorm
  rw [hnorm.1,hnorm.2] at hcap
  have htri : dist (roundSolidLimit k v) (roundSolidLimit k w)≤
      dist (roundSolidLimit k a) (roundSolidLimit k v)+dist (roundSolidLimit k a) (roundSolidLimit k b)+
        dist (roundSolidLimit k w) (roundSolidLimit k b) := by
    have h₁ := dist_triangle (roundSolidLimit k v) (roundSolidLimit k a) (roundSolidLimit k w)
    have h₂ := dist_triangle (roundSolidLimit k a) (roundSolidLimit k b) (roundSolidLimit k w)
    rw [dist_comm (roundSolidLimit k v) (roundSolidLimit k a)] at h₁
    rw [dist_comm (roundSolidLimit k b) (roundSolidLimit k w)] at h₂
    linarith only [h₁,h₂]
  have H := adjacent_pair_lower_sq_algebra L B K
    ‖crossCoordinates (a : UnitSpace)‖ ‖crossCoordinates (b : UnitSpace)‖
    (dist (a : UnitSpace) (b : UnitSpace)) (dist (v : UnitSpace) (w : UnitSpace))
    ((1-(q : UnitSpace) 2)/49) (((p : UnitSpace) 2)/49) n m
    (dist (roundSolidLimit k a) (roundSolidLimit k b))
    (dist (roundSolidLimit k a) (roundSolidLimit k v)) (dist (roundSolidLimit k w) (roundSolidLimit k b))
    (dist (roundSolidLimit k v) (roundSolidLimit k w))
    hL hB hK (norm_nonneg _) (norm_nonneg _) dist_nonneg dist_nonneg
    (div_nonneg (sub_nonneg.mpr q.property.2.2) (by norm_num))
    (div_nonneg p.property.2.1 (by norm_num)) hn hm dist_nonneg dist_nonneg dist_nonneg dist_nonneg hgap
    (roundSolidSourceChild_adjacent_height_le i q p) (roundSolidSourceChild_adjacent_legs i q p).2.1
    (roundSolidSourceChild_adjacent_distance_sq i q p) hleft hright hv hw htri hcap
  exact H

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_adjacent_pair_lower
