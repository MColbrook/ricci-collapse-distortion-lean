module

public import RicciVerification.GrushinRoundSolidChildNorms

/-! EXACT finite stabilization at every positive cross radius in the
actual coupled construction. It follows from repeated49-fold source
radial expansion, not from continuity of the cell selector or infinite
embedding assumptions. The radial threshold gives a uniform finite depth. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidApprox_stable_at_radius (n m : ℕ) (k : Bool) (q : roundSolidCylinder)
    (hr : (1/49 : ℝ)^(n+1)≤‖crossCoordinates (q : UnitSpace)‖) :
    roundSolidApprox (n+1+m) k q=roundSolidApprox (n+1) k q := by
  induction n generalizing m k q with
  | zero =>
      have hp : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ := by simpa only [zero_add,pow_one] using hr
      rw [show 0+1+m=m+1 by omega,roundSolidApprox_succ,roundSolidApprox_succ,
        roundSolidRefine_leaf _ k q hp,roundSolidRefine_leaf _ k q hp]
  | succ n ih =>
      rw [show n+1+1+m=(n+1+m)+1 by omega,roundSolidApprox_succ,roundSolidApprox_succ (n+1)]
      by_cases hp : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
      · rw [roundSolidRefine_leaf _ k q hp,roundSolidRefine_leaf _ k q hp]
      · have hp' : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ) := lt_of_not_ge hp
        let p := roundSolidChildPreimage q hp'.le
        let t := roundPrototypeTwist k (roundHeightCell (roundSolidLevel q))
        have hR : (1/49 : ℝ)^(n+1)≤‖crossCoordinates (p : UnitSpace)‖ := by
          rw [roundSolidChildPreimage_cross_norm]
          have hm := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)≤49)
          have he : (49 : ℝ)*(1/49 : ℝ)^(n+2)=(1/49 : ℝ)^(n+1) := by
            rw [show n+2=(n+1)+1 by omega,pow_succ]
            ring
          rw [he] at hm
          exact hm
        have hQ : (1/49 : ℝ)^(n+1)≤‖crossCoordinates (quarterRoundSolidHomeomorph t p : UnitSpace)‖ := by
          rw [quarterRoundSolidHomeomorph_cross_norm]
          exact hR
        have hI := ih m false p hR
        have hL := ih m true (quarterRoundSolidHomeomorph t p) hQ
        rw [roundSolidRefine_inner _ k q hp',roundSolidRefine_inner _ k q hp']
        change roundPrototypeChild k (roundHeightCell (roundSolidLevel q))
          (if roundPrototypeStraight k (roundHeightCell (roundSolidLevel q)) then
            quarterInput t (roundSolidApprox (n+1+m) false p)
           else roundSolidApprox (n+1+m) true (quarterRoundSolidHomeomorph t p))=_
        rw [hI,hL]

 theorem roundSolidLimit_eq_finite_at_radius (n : ℕ) (k : Bool) (q : roundSolidCylinder)
    (hr : (1/49 : ℝ)^(n+1)≤‖crossCoordinates (q : UnitSpace)‖) :
    roundSolidLimit k q=roundSolidApprox (n+1) k q := by
  have he : (fun m : ℕ => roundSolidApprox (m+(n+1)) k q)=fun _ => roundSolidApprox (n+1) k q := by
    funext m
    simpa only [Nat.add_comm] using roundSolidApprox_stable_at_radius n m k q hr
  have h : Tendsto (fun m : ℕ => roundSolidApprox (m+(n+1)) k q) atTop (𝓝 (roundSolidApprox (n+1) k q)) := by
    rw [he]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ((roundSolidLimit_tendsto k q).comp (tendsto_add_atTop_nat (n+1))) h

 theorem roundSolidLimit_eq_finite_of_positive_radius (k : Bool) (q : roundSolidCylinder)
    (hq : 0<‖crossCoordinates (q : UnitSpace)‖) :
    ∃n : ℕ,roundSolidLimit k q=roundSolidApprox (n+1) k q := by
  have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<‖crossCoordinates (q : UnitSpace)‖ :=
    (tendsto_order.mp hp).2 _ hq
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  exact ⟨N,roundSolidLimit_eq_finite_at_radius N k q (hN (N+1) (by omega)).le⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_stable_at_radius
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_eq_finite_at_radius
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_eq_finite_of_positive_radius
