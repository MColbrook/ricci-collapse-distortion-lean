module

public import RicciVerification.GrushinRoundVerticalFiniteBounds

/-! Actual vertical-to-TOP-cap squared upper estimate at every depth.
The finite-forward premise is explicit here; a later common-constant
statement instantiates it from the genuine finite I/L maps. Source49 and
target7 balance exactly, including the axis and the whole top cap. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_top_upper_base (C : ℝ) (hC : 2≤C)
    (hf : ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖),
      dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))≤C*(1-(q : UnitSpace) 2))
    (k : Bool) (q : roundSolidCylinder)
    (hbase : (1/49 : ℝ)≤max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2))) :
    (‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤4000000*C ^ 2*((1-(q : UnitSpace) 2))^2 := by
  have hs0 : 0≤1-(q : UnitSpace) 2 := sub_nonneg.mpr q.property.2.2
  have hs1 : 1-(q : UnitSpace) 2≤1 := by linarith only [q.property.2.1]
  have hw0 : 0≤‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2) := add_nonneg (norm_nonneg _) hs0
  have hw2 : ‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2)≤2 := by linarith only [q.property.1,hs1]
  by_cases hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
  · have hs := pow_le_pow_left₀
      (dist_nonneg (x:=roundSolidLimit k q) (y:=roundSolidLimit k (roundSolidTop q))) (hf k q hr) 2
    have hm := mul_le_mul_of_nonneg_left hs hw0
    have hu := mul_le_mul_of_nonneg_right hw2 (mul_nonneg (sq_nonneg C) (sq_nonneg ((1-(q : UnitSpace) 2))))
    have hn := mul_nonneg (sq_nonneg C) (sq_nonneg ((1-(q : UnitSpace) 2)))
    nlinarith only [hm,hu,hn]
  · have ht : (1/49 : ℝ)≤(1-(q : UnitSpace) 2) := by
      by_contra hn
      have hm := max_lt (lt_of_not_ge hr) (lt_of_not_ge hn)
      exact (not_lt_of_ge hbase) hm
    have hD := (roundSolidLimit_cap_distances_le k q).2
    have hD2 := pow_le_pow_left₀
      (dist_nonneg (x:=roundSolidLimit k q) (y:=roundSolidLimit k (roundSolidTop q))) hD 2
    have hm := mul_le_mul_of_nonneg_left hD2 hw0
    have ht2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1/49) ht 2
    have hC2 : (1 : ℝ)≤C ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1) (by linarith only [hC] : (1 : ℝ)≤C) 2
      simpa only [one_pow] using h
    have hc := mul_le_mul_of_nonneg_right hC2 (sq_nonneg ((1-(q : UnitSpace) 2)))
    nlinarith only [hm,hw2,ht2,hc]

 theorem roundSolidLimit_top_upper_at_depth (C : ℝ) (hC : 2≤C)
    (hf : ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖),
      dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))≤C*(1-(q : UnitSpace) 2))
    (n : ℕ) (k : Bool) (q : roundSolidCylinder)
    (hr : (1/49 : ℝ)^(n+1)≤max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2))) :
    (‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤4000000*C ^ 2*((1-(q : UnitSpace) 2))^2 := by
  induction n generalizing k q with
  | zero =>
      exact roundSolidLimit_top_upper_base C hC hf k q (by simpa only [zero_add,pow_one] using hr)
  | succ n ih =>
      by_cases hb : (1/49 : ℝ)≤max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2))
      · exact roundSolidLimit_top_upper_base C hC hf k q hb
      · have hmSmall := lt_of_not_ge hb
        have hrSmall : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmSmall
        have htSmall : (1-(q : UnitSpace) 2)<(1/49 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmSmall
        let u := roundSolidChildPreimage q hrSmall.le
        have hj : roundHeightCell (roundSolidLevel q)=48 := roundHeightCell_gt_last (roundSolidLevel q) (by
          change (48/49 : ℝ)<(q : UnitSpace) 2
          linarith only [htSmall])
        have he : roundSolidSourceChild 48 u=q := by
          have h := roundSolidSourceChild_preimage q hrSmall.le
          rwa [hj] at h
        have hd : dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))=
            dist (roundSolidLimit false u) (roundSolidLimit false (roundSolidTop u))/7 := by
          have h := roundSolidLimit_top_last_distance k u
          rwa [he] at h
        have hru : ‖crossCoordinates (u : UnitSpace)‖=49*‖crossCoordinates (q : UnitSpace)‖ :=
          roundSolidChildPreimage_cross_norm q hrSmall.le
        have htu : (1-(u : UnitSpace) 2)=49*(1-(q : UnitSpace) 2) := roundSolidChildPreimage_last_complement q hrSmall.le hj
        have hmu : max ‖crossCoordinates (u : UnitSpace)‖ ((1-(u : UnitSpace) 2))=
            49*max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2)) := by
          rw [hru,htu]
          rcases le_total ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2)) with h|h
          · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ)≤49))]
          · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ)≤49))]
        have hm := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ)≤49)
        have heq : (49 : ℝ)*(1/49 : ℝ)^(n+2)=(1/49 : ℝ)^(n+1) := by
          rw [show n+2=(n+1)+1 by omega,pow_succ]
          ring
        rw [heq] at hm
        have hu : (1/49 : ℝ)^(n+1)≤max ‖crossCoordinates (u : UnitSpace)‖ ((1-(u : UnitSpace) 2)) := by rw [hmu];exact hm
        have hi := ih false u hu
        rw [hru,htu] at hi
        rw [hd]
        nlinarith only [hi]

 theorem roundSolidLimit_top_upper_uniform_sq (C : ℝ) (hC : 2≤C)
    (hf : ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖),
      dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))≤C*(1-(q : UnitSpace) 2))
    (k : Bool) (q : roundSolidCylinder) :
    (‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤4000000*C ^ 2*((1-(q : UnitSpace) 2))^2 := by
  have hs0 : 0≤1-(q : UnitSpace) 2 := sub_nonneg.mpr q.property.2.2
  have hs1 : 1-(q : UnitSpace) 2≤1 := by linarith only [q.property.2.1]
  by_cases ht : (1-(q : UnitSpace) 2)=0
  · have hB := (roundSolidTop_eq_self_iff q).2 (by linarith only [ht])
    simp only [hB,dist_self,ht,zero_pow (by decide : 2≠0),mul_zero]
    exact le_refl (0 : ℝ)
  · have htp : 0<(1-(q : UnitSpace) 2) := lt_of_le_of_ne hs0 (Ne.symm ht)
    have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<(1-(q : UnitSpace) 2) := (tendsto_order.mp hp).2 _ htp
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
    apply roundSolidLimit_top_upper_at_depth C hC hf N k q
    exact (hN (N+1) (by omega)).le.trans (le_max_right _ _)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_top_upper_base
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_top_upper_at_depth
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_top_upper_uniform_sq
