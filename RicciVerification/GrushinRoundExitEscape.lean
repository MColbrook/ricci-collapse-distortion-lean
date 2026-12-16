module

public import RicciVerification.GrushinRoundExitProjection
public import RicciVerification.GrushinRoundExitRecursion

/-! Positive EXIT escape for the ACTUAL full solid map, including the
axis. Source distance from the top scales by49, and the ACTUAL I exit7-Z
or L exit7/2-Y scales by7 under the respective original last child.
The finite exit premise is instantiated by the actual inverse estimate. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_exit_escape_base (C : ℝ) (hC : 2≤C)
    (hf : ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖), (1-(q : UnitSpace) 2)≤C*curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))
    (k : Bool) (q : roundSolidCylinder)
    (hbase : (1/49 : ℝ)≤max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2))) :
    ((1-(q : UnitSpace) 2))^2≤196*C ^ 2*(‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*(curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2 := by
  have hs0 : 0≤1-(q : UnitSpace) 2 := sub_nonneg.mpr q.property.2.2
  have hs1 : 1-(q : UnitSpace) 2≤1 := by linarith only [q.property.2.1]
  have hw : 0≤‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2) := add_nonneg (norm_nonneg _) hs0
  by_cases hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
  · have hs := pow_le_pow_left₀ hs0 (hf k q hr) 2
    have hl : (1 : ℝ)≤196*(‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2)) := by
      linarith only [hr,hs0]
    have hm := mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg C) (sq_nonneg (curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))))
    nlinarith only [hs,hm]
  · have ht : (1/49 : ℝ)≤(1-(q : UnitSpace) 2) := by
      by_contra hn
      have hm := max_lt (lt_of_not_ge hr) (lt_of_not_ge hn)
      exact (not_lt_of_ge hbase) hm
    have hN := roundSolidLimit_height_le_last_exit_clearance k q (le_of_not_ge hr) (by linarith only [ht])
    have hN2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1/14) hN 2
    have hg : (1 : ℝ)≤196*(curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2 := by nlinarith only [hN2]
    have hm := mul_le_mul_of_nonneg_left hg hw
    have hC2 : (1 : ℝ)≤C ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1) (by linarith only [hC] : (1 : ℝ)≤C) 2
      simpa only [one_pow] using h
    have hmc := mul_le_mul_of_nonneg_right hC2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤196) hw) (sq_nonneg (curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))))
    have hs := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    nlinarith only [hm,hmc,hs,norm_nonneg (crossCoordinates (q : UnitSpace))]

 theorem roundSolidLimit_exit_escape_at_depth (C : ℝ) (hC : 2≤C)
    (hf : ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖), (1-(q : UnitSpace) 2)≤C*curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))
    (n : ℕ) (k : Bool) (q : roundSolidCylinder)
    (hr : (1/49 : ℝ)^(n+1)≤max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2))) :
    ((1-(q : UnitSpace) 2))^2≤196*C ^ 2*(‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*(curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2 := by
  induction n generalizing k q with
  | zero =>
      exact roundSolidLimit_exit_escape_base C hC hf k q (by simpa only [zero_add,pow_one] using hr)
  | succ n ih =>
      by_cases hb : (1/49 : ℝ)≤max ‖crossCoordinates (q : UnitSpace)‖ ((1-(q : UnitSpace) 2))
      · exact roundSolidLimit_exit_escape_base C hC hf k q hb
      · have hmSmall := lt_of_not_ge hb
        have hrSmall : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) hmSmall
        have htSmall : (1-(q : UnitSpace) 2)<(1/49 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmSmall
        let u := roundSolidChildPreimage q hrSmall.le
        have hj : roundHeightCell (roundSolidLevel q)=48 := roundHeightCell_gt_last (roundSolidLevel q) (by
          change (48/49 : ℝ)<(q : UnitSpace) 2
          linarith only [htSmall])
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
        have he : (49 : ℝ)*(1/49 : ℝ)^(n+2)=(1/49 : ℝ)^(n+1) := by
          rw [show n+2=(n+1)+1 by omega,pow_succ]
          ring
        rw [he] at hm
        have hu : (1/49 : ℝ)^(n+1)≤max ‖crossCoordinates (u : UnitSpace)‖ ((1-(u : UnitSpace) 2)) := by
          rw [hmu];exact hm
        have hi := ih false u hu
        rw [hru,htu] at hi
        rw [roundSolidLimit_exit_recursion k q hrSmall.le (by linarith only [htSmall])]
        nlinarith only [hi]

 theorem roundSolidLimit_exit_escape_uniform_sq (C : ℝ) (hC : 2≤C)
    (hf : ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖), (1-(q : UnitSpace) 2)≤C*curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))
    (k : Bool) (q : roundSolidCylinder) :
    ((1-(q : UnitSpace) 2))^2≤196*C ^ 2*(‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*(curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2 := by
  have hs0 : 0≤1-(q : UnitSpace) 2 := sub_nonneg.mpr q.property.2.2
  have hs1 : 1-(q : UnitSpace) 2≤1 := by linarith only [q.property.2.1]
  by_cases ht : (1-(q : UnitSpace) 2)=0
  · rw [ht]
    norm_num only [zero_pow (by decide : 2≠0),add_zero] <;> positivity
  · have htp : 0<(1-(q : UnitSpace) 2) := lt_of_le_of_ne hs0 (Ne.symm ht)
    have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<(1-(q : UnitSpace) 2) := (tendsto_order.mp hp).2 _ htp
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
    apply roundSolidLimit_exit_escape_at_depth C hC hf N k q
    exact (hN (N+1) (by omega)).le.trans (le_max_right _ _)

 theorem roundSolidLimit_exit_escape :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundSolidCylinder),
      ((1-(q : UnitSpace) 2))^2≤196*(C : ℝ)^2*(‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*(curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2 := by
  obtain ⟨C,hC,hf⟩ := roundSolidLimit_leaf_exit_uniform
  refine ⟨C,hC,?_⟩
  intro k q
  exact roundSolidLimit_exit_escape_uniform_sq C (by exact_mod_cast hC) hf k q

 theorem roundSolidLimit_exit_positive (k : Bool) (q : roundSolidCylinder) (ht : 0<(1-(q : UnitSpace) 2)) :
    0<curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q) := by
  obtain ⟨C,_hC,h⟩ := roundSolidLimit_exit_escape
  have hb := h k q
  have hn := (roundSolidLimit_face_normals_nonneg k q).2
  by_contra hnot
  have hz : curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q)=0 := le_antisymm (le_of_not_gt hnot) hn
  rw [hz] at hb
  nlinarith only [hb,sq_pos_of_pos ht]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_escape_base
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_escape_at_depth
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_escape_uniform_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_escape
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_positive
