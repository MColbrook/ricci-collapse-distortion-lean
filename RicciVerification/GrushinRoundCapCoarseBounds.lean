module

public import RicciVerification.GrushinRoundVerticalUpper
public import RicciVerification.GrushinRoundCapTargetDistances

/-! Coarse ACTUAL cap-distance estimates for the boundary upper argument.
The profile bound uses genuine Euclidean norm squared, and actual top
cap distances retain their affine-reflection isometry. One actual V
supplies both weighted and coarser vertical bounds before all inputs. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidCapProfile_distance_sq_coarse (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤72*(‖x‖+‖y‖) := by
  have ht := dist_triangle (roundSolidCapProfile x hx) 0 (roundSolidCapProfile y hy)
  simp only [dist_zero_right,dist_zero_left] at ht
  have hs := pow_le_pow_left₀
    (dist_nonneg (x:=roundSolidCapProfile x hx) (y:=roundSolidCapProfile y hy)) ht 2
  have hd := sq_nonneg (‖roundSolidCapProfile x hx‖-‖roundSolidCapProfile y hy‖)
  nlinarith only [hs,hd,(roundSolidCapProfile_norm_sq x hx).2,(roundSolidCapProfile_norm_sq y hy).2]

 theorem roundSolidLimit_cap_distance_sq_coarse (k : Bool) (q p : roundSolidCylinder) :
    ((dist (roundSolidLimit k (roundSolidBottom q)) (roundSolidLimit k (roundSolidBottom p)))^2≤
      72*(‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖)) ∧
    ((dist (roundSolidLimit k (roundSolidTop q)) (roundSolidLimit k (roundSolidTop p)))^2≤
      72*(‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖)) := by
  have h := roundSolidCapProfile_distance_sq_coarse (crossCoordinates (q : UnitSpace))
    (crossCoordinates (p : UnitSpace)) q.property.1 p.property.1
  constructor
  · rw [roundSolidLimit_bottom_cap_distance]
    exact h
  · rw [roundSolidLimit_top_cap_distance]
    exact h

 theorem weighted_vertical_coarse_sq (K r t d : ℝ) (hr : 0≤r) (ht : 0≤t)
    (hw : (r+t)*d^2≤K*t^2) (hz : t=0 → d=0) : d^2≤K*t := by
  by_cases ht0 : t=0
  · rw [hz ht0,ht0]
    norm_num
  · have htp : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply (mul_le_mul_iff_right₀ htp).mp
    calc
      t*d^2≤(r+t)*d^2 := mul_le_mul_of_nonneg_right (by linarith only [hr]) (sq_nonneg d)
      _≤K*t^2 := hw
      _=t*(K*t) := by ring

 theorem roundSolidLimit_vertical_caps_upper_coarse :
    ∃V : ℝ,1≤V ∧ ∀(k : Bool)(q : roundSolidCylinder),
      (((‖crossCoordinates (q : UnitSpace)‖+(q : UnitSpace) 2)*
          (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))^2≤V*((q : UnitSpace) 2)^2) ∧
        ((dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))^2≤V*(q : UnitSpace) 2)) ∧
      (((‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
          (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤V*(1-(q : UnitSpace) 2)^2) ∧
        ((dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤V*(1-(q : UnitSpace) 2))) := by
  obtain ⟨C,hC,hv⟩ := roundSolidLimit_vertical_caps_upper
  let V : ℝ := 4000000*(C : ℝ)^2
  have hC2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) (by exact_mod_cast hC : (2 : ℝ)≤(C : ℝ)) 2
  have hV : (1 : ℝ)≤V := by dsimp [V];nlinarith only [hC2]
  refine ⟨V,hV,?_⟩
  intro k q
  have hB : (‖crossCoordinates (q : UnitSpace)‖+(q : UnitSpace) 2)*
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))^2≤V*((q : UnitSpace) 2)^2 := (hv k q).1
  have hT : (‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤V*(1-(q : UnitSpace) 2)^2 := (hv k q).2
  constructor
  · refine ⟨hB,?_⟩
    apply weighted_vertical_coarse_sq V ‖crossCoordinates (q : UnitSpace)‖ ((q : UnitSpace) 2)
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q))) (norm_nonneg _) q.property.2.1 hB
    intro hz
    have hq := (roundSolidBottom_eq_self_iff q).2 hz
    simp only [hq,dist_self]
  · refine ⟨hT,?_⟩
    apply weighted_vertical_coarse_sq V ‖crossCoordinates (q : UnitSpace)‖ (1-(q : UnitSpace) 2)
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q))) (norm_nonneg _) (sub_nonneg.mpr q.property.2.2) hT
    intro hz
    have hq := (roundSolidTop_eq_self_iff q).2 (by linarith only [hz])
    simp only [hq,dist_self]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_distance_sq_coarse
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_distance_sq_coarse
#print axioms RicciVerification.Grushin.Wu.weighted_vertical_coarse_sq
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_vertical_caps_upper_coarse
