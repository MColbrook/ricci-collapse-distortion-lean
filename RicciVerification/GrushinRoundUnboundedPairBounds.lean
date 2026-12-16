module

public import RicciVerification.GrushinRoundAllPairBounds
public import RicciVerification.GrushinRoundCentralPairScaling

/-! ALL pairs in ALL Euclidean three-space for the actual unbounded
extension, with one common constant and the SAME radial weight as on the
solid. A common valid exhaustion index is proved to exist for every pair.
Exact positive-factor cancellation uses source49 versus target7 and keeps
all actual affine offsets and twists. This weighted Euclidean statement
is not yet the bridge to the paper's Grushin length/completion metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundUnboundedMap_all_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀q p : UnitSpace,
      ((dist q p)^2≤K*(‖crossCoordinates q‖+‖crossCoordinates p‖+dist q p)*
        (dist (roundUnboundedMap q) (roundUnboundedMap p))^2) ∧
      ((‖crossCoordinates q‖+‖crossCoordinates p‖+dist q p)*
        (dist (roundUnboundedMap q) (roundUnboundedMap p))^2≤K*(dist q p)^2) := by
  obtain ⟨K,hK,hBounded⟩ := roundSolidLimit_all_pair_bounds
  refine ⟨K,hK,?_⟩
  intro q p
  obtain ⟨n,hq,hp⟩ := roundCentralClosedDomain_pair q p
  let qn : roundSolidCylinder := ⟨(roundCentralSource^[n]) q,hq⟩
  let pn : roundSolidCylinder := ⟨(roundCentralSource^[n]) p,hp⟩
  let a : ℝ := (1/49)^n
  let b : ℝ := 7^n
  let W : ℝ := ‖crossCoordinates q‖+‖crossCoordinates p‖+dist q p
  have ha : 0<a := by dsimp [a];positivity
  have hscale : a*b^2=1 := roundCentral_pair_scale_identity n
  have hd : dist (qn : UnitSpace) (pn : UnitSpace)=a*dist q p := roundCentralSource_iterate_pair_dist n q p
  have hw : roundSolidPairWeight qn pn=a*W := by
    change ‖crossCoordinates ((roundCentralSource^[n]) q)‖+‖crossCoordinates ((roundCentralSource^[n]) p)‖+
      dist ((roundCentralSource^[n]) q) ((roundCentralSource^[n]) p)=a*W
    rw [roundCentralSource_iterate_cross_norm,roundCentralSource_iterate_cross_norm,roundCentralSource_iterate_pair_dist]
    dsimp [a,W]
    ring
  have htarget : dist (roundUnboundedMap q) (roundUnboundedMap p)=
      b*dist (roundSolidLimit false qn) (roundSolidLimit false pn) := roundUnboundedMap_scaled_pair_dist n q p hq hp
  have heSq : (dist (qn : UnitSpace) (pn : UnitSpace))^2=a^2*(dist q p)^2 := by rw [hd];ring
  have hwTarget : roundSolidPairWeight qn pn*(dist (roundSolidLimit false qn) (roundSolidLimit false pn))^2=
      a^2*(W*(dist (roundUnboundedMap q) (roundUnboundedMap p))^2) := by
    rw [hw,htarget]
    calc
      _=((a*W)*(dist (roundSolidLimit false qn) (roundSolidLimit false pn))^2)*(a*b^2) := by rw [hscale];ring
      _=_ := by ring
  have hb := hBounded false qn pn
  unfold RoundSolidPairBounds at hb
  have hl := hb.1
  have hu := hb.2
  rw [mul_assoc K (roundSolidPairWeight qn pn) ((dist (roundSolidLimit false qn) (roundSolidLimit false pn))^2)] at hl
  simp only [heSq,hwTarget] at hl hu
  constructor
  · apply (mul_le_mul_iff_right₀ (pow_pos ha 2)).mp
    change a^2*(dist q p)^2≤a^2*(K*W*(dist (roundUnboundedMap q) (roundUnboundedMap p))^2)
    nlinarith only [hl]
  · apply (mul_le_mul_iff_right₀ (pow_pos ha 2)).mp
    change a^2*(W*(dist (roundUnboundedMap q) (roundUnboundedMap p))^2)≤a^2*(K*(dist q p)^2)
    nlinarith only [hu]

 theorem roundUnboundedMap_injective : Function.Injective roundUnboundedMap := by
  obtain ⟨K,_hK,h⟩ := roundUnboundedMap_all_pair_bounds
  intro q p he
  have hl := (h q p).1
  rw [he,dist_self] at hl
  have hd : dist q p=0 := by nlinarith only [hl,dist_nonneg (x:=q) (y:=p)]
  exact dist_eq_zero.mp hd

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap_all_pair_bounds
#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap_injective
