module

public import RicciVerification.GrushinRoundPairCoarseGeometry

/-! Actual two-sided weighted bounds between nonadjacent children.
Both original target-box separation1/14 and actual source separation1/49
are used, with coarse bounds valid throughout the two full closed solids. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_nonadjacent_pair_bounds (k : Bool) (i j : Fin 49) (hij : i.val+1<j.val)
    (q p : roundSolidCylinder) :
    RoundSolidPairBounds 20000000 k (roundSolidSourceChild i q) (roundSolidSourceChild j p) := by
  let a := roundSolidSourceChild i q
  let b := roundSolidSourceChild j p
  let e := dist (a : UnitSpace) (b : UnitSpace)
  let E := dist (roundSolidLimit k a) (roundSolidLimit k b)
  let R := roundSolidPairWeight a b
  have he0 : 0≤e := dist_nonneg
  have hE0 : 0≤E := dist_nonneg
  have hR0 : 0≤R := roundSolidPairWeight_nonneg a b
  have he3 : e≤3 := roundSolidCylinder_dist_le_three a b
  have hR5 : R≤5 := roundSolidPairWeight_le_five a b
  have hE28 : E≤28 := roundSolidLimit_dist_le_twenty_eight k a b
  have heR : e≤R := roundSolidPairWeight_dist_le a b
  have heGap : (1/49 : ℝ)≤e := roundSolidSourceChild_nonadjacent_source_gap i j hij q p
  have hEGap : (1/14 : ℝ)≤E := roundSolidLimit_nonadjacent_child_gap k i j hij q p
  have heSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1/49) heGap 2
  have hESq := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1/14) hEGap 2
  have hEUp := pow_le_pow_left₀ hE0 hE28 2
  change e^2≤20000000*R*E^2 ∧ R*E^2≤20000000*e^2
  constructor
  · have hee : e^2≤3*R := by nlinarith only [mul_nonneg he0 (sub_nonneg.mpr he3),heR]
    have hm := mul_le_mul_of_nonneg_left hESq hR0
    nlinarith only [hee,hm,mul_nonneg hR0 (sq_nonneg E)]
  · have hm := mul_le_mul_of_nonneg_left hEUp hR0
    nlinarith only [hm,hR5,heSq]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_nonadjacent_pair_bounds
