module

public import RicciVerification.BlowdownRadialDistance
public import RicciVerification.CartesianMetricMap

/-! A genuine fixed-angle section of the original radial quotient.
The map is a continuous linear inclusion, its actual original metric
pullback is exactly the radial--Heisenberg source metric, and positive-ray
ambient distances agree in both spaces. No intrinsic fibre distance or
unproved projection/isometry assertion is used. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def axisSection (p m : ℕ) : Reduced.Space m →L[ℝ] Cartesian.Space p m :=
    ((Cartesian.du 0 m 0).smulRight (Pi.single (0 : Fin (p+1)) (1:ℝ))).prod
      (ContinuousLinearMap.snd ℝ _ _)

 theorem axisSection_apply {p m : ℕ} (q : Reduced.Space m) :
    axisSection p m q=(Pi.single (0 : Fin (p+1)) (Reduced.radial q),q.2) := by
  apply Prod.ext
  · funext i
    by_cases hi : i=0
    · subst i
      simp [axisSection,Reduced.radial]
    · simp [axisSection,Reduced.radial,hi,Ne.symm hi]
  · rfl

 theorem axisSection_radiusSquared {p m : ℕ} (q : Reduced.Space m) :
    Cartesian.radiusSquared (axisSection p m q)=(Reduced.radial q)^2 := by
  unfold Cartesian.radiusSquared
  rw [Finset.sum_eq_single (0 : Fin (p+1))]
  · simp [axisSection_apply]
  · intro i _ hi
    simp [axisSection_apply,hi,Ne.symm hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

 theorem axisSection_pairing {p m : ℕ} (v w : Reduced.Space m) :
    (∑ i,(axisSection p m v).1 i*(axisSection p m w).1 i)=Reduced.radial v*Reduced.radial w := by
  rw [Finset.sum_eq_single (0 : Fin (p+1))]
  · simp [axisSection_apply]
  · intro i _ hi
    simp [axisSection_apply,hi,Ne.symm hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

 theorem axisSection_group_weights {p m : ℕ} (q : Reduced.Space m) :
    Cartesian.horizontalWeight (axisSection p m q)=paperA (Reduced.radial q) ∧
      Cartesian.centralWeight (axisSection p m q)=paperB (Reduced.radial q) := by
  simp [Cartesian.horizontalWeight,Cartesian.centralWeight,Cartesian.baseL,Cartesian.baseU,
    axisSection_radiusSquared,paperA,paperB,paperU,paperL]

 /-- Exact actual pullback, valid also at the polar axis and on the signed line. -/
 theorem axisSection_metricTensor {p m : ℕ} (q v w : Reduced.Space m) :
    Cartesian.metricTensor (axisSection p m q) (axisSection p m v) (axisSection p m w)=
      Cartesian.metricTensor q v w := by
  have hc := Cartesian.sphericalWeight_add_correction (axisSection p m q)
  rw [axisSection_radiusSquared] at hc
  have hrad : Cartesian.sphericalWeight (axisSection p m q)*(Reduced.radial v*Reduced.radial w)+
      Cartesian.axisCorrection (axisSection p m q)*
        ((Reduced.radial q*Reduced.radial v)*(Reduced.radial q*Reduced.radial w))=
      Reduced.radial v*Reduced.radial w := by
    calc
      _ = (Cartesian.sphericalWeight (axisSection p m q)+
          Cartesian.axisCorrection (axisSection p m q)*(Reduced.radial q)^2)*
            (Reduced.radial v*Reduced.radial w) := by ring
      _ = _ := by rw [hc,one_mul]
  rw [Cartesian.metricTensor_apply,Reduced.metricTensor_apply,
    (axisSection_group_weights q).1,(axisSection_group_weights q).2,
    axisSection_pairing v w,axisSection_pairing q v,axisSection_pairing q w,hrad]
  rfl

 theorem axisSection_dist_le {p m : ℕ} (x y : Reduced.Space m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        (axisSection p m x) (axisSection p m y)≤
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y := by
  apply Geometry.cartesianMap_dist_le (axisSection p m) (axisSection p m).contDiff _ x y
  intro q v
  rw [(axisSection p m).hasFDerivAt.fderiv]
  exact (axisSection_metricTensor q v v).le

 theorem radialMap_axisSection {p m : ℕ} (q : Reduced.Space m) (hq : 0 ≤ Reduced.radial q) :
    radialMap (axisSection p m q)=q := by
  apply Prod.ext
  · funext i
    change Real.sqrt (Cartesian.radiusSquared (axisSection p m q))=q.1 i
    rw [axisSection_radiusSquared,Real.sqrt_sq hq]
    have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
    simpa only [Reduced.radial,hi]
  · rfl

 /-- Positive-radius fixed-angle sections preserve genuine ambient distances. -/
 theorem axisSection_dist {p m : ℕ} (x y : Reduced.Space m)
    (hx : 0 ≤ Reduced.radial x) (hy : 0 ≤ Reduced.radial y) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        (axisSection p m x) (axisSection p m y)=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y := by
  apply le_antisymm (axisSection_dist_le x y)
  have h := radialMap_dist_le (axisSection p m x) (axisSection p m y)
  rwa [radialMap_axisSection x hx,radialMap_axisSection y hy] at h

#print axioms axisSection_metricTensor
#print axioms axisSection_dist_le
#print axioms radialMap_axisSection
#print axioms axisSection_dist

end
end RicciVerification.Blowdown
