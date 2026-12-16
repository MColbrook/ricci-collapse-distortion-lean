module

public import RicciVerification.ClosedGHParameter
public import RicciVerification.CompactNormalizedGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual normalized finite pole images are smaller than the actual
GH collapse scale. The displayed diameter uses precisely the canonical
normalized ambient path metric, not the intrinsic metric on the pole
fibre. A zero value at the two excluded initial natural indices permits
an ordinary sequence; all asserted geometric estimates concern n>=2. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Closed
noncomputable section

 def configurationDiameter (p m n : ℕ) : ℝ :=
    if hn : 2 ≤ n then
      @Metric.diam (Compact.Manifold p m)
        (Compact.normalizedMetricSpace p m (Pointed.growingCap n)
          (Pointed.growingCap_pos hn)).toPseudoMetricSpace (configuration p m n hn)
    else 0

 theorem configurationDiameter_nonneg (p m n : ℕ) : 0 ≤ configurationDiameter p m n := by
  unfold configurationDiameter
  split_ifs with hn
  · exact @Metric.diam_nonneg (Compact.Manifold p m) (configuration p m n hn)
      (Compact.normalizedMetricSpace p m (Pointed.growingCap n)
        (Pointed.growingCap_pos hn)).toPseudoMetricSpace
  · exact le_rfl

 theorem configurationDiameter_eventually_le {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop,
      configurationDiameter p m n ≤ 768*(n : ℝ)^2/(Real.pi*(n : ℝ)^32) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    Pointed.source_configuration_eventually_ambient_dist_bounds hp hm
      (by norm_num : (0 : ℝ)<1)] with n hn hN
  letI : MetricSpace (Compact.Manifold p m) :=
    Compact.normalizedMetricSpace p m (Pointed.growingCap n) (Pointed.growingCap_pos hn)
  letI : PseudoMetricSpace (Compact.Manifold p m) :=
    (Compact.normalizedMetricSpace p m (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toPseudoMetricSpace
  letI : Dist (Compact.Manifold p m) :=
    (Compact.normalizedMetricSpace p m (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hP : 0 < Real.pi*(n : ℝ)^32 := mul_pos Real.pi_pos (pow_pos hn0 32)
  let diam : ℝ := Compact.compactDiameter (p := p) (m := m) (Pointed.growingCap_pos hn)
  have hdiam : 0 < diam := Compact.compactDiameter_pos (Pointed.growingCap_pos hn)
  have hDl : Real.pi*(n : ℝ)^32 ≤ diam := Compact.compactDiameter_lower (Pointed.growingCap_pos hn)
  rw [configurationDiameter,dif_pos hn]
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro x ⟨qx,hqx,rfl⟩ y ⟨qy,hqy,rfl⟩
  have hx : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist qx 0 ≤
      192*(n : ℝ)^2 := Pointed.source_configuration_subset_closedBall hp hm hn hqx
  have hy : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 qy ≤
      192*(n : ℝ)^2 := by
    rw [@dist_comm (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 qy]
    exact Pointed.source_configuration_subset_closedBall hp hm hn hqy
  have htri := @dist_triangle (Cartesian.Space p m)
    (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace qx 0 qy
  have hsource : @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist qx qy ≤
      384*(n : ℝ)^2 := by nlinarith only [hx,hy,htri]
  have ht := (hN hn qx hqx qy hqy).1
  have htarget : Compact.compactDistance (Pointed.growingCap_pos hn)
      (Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) qx)
      (Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) qy) ≤
      768*(n : ℝ)^2 := by
    change Compact.compactDistance (Pointed.growingCap_pos hn)
      (Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) qx)
      (Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) qy) ≤
      (1+(1 : ℝ))*@dist (Cartesian.Space p m)
        (Cartesian.cartesianMetricSpace p m).toDist qx qy at ht
    nlinarith only [ht,hsource]
  change Compact.compactDistance (Pointed.growingCap_pos hn)
      (Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) qx)
      (Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) qy)/diam ≤ _
  exact (div_le_div_of_nonneg_right htarget hdiam.le).trans
    (div_le_div_of_nonneg_left (by positivity) hP hDl)

 theorem configurationDiameter_div_delta_eventually_le {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, configurationDiameter p m n/delta p m n ≤ 115200/(n : ℝ)^14 := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),configurationDiameter_eventually_le hp hm] with n hn hN
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hd : 0 < delta p m n := (delta_pos_lt_one (p := p) (m := m) (by omega) hn).1
  have hb := mul_le_mul_of_nonneg_left (delta_bounds (p := p) (m := m) (by omega) hn).1
    (by positivity : 0 ≤ 115200/(n : ℝ)^14)
  have he : (115200/(n : ℝ)^14)*(1/(150*Real.pi*(n : ℝ)^16)) =
      768*(n : ℝ)^2/(Real.pi*(n : ℝ)^32) := by
    field_simp [Real.pi_pos.ne',hn0.ne']
    ring
  rw [he] at hb
  exact (div_le_iff₀ hd).2 (hN.trans hb)

/-- The actual diameters are little-o of the actual GH distance, expressed
as the ordinary ratio limit from the paper. -/
 theorem configurationDiameter_div_delta_tendsto_zero {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    Tendsto (fun n : ℕ => configurationDiameter p m n/delta p m n) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n =>
    div_nonneg (configurationDiameter_nonneg p m n)
      (Compact.normalizedGHDistance_nonneg p m (Pointed.growingCap n))))
    (configurationDiameter_div_delta_eventually_le hp hm)
  have h := (Pointed.tendsto_growing_inv_pow (k := 14) (by decide)).const_mul 115200
  simpa only [div_eq_mul_inv,mul_zero] using h

#print axioms configurationDiameter_nonneg
#print axioms configurationDiameter_eventually_le
#print axioms configurationDiameter_div_delta_eventually_le
#print axioms configurationDiameter_div_delta_tendsto_zero

end
end RicciVerification.Closed
