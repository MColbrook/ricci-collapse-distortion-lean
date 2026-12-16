module

public import RicciVerification.PointedGrowingDistance
public import RicciVerification.PointedFiniteRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The literal source finite configurations map into the actual pole
sphere for S=n^32 with ambient distortion tending to one. The map is
the fixed native chart, and all source/target distances explicitly use
the genuine constructed Riemannian path metrics. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem source_configuration_eventually_ambient_dist_bounds {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∀ x ∈ {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h},
      ∀ y ∈ {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h},
      @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist
          (sphereMap p m (growingCap n) (growingCap_pos hn) x)
          (sphereMap p m (growingCap n) (growingCap_pos hn) y) ≤
        (1+ε)*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y ∧
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y ≤
        (1+ε)*@dist (Compact.Manifold p m)
          (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist
          (sphereMap p m (growingCap n) (growingCap_pos hn) x)
          (sphereMap p m (growingCap n) (growingCap_pos hn) y) := by
  filter_upwards [growing_eventually_ambient_dist_bounds (p := p) (m := m)
    (A := 192) (by norm_num) hε] with n hN
  intro hn x hx y hy
  exact hN hn x (source_configuration_subset_closedBall hp hm hn hx)
    y (source_configuration_subset_closedBall hp hm hn hy)

 theorem source_configuration_eventually_sphereMap_injOn {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      Set.InjOn (sphereMap p m (growingCap n) (growingCap_pos hn))
        {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h} := by
  filter_upwards [growingChart_eventually_contains_closedBall (p := p) (m := m)
    (C := 192) (by norm_num)] with n hN
  intro hn
  exact (growing_sphereMap_injOn hn).mono ((source_configuration_subset_closedBall hp hm hn).trans hN)

 theorem source_configuration_maps_to_pole {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h) :
    (sphereMap p m (growingCap n) (growingCap_pos hn) q).1=(sphereBasepoint p m).1 :=
  sphereMap_fst_of_axis (growingCap_pos hn) q (source_configuration_axis hq)

/-- Every factor D>1 eventually bounds the actual ambient distortion of
one fixed chart image of the full literal E_(m,n). The positive scale is
common to every pair; it does not depend on either chosen point. -/
 theorem source_configuration_eventually_embedding_distortion {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) {D : ℝ} (hD : 1 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∃ (f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          q=LatticeData.dilatedPoint p n h} ↪ Compact.Manifold p m) (a : ℝ),
        0 < a ∧
        (∀ x, f x=sphereMap p m (growingCap n) (growingCap_pos hn) x.val) ∧
        (∀ x, (f x).1=(sphereBasepoint p m).1) ∧
        ∀ x y, a*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val ≤
            @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist
              (f x) (f y) ∧
          @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist
              (f x) (f y) ≤
            D*a*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hs0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hs2 : (Real.sqrt D)^2=D := Real.sq_sqrt hD0.le
  have hε : 0 < Real.sqrt D-1 := by nlinarith only [hD,hs0,hs2]
  have heq : 1+(Real.sqrt D-1)=Real.sqrt D := by ring
  have hscale : D*(Real.sqrt D)⁻¹=Real.sqrt D := by
    calc
      D*(Real.sqrt D)⁻¹=(Real.sqrt D)^2*(Real.sqrt D)⁻¹ := by rw [hs2]
      _ = Real.sqrt D := by field_simp [hs0.ne'] <;> ring
  filter_upwards [source_configuration_eventually_ambient_dist_bounds hp hm hε,
    source_configuration_eventually_sphereMap_injOn hp hm] with n hN hI
  intro hn
  let f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      q=LatticeData.dilatedPoint p n h} ↪ Compact.Manifold p m :=
    ⟨fun x => sphereMap p m (growingCap n) (growingCap_pos hn) x.val,
      fun x y h => Subtype.ext (hI hn x.property y.property h)⟩
  refine ⟨f,(Real.sqrt D)⁻¹,inv_pos.mpr hs0,fun _ => rfl,
    fun x => source_configuration_maps_to_pole hn x.val x.property,?_⟩
  intro x y
  have hb := hN hn x.val x.property y.val y.property
  rw [heq] at hb
  constructor
  · exact (inv_mul_le_iff₀ hs0).2 hb.2
  · dsimp only [f]
    rw [hscale]
    exact hb.1

#print axioms source_configuration_eventually_ambient_dist_bounds
#print axioms source_configuration_eventually_sphereMap_injOn
#print axioms source_configuration_maps_to_pole
#print axioms source_configuration_eventually_embedding_distortion

end
end RicciVerification.Pointed
