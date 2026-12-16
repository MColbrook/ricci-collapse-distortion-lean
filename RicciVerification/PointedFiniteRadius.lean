module

public import RicciVerification.FiniteStatement
public import RicciVerification.SnowflakeGeometry

/-! Actual radius and pole-axis location of the literal source finite
configuration E_(m,n). The full checked source word ball is used. The
n^2 radius reuses the already proved actual ambient profile bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 theorem orbitConfiguration_subset_closedBall {p m n : ℕ} (hp : 9 ≤ p)
    (hm : m=1 ∨ m=2) (hn : 2 ≤ n) :
    HilbertVertical.orbitConfiguration p m n ⊆
      @Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
        0 (192*(n : ℝ)^2) := by
  letI : PseudoMetricSpace (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
  letI : Dist (Cartesian.Space p m) := (Cartesian.cartesianMetricSpace p m).toDist
  rintro q ⟨h,hh,rfl⟩
  have h1 : (1 : Lattice.Point m) ∈ Lattice.wordBall m n := ⟨[],Nat.zero_le n,rfl⟩
  have hzero : Cartesian.Orbit.point (p := p) (Lattice.dilated n (1 : Lattice.Point m)) = 0 := by
    rw [Lattice.dilated,Lattice.realify_one,heisenbergDilation_identity,Cartesian.Orbit.point_identity]
  have hb := HilbertVertical.orbitDistance_le_polynomial hp hm hn h1 hh
  apply Metric.mem_closedBall.mpr
  simpa only [HilbertVertical.orbitDistance,hzero,dist_comm] using hb

 theorem source_configuration_subset_closedBall {p m n : ℕ} (hp : 9 ≤ p)
    (hm : m=1 ∨ m=2) (hn : 2 ≤ n) :
    {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h} ⊆
      @Metric.closedBall (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
        0 (192*(n : ℝ)^2) := by
  rw [LatticeData.configuration_eq_actual]
  exact orbitConfiguration_subset_closedBall hp hm hn

 theorem source_configuration_axis {p m n : ℕ} {q : Cartesian.Space p m}
    (hq : ∃ h ∈ LatticeData.wordBall m n, q=LatticeData.dilatedPoint p n h) : q.1=0 := by
  rcases hq with ⟨h,hh,rfl⟩
  rfl

#print axioms orbitConfiguration_subset_closedBall
#print axioms source_configuration_subset_closedBall
#print axioms source_configuration_axis

end
end RicciVerification.Pointed
