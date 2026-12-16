module

public import RicciVerification.PointedPullbackIdentification
public import RicciVerification.PointedFamilyConvergence
import TauCeti.Topology.UniformSpace.HeineCantor

/-! Uniform convergence of every spatial derivative of the actual compact
metric pullbacks on each compact Cartesian set, including the polar
axis. All tensors are those of the genuine smooth source and compact
metrics through the actual full pointed chart differential. Eventual
chart embeddings and ambient distance convergence are separate geometric
continuation statements; neither is assumed here. -/
@[expose] public section
open Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem pullbackTensor_smooth_limit {p m : ℕ} (i : ℕ) {K : Set (Cartesian.Space p m)}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun S : ℝ => iteratedFDeriv ℝ i (@pullbackTensor p m S))
      (iteratedFDeriv ℝ i (@Cartesian.metricTensor p m)) atTop K := by
  apply (family_caps_smooth_limit i hK).congr
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  intro q hq
  have he : @pullbackTensor p m S = (fun q : Cartesian.Space p m => family (Compact.κ S,q)) :=
    funext (pullbackTensor_eq_family hS)
  rw [he]

 theorem pullbackTensor_uniform_limit {p m : ℕ} {K : Set (Cartesian.Space p m)}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun S : ℝ => @pullbackTensor p m S)
      (@Cartesian.metricTensor p m) atTop K := by
  have hj : ∀ q ∈ K, ContinuousAt
      (Function.uncurry (fun κ : ℝ => fun q : Cartesian.Space p m => family (κ,q))) (0,q) :=
    fun q _ => (family_contDiffAt_zero q).continuousAt
  have hu0 : TendstoUniformlyOn
      (fun κ : ℝ => fun q : Cartesian.Space p m => family (κ,q))
      (fun q : Cartesian.Space p m => family (0,q)) (𝓝 0) K :=
    hK.tendstoUniformlyOn_of_continuousAt
      (Φ := fun (κ : ℝ) (q : Cartesian.Space p m) => family (κ,q)) hj
  have he0 : (fun q : Cartesian.Space p m => family (0,q)) = @Cartesian.metricTensor p m :=
    funext family_zero
  have hu : TendstoUniformlyOn
      (fun κ : ℝ => fun q : Cartesian.Space p m => family (κ,q))
      (@Cartesian.metricTensor p m) (𝓝 0) K := by
    rw [he0] at hu0
    exact hu0
  have hc : TendstoUniformlyOn
      (fun S : ℝ => fun q : Cartesian.Space p m => family (Compact.κ S,q))
      (@Cartesian.metricTensor p m) atTop K := by
    intro u hu'
    exact kappa_tendsto_zero (hu u hu')
  apply hc.congr
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  intro q hq
  exact (pullbackTensor_eq_family hS q).symm

#print axioms pullbackTensor_smooth_limit
#print axioms pullbackTensor_uniform_limit

end
end RicciVerification.Pointed
