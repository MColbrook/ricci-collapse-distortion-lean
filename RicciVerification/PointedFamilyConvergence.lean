module

public import RicciVerification.PointedMetricFamily
public import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform convergence of every spatial derivative of the explicitly
constructed joint coefficient family on each compact Cartesian set.

This applies the actual Ck slice theorem of Tau Ceti contributors,
commit c7c4564a2d2b8569c6b0b754ab2de02515355909 (Apache-2.0), to an open
joint domain containing the entire zero slice. Positive slices still
need the separate actual compact pullback identification; this file
alone is not a pointed Riemannian convergence claim. -/
@[expose] public section
open Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem family_smooth_limit {p m : ℕ} (i : ℕ) {K : Set (Cartesian.Space p m)}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun κ : ℝ => iteratedFDeriv ℝ i (fun q : Cartesian.Space p m => family (κ,q)))
      (iteratedFDeriv ℝ i (@Cartesian.metricTensor p m)) (𝓝 0) K := by
  have hf : ContDiffOn ℝ i (@family p m) {z | hopfQ z ≠ 0} :=
    (family_contDiffOn p m).of_le (by simp)
  have he : ∀ᶠ κ : ℝ in 𝓝 0, ∀ q : Cartesian.Space p m,
      (κ,q) ∈ {z | hopfQ z ≠ 0} →
        (fun q : Cartesian.Space p m => family (κ,q)) q = family (κ,q) :=
    Eventually.of_forall (fun κ q _ => rfl)
  have h := hf.tendstoUniformlyOn_iteratedFDeriv_slice (family_domain_open p m) hK
    (a₀ := (0 : ℝ)) (fun q hq => by simp) le_rfl he
  have hz : (fun q : Cartesian.Space p m => family (0,q)) = Cartesian.metricTensor :=
    funext family_zero
  rwa [hz] at h

 theorem kappa_tendsto_zero : Tendsto Compact.κ atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
  unfold Compact.κ
  simpa only [neg_div] using h

 theorem family_caps_smooth_limit {p m : ℕ} (i : ℕ) {K : Set (Cartesian.Space p m)}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun S : ℝ => iteratedFDeriv ℝ i
        (fun q : Cartesian.Space p m => family (Compact.κ S,q)))
      (iteratedFDeriv ℝ i (@Cartesian.metricTensor p m)) atTop K := by
  intro u hu
  exact kappa_tendsto_zero (family_smooth_limit i hK u hu)

#print axioms family_smooth_limit
#print axioms kappa_tendsto_zero
#print axioms family_caps_smooth_limit

end
end RicciVerification.Pointed
