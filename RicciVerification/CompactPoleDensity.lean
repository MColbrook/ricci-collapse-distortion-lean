module

public import RicciVerification.CompactCharts
public import Mathlib.Topology.Algebra.Order.Field

/-! Density of the actual two-pole complement of the canonical compact
manifold, proved through genuine smooth meridian curves at both poles. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped BigOperators ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

def unitDirection (p : ℕ) : Cartesian.RoundSphere p :=
  ⟨PiLp.single 2 (0 : Fin (p + 1)) (1 : ℝ), by
    simpa only [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

theorem pole_eq_latitude_zero {p : ℕ} (q : PoleSphere p) (h : (q : PoleAmbient p) 0 = 1) :
    q = latitudeSphere 1 (0, unitDirection p) := by
  have ht := pole_height_sq_add_tail_norm_sq q
  rw [h] at ht
  have hn : ‖poleTail p (q : PoleAmbient p)‖ = 0 := by nlinarith [norm_nonneg (poleTail p (q : PoleAmbient p))]
  have hz := norm_eq_zero.mp hn
  apply Subtype.ext
  change (q : PoleAmbient p) = latitudeMap 1 (0, (unitDirection p : Cartesian.AngularAmbient p))
  rw [← poleAssemble_tail (q : PoleAmbient p), h, hz]
  simp [latitudeMap, θ]

theorem pole_eq_latitude_pi {p : ℕ} (q : PoleSphere p) (h : (q : PoleAmbient p) 0 = -1) :
    q = latitudeSphere 1 (Real.pi, unitDirection p) := by
  have ht := pole_height_sq_add_tail_norm_sq q
  rw [h] at ht
  have hn : ‖poleTail p (q : PoleAmbient p)‖ = 0 := by nlinarith [norm_nonneg (poleTail p (q : PoleAmbient p))]
  have hz := norm_eq_zero.mp hn
  apply Subtype.ext
  change (q : PoleAmbient p) = latitudeMap 1 (Real.pi, (unitDirection p : Cartesian.AngularAmbient p))
  rw [← poleAssemble_tail (q : PoleAmbient p), h, hz]
  simp [latitudeMap, θ]

theorem meridianSphereMap_away {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (a : MeridianDomain p m) (hs : a.1.1 ∈ Set.Ioo 0 (Real.pi * S)) :
    AwayFromPoles (meridianSphereMap S a) := by
  have hsin := meridian_sin_pos hS hs
  have hsq := Real.sin_sq_add_cos_sq (θ S a.1.1)
  change -1 < Real.cos (θ S a.1.1) ∧ Real.cos (θ S a.1.1) < 1
  constructor <;> nlinarith

def poleApproach {p m : ℕ} (z : HopfSphere m) (t : ℝ) : Manifold p m :=
  meridianSphereMap 1 ((t, z), unitDirection p)

theorem poleApproach_continuous {p m : ℕ} (z : HopfSphere m) :
    Continuous (@poleApproach p m z) := by
  have hparam : ContMDiff 𝓘(ℝ, ℝ) (meridianModel p m) ∞
      (fun t : ℝ => ((t, z), unitDirection p)) :=
    (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
  exact ((meridianSphereMap_contMDiff p m 1).comp hparam).continuous

theorem awayFromPoles_dense (p m : ℕ) : Dense {q : Manifold p m | AwayFromPoles q} := by
  intro q
  have hb := pole_height_bounds q.1
  by_cases hAway : AwayFromPoles q
  · exact subset_closure hAway
  · by_cases hPlus : (q.1 : PoleAmbient p) 0 = 1
    · have hq : poleApproach q.2 0 = q := by
        apply Prod.ext
        · exact (pole_eq_latitude_zero q.1 hPlus).symm
        · rfl
      have hlim : Tendsto (@poleApproach p m q.2) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
        rw [← hq]
        exact (poleApproach_continuous q.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t ht0 htπ
      exact meridianSphereMap_away (by norm_num : (0 : ℝ) < 1)
        ((t, q.2), unitDirection p) (by simpa using And.intro ht0 htπ)
    · have hMinus : (q.1 : PoleAmbient p) 0 = -1 := by
        have hu : (q.1 : PoleAmbient p) 0 < 1 := lt_of_le_of_ne hb.2 hPlus
        by_contra hn
        have hl : -1 < (q.1 : PoleAmbient p) 0 := lt_of_le_of_ne hb.1 (Ne.symm hn)
        exact hAway ⟨hl, hu⟩
      have hq : poleApproach q.2 Real.pi = q := by
        apply Prod.ext
        · exact (pole_eq_latitude_pi q.1 hMinus).symm
        · rfl
      have hlim : Tendsto (@poleApproach p m q.2) (𝓝[<] Real.pi) (𝓝 q) := by
        rw [← hq]
        exact (poleApproach_continuous q.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)] with t htπ ht0
      exact meridianSphereMap_away (by norm_num : (0 : ℝ) < 1)
        ((t, q.2), unitDirection p) (by simpa using And.intro ht0 htπ)

#print axioms meridianSphereMap_away
#print axioms awayFromPoles_dense

end
end RicciVerification.Compact
