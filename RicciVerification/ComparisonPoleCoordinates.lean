module

public import RicciVerification.ComparisonPolarMetric
public import RicciVerification.CompactCharts
import Mathlib.Tactic.Linarith

/-! Global injectivity and exact image of the actual open meridian chart.
The two omitted points will be handled by measure nullity in the volume
argument. Invertibility of the differential is not used as a substitute
for global injectivity. The coverage proof reuses the actual arccos chart
constructed in CompactCharts. -/
@[expose] public section
open Bundle TauCeti.Manifold Set
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000
namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.angularDimension Compact.hopfDimension

 theorem pole_angle_mem {S : ℝ} (hS : 0<S) (s : Compact.meridianInterval S) :
    Compact.θ S s ∈ Ioo 0 Real.pi := by
  constructor
  · exact mul_pos (inv_pos.mpr hS) s.property.1
  · change S⁻¹*(s : ℝ)<Real.pi
    calc
      _ < S⁻¹*(Real.pi*S) := mul_lt_mul_of_pos_left s.property.2 (inv_pos.mpr hS)
      _ = Real.pi*(S⁻¹*S) := by ring
      _ = Real.pi := by rw [inv_mul_cancel₀ hS.ne',mul_one]

 theorem poleMap_height {S : ℝ} {p : ℕ} (a : PolePolar S p) :
    (poleMap a : Compact.PoleAmbient p) 0 = Real.cos (Compact.θ S a.1) := rfl

 theorem poleMap_injective {S : ℝ} {p : ℕ} (hS : 0<S) :
    Function.Injective (@poleMap S p) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ heq
  have hcos := congrArg (fun q : PoleSphere p => (q : Compact.PoleAmbient p) 0) heq
  rw [poleMap_height,poleMap_height] at hcos
  have hs := pole_angle_mem hS s
  have ht := pole_angle_mem hS t
  have hθ := Real.strictAntiOn_cos.injOn ⟨hs.1.le,hs.2.le⟩ ⟨ht.1.le,ht.2.le⟩ hcos
  have hst : s=t := by
    apply Subtype.ext
    exact mul_left_cancel₀ (inv_ne_zero hS.ne') hθ
  cases hst
  have huv : u=v := by
    apply Subtype.ext
    ext i
    have h := congrArg (fun q : PoleSphere p => (q : Compact.PoleAmbient p) i.succ) heq
    change Real.sin (Compact.θ S s)*(u : Cartesian.AngularAmbient p) i =
      Real.sin (Compact.θ S s)*(v : Cartesian.AngularAmbient p) i at h
    exact mul_left_cancel₀ (Compact.meridian_sin_pos hS s.property).ne' h
  cases huv
  rfl

 theorem poleMap_range {S : ℝ} {p : ℕ} (hS : 0<S) :
    Set.range (@poleMap S p) =
      {q : PoleSphere p | -1<(q : Compact.PoleAmbient p) 0 ∧ (q : Compact.PoleAmbient p) 0<1} := by
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    rw [Set.mem_setOf_eq,poleMap_height]
    have ht := pole_angle_mem hS a.1
    constructor
    · have h := Real.strictAntiOn_cos ⟨ht.1.le,ht.2.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ ht.2
      simpa only [Real.cos_pi] using h
    · have h := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1
      simpa only [Real.cos_zero] using h
  · intro hq
    let z : Compact.HopfSphere 0 :=
      ⟨PiLp.single 2 (0 : Fin (0+1)) (1 : ℂ),by
        simp only [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩
    obtain ⟨a,ha,heq⟩ := Compact.meridianSphereMap_covers_awayFromPoles hS (q,z) hq
    refine ⟨(⟨a.1.1,ha⟩,a.2),?_⟩
    exact congrArg Prod.fst heq

end
end RicciVerification.Comparison

#print axioms RicciVerification.Comparison.pole_angle_mem
#print axioms RicciVerification.Comparison.poleMap_height
#print axioms RicciVerification.Comparison.poleMap_injective
#print axioms RicciVerification.Comparison.poleMap_range
