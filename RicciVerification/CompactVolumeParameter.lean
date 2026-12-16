module

public import RicciVerification.SmallVolumeParameter
public import RicciVerification.CompactBallVolume
public import RicciVerification.PointedGrowingScalarBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual small-volume parameter selection for the normalized closed
metrics. For every sufficiently small v, one actual natural n is beyond
any fixed threshold, its cap is exactly S=n^32, every actual open unit
ball has canonical volume at least2v, and logn retains the required
log(1/v) rate. This supplies only the volume/parameter ingredient of
Corollary5.3; its finite embedding lower bounds are proved separately. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Compact
noncomputable section

 theorem normalizedUnitBallVolume_parameter_selection {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) (N : ℕ) :
    ∃ v0 : ℝ, 0 < v0 ∧ v0 ≤ 1 ∧ ∀ v : ℝ, 0 < v → v < v0 →
      ∃ n : ℕ, ∃ hn : 2 ≤ n, N ≤ n ∧
        Real.log (1/v)/(64*((p+2*m+2 : ℕ) : ℝ)) ≤ Real.log (n : ℝ) ∧
        ∀ o : Manifold p m, 2*v ≤ normalizedUnitBallVolume p m
          (Pointed.growingCap n) (Pointed.growingCap_pos hn) o := by
  have hk : 0 < 32*(p+2*m+2) := by omega
  obtain ⟨v0,hv0,hv01,hselect⟩ := Geometry.small_volume_parameter_selection
    (N := N) hk (volumeLowerConstant_pos p m)
  refine ⟨v0,hv0,hv01,?_⟩
  intro v hv hvsmall
  obtain ⟨n,hnN,hn2,hvol,hlog⟩ := hselect v hv hvsmall
  refine ⟨n,hn2,hnN,?_,?_⟩
  · convert hlog using 1 <;> push_cast <;> ring
  · intro o
    have hb := normalizedUnitBallVolume_lower (Pointed.growingCap_sufficient hn2) hp hm o
    have hid : (Pointed.growingCap n)^(p+2*m+2) = (n : ℝ)^(32*(p+2*m+2)) := by
      rw [Pointed.growingCap,← pow_mul]
    rw [hid] at hb
    exact hvol.trans hb

#print axioms normalizedUnitBallVolume_parameter_selection

end
end RicciVerification.Compact
