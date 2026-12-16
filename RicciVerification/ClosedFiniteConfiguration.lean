module

public import RicciVerification.PointedFiniteTransfer
public import RicciVerification.CompactNormalizedGH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual finite pole images in the diameter-normalized closed metrics.
The configuration is the image of the whole literal source word-ball set
under its proved native chart. Distances below always display the actual
normalized path metric. One positive scale controls all pairs uniformly;
no finite-set obstruction is assumed by this transport component. -/
@[expose] public section
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Closed
noncomputable section

abbrev OpenConfiguration (p m n : ℕ) :=
    {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      q=LatticeData.dilatedPoint p n h}

 def configuration (p m n : ℕ) (hn : 2 ≤ n) : Set (Compact.Manifold p m) :=
    Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) ''
      {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
        q=LatticeData.dilatedPoint p n h}

 def fromOpen {p m n : ℕ} (hn : 2 ≤ n) (x : OpenConfiguration p m n) :
    configuration p m n hn :=
    ⟨Pointed.sphereMap p m (Pointed.growingCap n) (Pointed.growingCap_pos hn) x.val,
      x.val,x.property,rfl⟩

 def normalizedDistance {p m n : ℕ} (hn : 2 ≤ n) (x y : configuration p m n hn) : ℝ :=
    @dist (Compact.Manifold p m)
      (Compact.normalizedMetricSpace p m (Pointed.growingCap n) (Pointed.growingCap_pos hn)).toDist
      x.val y.val

 theorem configuration_finite {p m n : ℕ} (hm : m=1 ∨ m=2) (hn : 2 ≤ n) :
    (configuration p m n hn).Finite :=
  (LatticeData.source_finite_cardinality_growth (p := p) hm hn).1.image _

 theorem configuration_in_pole {p m n : ℕ} (hn : 2 ≤ n)
    (x : configuration p m n hn) : x.val.1=(Pointed.sphereBasepoint p m).1 := by
  obtain ⟨q,hq,he⟩ := x.property
  rw [← he]
  exact Pointed.source_configuration_maps_to_pole hn q hq

 theorem fromOpen_eventually_injective {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n, Function.Injective (@fromOpen p m n hn) := by
  filter_upwards [Pointed.source_configuration_eventually_sphereMap_injOn hp hm] with n hN
  intro hn x y h
  apply Subtype.ext
  exact hN hn x.property y.property (congrArg Subtype.val h)

/-- Actual normalization changes the common scale, not the distortion. -/
 theorem normalized_configuration_eventually_bounds {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∃ b : ℝ, 0 < b ∧ ∀ x y : OpenConfiguration p m n,
        b*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val ≤
            normalizedDistance hn (fromOpen hn x) (fromOpen hn y) ∧
          normalizedDistance hn (fromOpen hn x) (fromOpen hn y) ≤
            2*b*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val := by
  filter_upwards [Pointed.source_configuration_eventually_embedding_distortion hp hm
    (by norm_num : (1 : ℝ)<2)] with n hN
  intro hn
  obtain ⟨f,b,hb,hf,_,hmap⟩ := hN hn
  let diam : ℝ := Compact.compactDiameter (p := p) (m := m) (Pointed.growingCap_pos hn)
  have hdiam : 0 < diam := Compact.compactDiameter_pos (Pointed.growingCap_pos hn)
  refine ⟨b/diam,div_pos hb hdiam,?_⟩
  intro x y
  have hd := hmap x y
  rw [hf x,hf y] at hd
  change b*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val ≤
      Compact.compactDistance (Pointed.growingCap_pos hn) (fromOpen hn x).val (fromOpen hn y).val ∧
    Compact.compactDistance (Pointed.growingCap_pos hn) (fromOpen hn x).val (fromOpen hn y).val ≤
      2*b*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val at hd
  change b/diam*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val ≤
      Compact.compactDistance (Pointed.growingCap_pos hn) (fromOpen hn x).val (fromOpen hn y).val/diam ∧
    Compact.compactDistance (Pointed.growingCap_pos hn) (fromOpen hn x).val (fromOpen hn y).val/diam ≤
      2*(b/diam)*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val
  constructor
  · convert div_le_div_of_nonneg_right hd.1 hdiam.le using 1 <;> ring
  · convert div_le_div_of_nonneg_right hd.2 hdiam.le using 1 <;> ring

/-- Every embedding of the actual finite closed image pulls back to the
literal source configuration with only an absolute factor2 in distortion.
The threshold and positive geometric scale are fixed before the target. -/
 theorem normalized_embedding_eventually_pullback {p m : ℕ}
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ∃ b : ℝ, 0 < b ∧
      ∀ (E : Type*) [NormedAddCommGroup E] (f : configuration p m n hn → E)
        (D a : ℝ), 0 ≤ D → 0 < a →
        (∀ x y, a*normalizedDistance hn x y ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ D*a*normalizedDistance hn x y) →
        ∀ x y : OpenConfiguration p m n,
          (a*b)*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val ≤
              ‖f (fromOpen hn y)-f (fromOpen hn x)‖ ∧
            ‖f (fromOpen hn y)-f (fromOpen hn x)‖ ≤
              (2*D)*(a*b)*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val := by
  filter_upwards [normalized_configuration_eventually_bounds hp hm] with n hN
  intro hn
  obtain ⟨b,hb,hgeo⟩ := hN hn
  refine ⟨b,hb,?_⟩
  intro E _ f D a hD ha hmap x y
  have hg := hgeo x y
  have hf := hmap (fromOpen hn x) (fromOpen hn y)
  constructor
  · calc
      _ = a*(b*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val) := by ring
      _ ≤ a*normalizedDistance hn (fromOpen hn x) (fromOpen hn y) :=
        mul_le_mul_of_nonneg_left hg.1 ha.le
      _ ≤ _ := hf.1
  · calc
      _ ≤ D*a*normalizedDistance hn (fromOpen hn x) (fromOpen hn y) := hf.2
      _ ≤ D*a*(2*b*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val) :=
        mul_le_mul_of_nonneg_left hg.2 (mul_nonneg hD ha.le)
      _ = _ := by ring

#print axioms configuration_finite
#print axioms configuration_in_pole
#print axioms fromOpen_eventually_injective
#print axioms normalized_configuration_eventually_bounds
#print axioms normalized_embedding_eventually_pullback

end
end RicciVerification.Closed
