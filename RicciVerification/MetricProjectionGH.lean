module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Generic normalization and genuine GH correspondence suppliers for
small-fibre projections. TauCeti's actual correspondence/gluing theorem
is reused under Apache-2.0; no GH-distortion relation is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal

namespace RicciVerification.Geometry
noncomputable section

 theorem normalized_discrepancy {d t L D E : ℝ} (hL : 0 < L) (hLD : L ≤ D)
    (hDE : D ≤ L + E) (hE : 0 ≤ E) (ht0 : 0 ≤ t) (htL : t ≤ L)
    (herror : |d - t| ≤ E) : |d / D - t / L| ≤ 2 * E / L := by
  have hD : 0 < D := hL.trans_le hLD
  have hdiff := abs_le.mp herror
  have hlo := mul_le_mul_of_nonneg_right hdiff.1 hL.le
  have hhi := mul_le_mul_of_nonneg_right hdiff.2 hL.le
  have htd0 : 0 ≤ t * (D - L) := mul_nonneg ht0 (sub_nonneg.mpr hLD)
  have htd : t * (D - L) ≤ E * L := by
    calc
      _ ≤ t * E := mul_le_mul_of_nonneg_left (by linarith) ht0
      _ ≤ L * E := mul_le_mul_of_nonneg_right htL hE
      _ = _ := mul_comm _ _
  have hELD := mul_le_mul_of_nonneg_left hLD hE
  have hED0 := mul_nonneg hE hD.le
  have hnum : |d * L - t * D| ≤ 2 * E * D := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have heq : d / D - t / L = (d * L - t * D) / (D * L) := by
    field_simp <;> ring
  calc
    |d / D - t / L| = |d * L - t * D| / (D * L) := by
      rw [heq, abs_div, abs_of_pos (mul_pos hD hL)]
    _ ≤ (2 * E * D) / (D * L) :=
      div_le_div_of_nonneg_right hnum (mul_pos hD hL).le
    _ = 2 * E / L := by field_simp <;> ring

 theorem surjective_gh_upper {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (f : X → Y) (hf : Function.Surjective f)
    {E : ℝ} (hE : 0 ≤ E)
    (herror : ∀ x x' : X, |dist x x' - dist (f x) (f x')| ≤ E) :
    GromovHausdorff.ghDist X Y ≤ E / 2 := by
  let R : Set (X × Y) := Function.graph f
  have hR : TauCeti.IsCorrespondence R := TauCeti.isCorrespondence_graph hf
  have hdist : TauCeti.distortion R ≤ ENNReal.ofReal E := by
    apply TauCeti.distortion_le_iff.mpr
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy'
    change f x = y at hxy
    change f x' = y' at hxy'
    subst y
    subst y'
    exact ENNReal.ofReal_le_ofReal (herror x x')
  have hGH := TauCeti.ghDist_le_toReal_distortion_div_two hR
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal hE] at hreal
  exact hGH.trans (div_le_div_of_nonneg_right hreal (by norm_num : (0 : ℝ) ≤ 2))

#print axioms normalized_discrepancy
#print axioms surjective_gh_upper

end
end RicciVerification.Geometry