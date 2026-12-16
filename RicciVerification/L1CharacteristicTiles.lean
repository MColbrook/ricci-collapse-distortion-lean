module

public import RicciVerification.L1IntrinsicOrder
public import RicciVerification.L1CharacteristicBump

/-! Genuine characteristic tiles and their separation. Images and height
coordinates use the actual global characteristic homeomorphism. Finite
grid insertions can therefore use proved disjointness and containment;
no tiling or graph-oscillation theorem is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set
open scoped NNReal
namespace RicciVerification.L1Endpoint
noncomputable section

def characteristicHeight (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x : ℝ) (w : ℝ × ℝ) : ℝ := ((intrinsicChartHomeomorph ψ hψ (x,0)).symm w).2

lemma intrinsicChart_height_shift (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z : ℝ) (st : ℝ × ℝ) :
    intrinsicChart ψ hψ (x,z) st = intrinsicChart ψ hψ (x,0) (st.1,z+st.2) := by
  simp only [intrinsicChart,zero_add]

lemma characteristicHeight_apply_chart (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z : ℝ) (st : ℝ × ℝ) :
    characteristicHeight ψ hψ x (intrinsicChart ψ hψ (x,z) st) = z+st.2 := by
  rw [intrinsicChart_height_shift]
  change ((intrinsicChartHomeomorph ψ hψ (x,0)).symm
    ((intrinsicChartHomeomorph ψ hψ (x,0)) (st.1,z+st.2))).2 = _
  rw [Homeomorph.symm_apply_apply]

/-- Actual open tile, with horizontal width W and initial vertical height H. -/
def characteristicTile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x W z H : ℝ) : Set (ℝ × ℝ) :=
  intrinsicChart ψ hψ (x,0) '' (Ioo (0 : ℝ) W ×ˢ Ioo z (z+H))

lemma mem_characteristicTile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x W z H : ℝ) (w : ℝ × ℝ) :
    w ∈ characteristicTile ψ hψ x W z H ↔
      w.1 ∈ Ioo x (x+W) ∧ characteristicHeight ψ hψ x w ∈ Ioo z (z+H) := by
  constructor
  · rintro ⟨st,hst,rfl⟩
    constructor
    · rw [intrinsicChart_fst]
      exact ⟨by linarith [hst.1.1],by linarith [hst.1.2]⟩
    · simpa only [characteristicHeight_apply_chart,zero_add] using hst.2
  · rintro ⟨hx,hz⟩
    refine ⟨(intrinsicChartHomeomorph ψ hψ (x,0)).symm w,⟨?_,hz⟩,?_⟩
    · change w.1-x ∈ Ioo (0 : ℝ) W
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · exact (intrinsicChartHomeomorph ψ hψ (x,0)).apply_symm_apply w

lemma characteristicTile_disjoint_horizontal (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x W z H x' W' z' H' : ℝ) (hx : x+W ≤ x') :
    Disjoint (characteristicTile ψ hψ x W z H) (characteristicTile ψ hψ x' W' z' H') := by
  apply Set.disjoint_left.2
  intro w hw hw'
  have h := (mem_characteristicTile ψ hψ x W z H w).1 hw
  have h' := (mem_characteristicTile ψ hψ x' W' z' H' w).1 hw'
  linarith [h.1.2,h'.1.1]

lemma characteristicTile_disjoint_vertical (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x W W' z H z' H' : ℝ) (hz : z+H ≤ z') :
    Disjoint (characteristicTile ψ hψ x W z H) (characteristicTile ψ hψ x W' z' H') := by
  apply Set.disjoint_left.2
  intro w hw hw'
  have h := (mem_characteristicTile ψ hψ x W z H w).1 hw
  have h' := (mem_characteristicTile ψ hψ x W' z' H' w).1 hw'
  linarith [h.2.2,h'.2.1]

/-- A complete vertical strip is the actual image of the strip under the
characteristic chart, when the true field vanishes on its two boundaries. -/
theorem characteristicTile_full_strip (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (h0 : ∀ x : ℝ, ψ (x,0) = 0)
    (h1 : ∀ x : ℝ, ψ (x,1) = 0) (x W : ℝ) :
    characteristicTile ψ hψ x W 0 1 = Ioo x (x+W) ×ˢ Ioo (0 : ℝ) 1 := by
  ext w
  constructor
  · rintro ⟨st,hst,rfl⟩
    constructor
    · rw [intrinsicChart_fst]
      exact ⟨by linarith [hst.1.1],by linarith [hst.1.2]⟩
    · simpa only [intrinsicChart,zero_add] using
        intrinsicFlow_preserves_strip ψ hψ h0 h1 x st.2 st.1
          (by simpa only [zero_add] using hst.2)
  · intro hw
    apply (mem_characteristicTile ψ hψ x W 0 1 w).2
    refine ⟨hw.1,?_⟩
    change (intrinsicFlow ψ hψ w (x-w.1)).2-0 ∈ Ioo (0 : ℝ) (0+1)
    simpa only [zero_add,sub_zero] using intrinsicFlow_preserves_strip ψ hψ h0 h1
      w.1 w.2 (x-w.1) hw.2

/-- Every nonzero point of the actual inserted bump lies in its true open
tile. The scales and original base support are discharged explicitly. -/
theorem characteristicBump_support_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z A W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    {β : ℝ × ℝ → ℝ} (hβ : Function.support β ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    Function.support (characteristicBump ψ hψ (x,z) A W H β) ⊆
      characteristicTile ψ hψ x W z H := by
  intro w hw
  let st := (intrinsicChartHomeomorph ψ hψ (x,z)).symm w
  have hround : intrinsicChart ψ hψ (x,z) st = w :=
    (intrinsicChartHomeomorph ψ hψ (x,z)).apply_symm_apply w
  have hb : β (st.1/W,st.2/H) ≠ 0 := by
    intro hh
    apply hw
    change A*β (st.1/W,st.2/H) = 0
    rw [hh,mul_zero]
  have hs := hβ hb
  have hs1 : 0 < st.1 ∧ st.1 < W := by
    constructor
    · simpa only [zero_mul] using (lt_div_iff₀ hW).1 hs.1.1
    · simpa only [one_mul] using (div_lt_iff₀ hW).1 hs.1.2
  have hs2 : 0 < st.2 ∧ st.2 < H := by
    constructor
    · simpa only [zero_mul] using (lt_div_iff₀ hH).1 hs.2.1
    · simpa only [one_mul] using (div_lt_iff₀ hH).1 hs.2.2
  apply (mem_characteristicTile ψ hψ x W z H w).2
  rw [← hround,intrinsicChart_fst,characteristicHeight_apply_chart]
  exact ⟨⟨by linarith [hs1.1],by linarith [hs1.2]⟩,
    ⟨by linarith [hs2.1],by linarith [hs2.2]⟩⟩

#print axioms characteristicTile_disjoint_horizontal
#print axioms characteristicTile_disjoint_vertical
#print axioms characteristicTile_full_strip
#print axioms characteristicBump_support_tile

end
end RicciVerification.L1Endpoint
