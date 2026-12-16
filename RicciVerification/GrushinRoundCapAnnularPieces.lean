module

public import RicciVerification.GrushinRoundCapDirection

/-! Absolute Euclidean bounds on the two outermost radial pieces of the
actual filled cap. The boundary radius1/49 satisfies BOTH refinement
formulas. Canonical round-to-square bounds are reused with the exact
pi/4 isometry; no derivative or native computation is trusted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem crossSpace_dist_smul (c : ℝ) (x y : CrossSpace) :
    dist (c • x) (c • y)=|c| * dist x y := by
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,←dist_eq_norm]

 theorem markedCrossMap_bilateral {x y : CrossSpace}
    (hx : ‖x‖∈Icc (1/49 : ℝ) 1) (hy : ‖y‖∈Icc (1/49 : ℝ) 1) :
    dist (markedCrossMap x) (markedCrossMap y)≤29400*dist x y ∧
      dist x y≤29400*dist (markedCrossMap x) (markedCrossMap y) := by
  have hcx : cornerRotation x∈roundCrossAnnulus := by
    change ‖cornerRotation x‖∈Icc (1/49 : ℝ) 1
    rwa [cornerRotation_norm]
  have hcy : cornerRotation y∈roundCrossAnnulus := by
    change ‖cornerRotation y‖∈Icc (1/49 : ℝ) 1
    rwa [cornerRotation_norm]
  constructor
  · have h := roundToSquare_dist_le hcx hcy
    rw [cornerRotation_dist] at h
    exact h
  · have h := squareToRound_dist_le (roundToSquare_mem hcx) (roundToSquare_mem hcy)
    rw [squareToRound_roundToSquare hcx,squareToRound_roundToSquare hcy,cornerRotation_dist] at h
    change dist x y≤29400*dist (roundToSquare (cornerRotation x)) (roundToSquare (cornerRotation y))
    nlinarith only [h,dist_nonneg (x:=roundToSquare (cornerRotation x)) (y:=roundToSquare (cornerRotation y))]

 theorem roundSolidCapProfile_inner_closed (x : CrossSpace) (hx : ‖x‖≤1) (hr : ‖x‖≤(1/49 : ℝ)) :
    roundSolidCapProfile x hx=(1/7 : ℝ) •
      roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr) := by
  by_cases ht : ‖x‖<(1/49 : ℝ)
  · exact roundSolidCapProfile_inner x hx ht
  · have he : ‖x‖=(1/49 : ℝ) := le_antisymm hr (le_of_not_gt ht)
    have hn : ‖(49 : ℝ) • x‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49),he]
      norm_num
    have hg : crossGauge (roundSolidCapProfile x hx)=(3/7 : ℝ) := by
      rw [roundSolidCapProfile_gauge_leaf x hx he.ge,he]
      norm_num [squareRadius]
    have hg49 : crossGauge (roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr))=3 := by
      rw [roundSolidCapProfile_gauge_leaf _ _ (by rw [hn];norm_num),hn]
      norm_num [squareRadius]
    calc
      roundSolidCapProfile x hx=(3/7 : ℝ) • crossGaugeDirection (cornerRotation x) := by
        rw [roundSolidCapProfile_ray x hx,hg]
      _=(1/7 : ℝ) • roundSolidCapProfile ((49 : ℝ) • x) (roundSolidCap_scaled_norm x hr) := by
        rw [roundSolidCapProfile_ray _ _,hg49,cornerRotation_smul,
          crossGaugeDirection_smul_pos _ (by norm_num),smul_smul]
        norm_num

 theorem roundSolidCapProfile_inner_annular (x : CrossSpace) (hx : ‖x‖≤1)
    (hlo : (1/2401 : ℝ)≤‖x‖) (hhi : ‖x‖≤(1/49 : ℝ)) :
    roundSolidCapProfile x hx=(1/7 : ℝ) • markedCrossMap ((49 : ℝ) • x) := by
  rw [roundSolidCapProfile_inner_closed x hx hhi,roundSolidCapProfile_leaf]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
  linarith only [hlo]

 theorem roundSolidCapProfile_outer_bilateral (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hxl : (1/49 : ℝ)≤‖x‖) (hyl : (1/49 : ℝ)≤‖y‖) :
    dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)≤205800*dist x y ∧
      dist x y≤205800*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := by
  rw [roundSolidCapProfile_leaf x hx hxl,roundSolidCapProfile_leaf y hy hyl]
  have h := markedCrossMap_bilateral ⟨hxl,hx⟩ ⟨hyl,hy⟩
  constructor <;> nlinarith only [h.1,h.2,dist_nonneg (x:=x) (y:=y),
    dist_nonneg (x:=markedCrossMap x) (y:=markedCrossMap y)]

 theorem roundSolidCapProfile_inner_bilateral (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hxl : (1/2401 : ℝ)≤‖x‖) (hyl : (1/2401 : ℝ)≤‖y‖)
    (hxu : ‖x‖≤(1/49 : ℝ)) (hyu : ‖y‖≤(1/49 : ℝ)) :
    dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)≤205800*dist x y ∧
      dist x y≤205800*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := by
  have hxn : ‖(49 : ℝ) • x‖=49*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
  have hyn : ‖(49 : ℝ) • y‖=49*‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<49)]
  have hxs : ‖(49 : ℝ) • x‖∈Icc (1/49 : ℝ) 1 := by
    rw [hxn];constructor <;> linarith only [hxl,hxu]
  have hys : ‖(49 : ℝ) • y‖∈Icc (1/49 : ℝ) 1 := by
    rw [hyn];constructor <;> linarith only [hyl,hyu]
  have h := markedCrossMap_bilateral hxs hys
  simp only [crossSpace_dist_smul,abs_of_pos (by norm_num : (0 : ℝ)<49)] at h
  rw [roundSolidCapProfile_inner_annular x hx hxl hxu,
    roundSolidCapProfile_inner_annular y hy hyl hyu,crossSpace_dist_smul,
    abs_of_pos (by norm_num : (0 : ℝ)<1/7)]
  constructor <;> nlinarith only [h.1,h.2,
    dist_nonneg (x:=markedCrossMap ((49 : ℝ) • x)) (y:=markedCrossMap ((49 : ℝ) • y))]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.crossSpace_dist_smul
#print axioms RicciVerification.Grushin.Wu.markedCrossMap_bilateral
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_inner_closed
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_inner_annular
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_outer_bilateral
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_inner_bilateral
