module

public import RicciVerification.GrushinPush

/-! Explicit quantitative triangle straightening.
The asymmetric gauge is adapted from the canonical Tau Ceti polygon
isotopy construction: Copyright (c) 2026 The Tau Ceti contributors;
Apache-2.0, TauCeti.Geometry.Polygon.AmbientIsotopy, Frame.gauge.
This module supplies actual two-sided metric bounds for its final push.
The finite moves and their recursive assembly for Wu's R^3 embedding
are further obligations, not assumptions of an asserted embedding. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin.Wu
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The adapted sublinear gauge of a thickened triangle. -/
def triangleGauge (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ε : ℝ) (w : E) : ℝ :=
  |f w|+max ((1-ε)*g w) (-g w/ε)+‖P w‖/ε

@[simp] theorem triangleGauge_zero (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ε : ℝ) :
    triangleGauge f g P ε 0=0 := by simp [triangleGauge]

/-- These explicit gauges are genuinely globally Lipschitz. -/
theorem triangleGauge_lipschitz (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ε : ℝ) :
    ∃ K : NNReal, LipschitzWith K (triangleGauge f g P ε) := by
  have hf : LipschitzWith ‖f‖₊ (fun w => |f w|) := by
    simpa only [Real.norm_eq_abs] using f.lipschitzWith.norm
  have hg1 : LipschitzWith ‖((1-ε)•g)‖₊ (fun w => (1-ε)*g w) := by
    change LipschitzWith _ (fun w => ((1-ε)•g) w)
    exact ((1-ε)•g).lipschitzWith
  have hg2 : LipschitzWith ‖((-1/ε)•g)‖₊ (fun w => -g w/ε) := by
    convert ((-1/ε)•g).lipschitzWith using 1
    funext w
    change -g w/ε=(-1/ε)*g w
    ring
  have hP : LipschitzWith ‖P‖₊ (fun w => ‖P w‖) := P.lipschitzWith.norm
  let c : ℝ →L[ℝ] ℝ := (1/ε)•ContinuousLinearMap.id ℝ ℝ
  have hPc : LipschitzWith (‖c‖₊*‖P‖₊) (fun w => ‖P w‖/ε) := by
    convert c.lipschitzWith.comp hP using 1
    funext w
    change ‖P w‖/ε=(1/ε)*‖P w‖
    ring
  have hall := (hf.add (hg1.max hg2)).add hPc
  refine ⟨‖f‖₊+max ‖((1-ε)•g)‖₊ ‖((-1/ε)•g)‖₊+‖c‖₊*‖P‖₊,
    LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simpa only [triangleGauge,Real.dist_eq,dist_eq_norm] using hall.dist_le_mul x y

/-- The gauge is nonnegative for the finite straightening parameters. -/
theorem triangleGauge_nonneg (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) (w : E) : 0≤triangleGauge f g P ε w := by
  have hm : 0≤max ((1-ε)*g w) (-g w/ε) := by
    rcases le_total 0 (g w) with hg | hg
    · exact le_max_of_le_left (mul_nonneg (by linarith) hg)
    · exact le_max_of_le_right (div_nonneg (by linarith) hε.le)
  exact add_nonneg (add_nonneg (abs_nonneg _) hm) (div_nonneg (norm_nonneg _) hε.le)

/-- Subadditivity follows from the actual scalar and norm triangle inequalities. -/
theorem triangleGauge_add_le (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (w w' : E) :
    triangleGauge f g P ε (w+w') ≤ triangleGauge f g P ε w+triangleGauge f g P ε w' := by
  have h1 : |f (w+w')|≤|f w|+|f w'| := by rw [map_add]; exact abs_add_le _ _
  have h2 : max ((1-ε)*g (w+w')) (-g (w+w')/ε) ≤
      max ((1-ε)*g w) (-g w/ε)+max ((1-ε)*g w') (-g w'/ε) := by
    rw [map_add,mul_add,neg_add,add_div]
    exact max_add_add_le_max_add_max
  have h3 : ‖P (w+w')‖/ε ≤ ‖P w‖/ε+‖P w'‖/ε := by
    rw [← add_div,map_add]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hε.le
  unfold triangleGauge
  linarith

/-- Positive homogeneity holds on the actual finite-dimensional gauge. -/
theorem triangleGauge_smul (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ε : ℝ)
    {r : ℝ} (hr : 0≤r) (w : E) :
    triangleGauge f g P ε (r•w)=r*triangleGauge f g P ε w := by
  simp only [triangleGauge,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg hr,
    abs_mul,abs_of_nonneg hr]
  rw [show (1-ε)*(r*g w)=r*((1-ε)*g w) by ring,
    show -(r*g w)/ε=r*(-g w/ε) by ring,← mul_max_of_nonneg _ _ hr]
  ring

/-- The new vertex lies strictly inside the supported gauge neighbourhood. -/
theorem triangleGauge_vertex (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) :
    triangleGauge f g P ε v=1-ε := by
  have hm : -1/ε ≤ 1-ε := by
    have hi : -1/ε<0 := div_neg_of_neg_of_pos (by norm_num) hε
    linarith
  simp only [triangleGauge,hf,hg,hP,abs_zero,mul_one,norm_zero,zero_div,zero_add,
    add_zero,neg_mul,max_eq_left hm]

/-- The old edge is bent into the actual two straight sides of the triangle. -/
theorem trianglePush_axis (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (ε : ℝ)
    {a : E} (hf : f a=1) (hg : g a=0) (hP : P a=0)
    (v : E) (s : ℝ) (hs : |s|≤1) :
    push (triangleGauge f g P ε) v (s•a)=(1-|s|)•v+s•a := by
  have he : triangleGauge f g P ε (s•a)=|s| := by
    simp [triangleGauge,map_smul,hf,hg,hP,Real.norm_eq_abs]
  simp only [push,pushWeight,he,max_eq_left (sub_nonneg.mpr hs)]

/-- This actual supported triangle bend is bilipschitz with a finite constant. -/
theorem trianglePush_bilipschitz (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) :
    ∃ C : ℝ, 1≤C ∧ ∀ x y,
      dist (push (triangleGauge f g P ε) v x) (push (triangleGauge f g P ε) v y) ≤ C*dist x y ∧
      dist x y ≤ C*dist (push (triangleGauge f g P ε) v x) (push (triangleGauge f g P ε) v y) := by
  obtain ⟨K,hK⟩ := triangleGauge_lipschitz f g P ε
  have hv : triangleGauge f g P ε v<1 := by rw [triangleGauge_vertex f g P hε hε1 hf hg hP]; linarith
  let C := (K : ℝ)*‖v‖+1+(1+(K : ℝ)*‖v‖/(1-triangleGauge f g P ε v))
  have hc1 : 0≤(K : ℝ)*‖v‖ := mul_nonneg K.property (norm_nonneg _)
  have hc2 : 0≤(K : ℝ)*‖v‖/(1-triangleGauge f g P ε v) := div_nonneg hc1 (sub_pos.mpr hv).le
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro x y
  constructor
  · have hh := push_dist_upper hK v x y
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg
  · have hh := push_inverse_dist_bound hK (triangleGauge_zero f g P ε)
      (triangleGauge_add_le f g P hε) (fun r hr a => triangleGauge_smul f g P ε hr a) v hv x y
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg

end
end RicciVerification.Grushin.Wu
