module

public import RicciVerification.L1FlowJacobian
public import RicciVerification.L1IntrinsicDerivative
public import RicciVerification.L1CharacteristicTiles

/-! True oscillation bounds on genuine characteristic tiles. The two
legs are actual flow curves and actual vertical segments. Canonical
mean-value estimates and the proved flow Lipschitz bound control them;
no oscillation conclusion is stored in chart or graph data. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graph_function_vertical_variation (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    {Z : ℝ} (hz : ∀ q, |graphVerticalDerivative f q| ≤ Z) (x z z' : ℝ) :
    |f (x,z)-f (x,z')| ≤ Z*|z-z'| := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => f (x,r)) (graphVerticalDerivative f (x,t)) t := by
    exact (hf (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun r : ℝ => f (x,r))
    (f' := fun r => graphVerticalDerivative f (x,r))
    (fun r _ => (hd r).hasDerivWithinAt)
    (fun r _ => by simpa only [Real.norm_eq_abs] using hz (x,r))
    convex_univ (mem_univ z') (mem_univ z)
  simpa only [Real.norm_eq_abs] using hh

lemma graph_function_flow_variation (ψ f : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hf : Differentiable ℝ f) {I : ℝ}
    (hi : ∀ q, |graphIntrinsicDerivative ψ f q| ≤ I) (q : ℝ × ℝ) (s s' : ℝ) :
    |f (intrinsicFlow ψ hψ q s)-f (intrinsicFlow ψ hψ q s')| ≤ I*|s-s'| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (f := fun r : ℝ => f (intrinsicFlow ψ hψ q r))
    (f' := fun r => graphIntrinsicDerivative ψ f (intrinsicFlow ψ hψ q r))
    (fun r _ => (graphIntrinsicDerivative_along_flow hψ q r (hf _)).hasDerivWithinAt)
    (fun r _ => by simpa only [Real.norm_eq_abs] using hi (intrinsicFlow ψ hψ q r))
    convex_univ (mem_univ s') (mem_univ s)
  simpa only [Real.norm_eq_abs] using hh

lemma intrinsicChart_vertical_variation (ψ f : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hf : Differentiable ℝ f) {Z : ℝ}
    (hZ : 0 ≤ Z) (hz : ∀ q, |graphVerticalDerivative f q| ≤ Z)
    (q : ℝ × ℝ) (s t t' : ℝ) (hsize : (K : ℝ)*|s| ≤ Real.log 2) :
    |f (intrinsicChart ψ hψ q (s,t))-f (intrinsicChart ψ hψ q (s,t'))| ≤ 2*Z*|t-t'| := by
  have he (v : ℝ) : intrinsicChart ψ hψ q (s,v) =
      (q.1+s,verticalFlow ψ hψ q.1 s (q.2+v)) := by
    apply Prod.ext
    · exact intrinsicFlow_fst ψ hψ (q.1,q.2+v) s
    · rfl
  rw [he,he]
  have hh := (verticalFlow_lipschitz ψ hψ q.1 s).dist_le_mul (q.2+t) (q.2+t')
  have he2 : Real.exp ((K : ℝ)*|s|) ≤ 2 :=
    (Real.exp_le_exp.mpr hsize).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))
  have hv : |verticalFlow ψ hψ q.1 s (q.2+t)-verticalFlow ψ hψ q.1 s (q.2+t')| ≤ 2*|t-t'| := by
    have hb := hh.trans (mul_le_mul_of_nonneg_right he2 (dist_nonneg : 0 ≤ dist (q.2+t) (q.2+t')))
    simpa only [Real.dist_eq,add_sub_add_left_eq_sub] using hb
  exact (graph_function_vertical_variation f hf hz (q.1+s) _ _).trans
    ((mul_le_mul_of_nonneg_left hv hZ).trans_eq (by ring))

/-- Actual oscillation over the full true tile, measured by actual
intrinsic and vertical derivatives of f. -/
theorem characteristicTile_function_oscillation (ψ f : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hf : Differentiable ℝ f) {I Z W H : ℝ}
    (hI : 0 ≤ I) (hZ : 0 ≤ Z) (hW : 0 < W) (hH : 0 < H)
    (hi : ∀ q, |graphIntrinsicDerivative ψ f q| ≤ I)
    (hz : ∀ q, |graphVerticalDerivative f q| ≤ Z)
    (hsize : (K : ℝ)*W ≤ Real.log 2) (x z : ℝ)
    {w w' : ℝ × ℝ} (hw : w ∈ characteristicTile ψ hψ x W z H)
    (hw' : w' ∈ characteristicTile ψ hψ x W z H) :
    |f w-f w'| ≤ I*W+2*Z*H := by
  obtain ⟨st,hst,rfl⟩ := hw
  obtain ⟨st',hst',rfl⟩ := hw'
  have hs : |st.1-st'.1| ≤ W := by
    rw [abs_le]
    constructor <;> linarith [hst.1.1,hst.1.2,hst'.1.1,hst'.1.2]
  have ht : |st.2-st'.2| ≤ H := by
    rw [abs_le]
    constructor <;> linarith [hst.2.1,hst.2.2,hst'.2.1,hst'.2.2]
  have hs' : |st'.1| ≤ W := by rw [abs_of_pos hst'.1.1];exact hst'.1.2.le
  have hsmall : (K : ℝ)*|st'.1| ≤ Real.log 2 :=
    (mul_le_mul_of_nonneg_left hs' K.coe_nonneg).trans hsize
  have hl := graph_function_flow_variation ψ f hψ hf hi (x,0+st.2) st.1 st'.1
  have hv := intrinsicChart_vertical_variation ψ f hψ hf hZ hz (x,0) st'.1 st.2 st'.2 hsmall
  have he : f (intrinsicChart ψ hψ (x,0) st)-f (intrinsicChart ψ hψ (x,0) st') =
      (f (intrinsicChart ψ hψ (x,0) st)-f (intrinsicChart ψ hψ (x,0) (st'.1,st.2)))+
        (f (intrinsicChart ψ hψ (x,0) (st'.1,st.2))-f (intrinsicChart ψ hψ (x,0) st')) := by ring
  rw [he]
  calc
    _ ≤ |f (intrinsicChart ψ hψ (x,0) st)-f (intrinsicChart ψ hψ (x,0) (st'.1,st.2))|+
        |f (intrinsicChart ψ hψ (x,0) (st'.1,st.2))-f (intrinsicChart ψ hψ (x,0) st')| := abs_add_le _ _
    _ ≤ I*|st.1-st'.1|+2*Z*|st.2-st'.2| := add_le_add hl hv
    _ ≤ I*W+2*Z*H := add_le_add (mul_le_mul_of_nonneg_left hs hI)
      (mul_le_mul_of_nonneg_left ht (by positivity))

#print axioms graph_function_vertical_variation
#print axioms graph_function_flow_variation
#print axioms intrinsicChart_vertical_variation
#print axioms characteristicTile_function_oscillation

end
end RicciVerification.L1Endpoint
