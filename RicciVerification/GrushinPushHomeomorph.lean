module

public import RicciVerification.GrushinTrianglePush
public import TauCeti.Topology.Homotopy.Isotopy.Push

/-! Genuine bilipschitz homeomorphisms for finite triangle bends.
The homeomorphism is the final map of the canonical Tau Ceti supported
push isotopy (2026 Tau Ceti contributors, Apache-2.0). The additional
quantitative bounds are proved in GrushinPush and GrushinTrianglePush.
No recursive Grushin embedding is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin.Wu
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem triangleGauge_growth (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) (w : E) {r : ℝ} (hr : 0<r) :
    triangleGauge f g P ε (w+r•v)<triangleGauge f g P ε w+r := by
  have h := triangleGauge_add_le f g P hε w (r•v)
  rw [triangleGauge_smul f g P ε hr.le,triangleGauge_vertex f g P hε hε1 hf hg hP] at h
  nlinarith

/-- An actual ambient homeomorphism bending one edge to two sides. -/
def trianglePushHomeomorph (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) : E ≃ₜ E :=
  (TauCeti.AmbientIsotopy.push (triangleGauge f g P ε) (0 : E) v
    (triangleGauge_lipschitz f g P ε).choose_spec.continuous
    (triangleGauge_nonneg f g P hε hε1)
    (fun w r hr => triangleGauge_growth f g P hε hε1 hf hg hP w hr)).finalHomeomorph

/-- The canonical actual homeomorphism has exactly the quantitative push formula. -/
theorem trianglePushHomeomorph_apply (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) (x : E) :
    trianglePushHomeomorph f g P hε hε1 hf hg hP x = push (triangleGauge f g P ε) v x := by
  unfold trianglePushHomeomorph
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply,TauCeti.AmbientIsotopy.push_final_apply]
  simp only [vsub_eq_sub,sub_zero,vadd_eq_add,push,pushWeight]

/-- The supported actual homeomorphism and its inverse have one finite metric constant. -/
theorem trianglePushHomeomorph_bilipschitz (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) :
    ∃ C : ℝ, 1≤C ∧ ∀ x y,
      dist (trianglePushHomeomorph f g P hε hε1 hf hg hP x)
        (trianglePushHomeomorph f g P hε hε1 hf hg hP y) ≤ C*dist x y ∧
      dist x y ≤ C*dist (trianglePushHomeomorph f g P hε hε1 hf hg hP x)
        (trianglePushHomeomorph f g P hε hε1 hf hg hP y) := by
  simpa only [trianglePushHomeomorph_apply] using trianglePush_bilipschitz f g P hε hε1 hf hg hP

/-- Points outside the chosen triangle neighbourhood are fixed exactly. -/
theorem trianglePushHomeomorph_fixed (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0) {x : E}
    (hx : 1≤triangleGauge f g P ε x) :
    trianglePushHomeomorph f g P hε hε1 hf hg hP x=x := by
  rw [trianglePushHomeomorph_apply,push,pushWeight,max_eq_right (sub_nonpos.mpr hx),
    zero_smul,zero_add]

/-- Each old edge point moves to the prescribed two straight sides. -/
theorem trianglePushHomeomorph_axis (f g : E →L[ℝ] ℝ) (P : E →L[ℝ] E)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) {v a : E}
    (hf : f v=0) (hg : g v=1) (hP : P v=0)
    (ha : f a=1) (hga : g a=0) (hPa : P a=0) (s : ℝ) (hs : |s|≤1) :
    trianglePushHomeomorph f g P hε hε1 hf hg hP (s•a)=(1-|s|)•v+s•a := by
  rw [trianglePushHomeomorph_apply]
  exact trianglePush_axis f g P ε ha hga hPa v s hs

end
end RicciVerification.Grushin.Wu
