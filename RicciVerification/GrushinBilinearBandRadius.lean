module

public import RicciVerification.GrushinBilinearBandKernel
public import RicciVerification.GrushinBendBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Genuine Euclidean reference-plane radius and kernel-ball consequences.
The original exact band-image equality and existing bilinear difference
bounds are reused. The reference product is sent LINEARLY into the actual
L2 Euclidean plane; its product norm is not treated as Euclidean.
All ball statements below use that true L2 metric. No physical-frame,
child-interface, moving radial family or framed-shell conclusion. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu

def referenceBendPlane : (ℝ×ℝ)→ₗ[ℝ]EuclideanSpace ℝ (Fin 2) where
  toFun q := WithLp.toLp 2 ![q.1,q.2]
  map_add' p q := by ext j;fin_cases j <;> rfl
  map_smul' a q := by ext j;fin_cases j <;> rfl

 theorem referenceBendBand_coordinate_radius {r η s : ℝ} (hr : r≤3) (hη : 0≤η) (hηr : η≤r)
    (hs0 : 0≤s) (hs7 : s≤7) {q : ℝ×ℝ}
    (hq : q∈referenceBendBand r (max 0 (s-η)) (min 7 (s+η))) :
    |q.1-(referenceAxisPoint s).1|≤4*r ∧ |q.2-(referenceAxisPoint s).2|≤3*r := by
  have hr0 : 0≤r := hη.trans hηr
  rw [referenceBendBand_eq_image hr (le_max_left _ _) (min_le_left _ _)] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  have ha := abs_le.mp hp.1
  have ht0 : 0≤p.2 := (le_max_left _ _).trans hp.2.1
  have ht7 : p.2≤7 := hp.2.2.trans (min_le_left _ _)
  have hdiff : |p.2-s|≤r := by
    apply abs_le.mpr
    have hl := (le_max_right _ _).trans hp.2.1
    have hu := hp.2.2.trans (min_le_right _ _)
    constructor <;> linarith
  exact bend_coordinate_difference hr0 (by linarith [ha.1]) (ha.2.trans hr)
    (by norm_num : (-3 : ℝ)≤0) (by norm_num : (0 : ℝ)≤3) ht0 ht7 hs0 hs7
    (by simpa only [sub_zero] using hp.1) hdiff

 theorem referenceBendPlane_dist_sq (p q : ℝ×ℝ) :
    (dist (referenceBendPlane p) (referenceBendPlane q))^2=(p.1-q.1)^2+(p.2-q.2)^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply]
  rfl

/-- The conservative outer radius is in the TRUE Euclidean plane. -/
theorem referenceBendBand_euclidean_outer_radius {r η s : ℝ} (hr : r≤3) (hη : 0≤η) (hηr : η≤r)
    (hs0 : 0≤s) (hs7 : s≤7) {q : ℝ×ℝ}
    (hq : q∈referenceBendBand r (max 0 (s-η)) (min 7 (s+η))) :
    dist (referenceBendPlane q) (referenceBendPlane (referenceAxisPoint s))≤5*r := by
  have hr0 : 0≤r := hη.trans hηr
  have h := referenceBendBand_coordinate_radius hr hη hηr hs0 hs7 hq
  have h0 := (sq_le_sq₀ (abs_nonneg _) (show 0≤4*r by positivity)).mpr h.1
  have h1 := (sq_le_sq₀ (abs_nonneg _) (show 0≤3*r by positivity)).mpr h.2
  rw [sq_abs] at h0 h1
  apply (sq_le_sq₀ dist_nonneg (show 0≤5*r by positivity)).mp
  rw [referenceBendPlane_dist_sq]
  nlinarith

/-- EVERY center in the genuine Euclidean closed ball of radius eta/100
belongs to the band and sees the whole band. Positive eta is needed for a
positive-radius ball; the statement also retains the degenerate eta0 case. -/
theorem referenceBendBand_euclidean_kernel_ball {r η s : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    (hr : r≤3) (hη : 0≤η) (hηr : η≤r/4) (hs0 : η≤s) (hs7 : s+η≤7)
    (hc : dist c (referenceBendPlane (referenceAxisPoint s))≤η/100) :
    c∈referenceBendPlane '' referenceBendBand r (s-η) (s+η) ∧
      StarConvex ℝ c (referenceBendPlane '' referenceBendBand r (s-η) (s+η)) := by
  have h0 := PiLp.norm_apply_le (c-referenceBendPlane (referenceAxisPoint s)) (0 : Fin 2)
  have h1 := PiLp.norm_apply_le (c-referenceBendPlane (referenceAxisPoint s)) (1 : Fin 2)
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h0 h1
  have hc0 : |c 0-(referenceAxisPoint s).1|≤η/100 := h0.trans hc
  have hc1 : |c 1-(referenceAxisPoint s).2|≤η/100 := h1.trans hc
  have hK := referenceBendBand_kernel_near_axis (c:=(c 0,c 1)) hr hη hηr hs0 hs7 hc0 hc1
  have he : referenceBendPlane (c 0,c 1)=c := by
    ext j
    fin_cases j <;> rfl
  refine ⟨⟨(c 0,c 1),hK.1,he⟩,?_⟩
  have hstar := hK.2.linear_image referenceBendPlane
  rw [he] at hstar
  exact hstar

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceBendPlane
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_coordinate_radius
#print axioms RicciVerification.Grushin.Wu.referenceBendPlane_dist_sq
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_euclidean_outer_radius
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_euclidean_kernel_ball
