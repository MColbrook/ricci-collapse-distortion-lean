module

public import RicciVerification.GrushinIntegerFaceHeight
public import RicciVerification.GrushinMixedFibreChart

/-! Actual original fixed-label inverse-height localization by the integer
face bands. Before/after inequalities retain their longitudinal margin.
Separated bands have at most one face index. At99/100 every point in such
a band lies within half a source child of that face, for the ENTIRE original
label square. No physical adjacent-interface image or common section
kernel is assumed. Canonical exact order algebra reuses Mathlib, Apache2. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def parameterAtIntegerFace (q : parameterCylinder) (k : Fin 50) : parameterCylinder :=
    parameterFibreAt q ⟨(k.val : ℝ),⟨by positivity,by exact_mod_cast (show k.val≤49 by omega)⟩⟩

 theorem iMixedParameterHeight_before_face {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k : Fin 50) {r : ℝ}
    (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r) (hq : (q : UnitSpace) 2≤(k.val : ℝ)) :
    (δ/7)*((k.val : ℝ)-(q : UnitSpace) 2)≤
      iIntegerFaceHeight hδ0 hδ1 k+(1-δ)*r-iMixedParameterHeight hδ0 hδ1 q := by
  let p := parameterAtIntegerFace q k
  have hs := iMixedParameterHeight_secant hδ0 hδ1 (x:=q) (y:=p) rfl rfl
    (by change (q : UnitSpace) 2≤(k.val : ℝ);exact hq)
  change (δ/7)*((k.val : ℝ)-(q : UnitSpace) 2)≤
    iMixedParameterHeight hδ0 hδ1 p-iMixedParameterHeight hδ0 hδ1 q at hs
  have he := iIntegerFaceHeight_error hδ0 hδ1 p k rfl ha hb
  linarith [(abs_le.mp he).2]

 theorem iMixedParameterHeight_after_face {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k : Fin 50) {r : ℝ}
    (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r) (hq : (k.val : ℝ)≤(q : UnitSpace) 2) :
    (δ/7)*((q : UnitSpace) 2-(k.val : ℝ))≤
      iMixedParameterHeight hδ0 hδ1 q-iIntegerFaceHeight hδ0 hδ1 k+(1-δ)*r := by
  let p := parameterAtIntegerFace q k
  have hs := iMixedParameterHeight_secant hδ0 hδ1 (x:=p) (y:=q) rfl rfl
    (by change (k.val : ℝ)≤(q : UnitSpace) 2;exact hq)
  change (δ/7)*((q : UnitSpace) 2-(k.val : ℝ))≤
    iMixedParameterHeight hδ0 hδ1 q-iMixedParameterHeight hδ0 hδ1 p at hs
  have he := iIntegerFaceHeight_error hδ0 hδ1 p k rfl ha hb
  linarith [(abs_le.mp he).1]

 theorem iMixedParameterHeight_parameter_between_faces {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k l : Fin 50) {r : ℝ}
    (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r)
    (hlow : iIntegerFaceHeight hδ0.le hδ1 k+(1-δ)*r≤ iMixedParameterHeight hδ0.le hδ1 q)
    (hhigh : iMixedParameterHeight hδ0.le hδ1 q≤ iIntegerFaceHeight hδ0.le hδ1 l-(1-δ)*r) :
    (q : UnitSpace) 2∈Icc (k.val : ℝ) (l.val : ℝ) := by
  constructor
  · by_contra hbad
    have ht : (q : UnitSpace) 2<(k.val : ℝ) := lt_of_not_ge hbad
    have hs := iMixedParameterHeight_before_face hδ0.le hδ1 q k ha hb ht.le
    have hp : 0<(δ/7)*((k.val : ℝ)-(q : UnitSpace) 2) := mul_pos (div_pos hδ0 (by norm_num)) (sub_pos.mpr ht)
    linarith
  · by_contra hbad
    have ht : (l.val : ℝ)<(q : UnitSpace) 2 := lt_of_not_ge hbad
    have hs := iMixedParameterHeight_after_face hδ0.le hδ1 q l ha hb ht.le
    have hp : 0<(δ/7)*((q : UnitSpace) 2-(l.val : ℝ)) := mul_pos (div_pos hδ0 (by norm_num)) (sub_pos.mpr ht)
    linarith

 theorem iMixedParameterHeight_near_face_parameter_distance {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k : Fin 50) {r κ : ℝ}
    (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r)
    (hz : |iMixedParameterHeight hδ0.le hδ1 q-iIntegerFaceHeight hδ0.le hδ1 k|≤(1-δ)*r)
    (hthin : 2*((1-δ)*r)<(δ/7)*κ) : |(q : UnitSpace) 2-(k.val : ℝ)|<κ := by
  have hc : 0<δ/7 := div_pos hδ0 (by norm_num)
  rcases le_total ((q : UnitSpace) 2) (k.val : ℝ) with hq | hq
  · have hs := iMixedParameterHeight_before_face hδ0.le hδ1 q k ha hb hq
    have hm : (δ/7)*((k.val : ℝ)-(q : UnitSpace) 2)≤2*((1-δ)*r) := by linarith [(abs_le.mp hz).1]
    have ht := (mul_lt_mul_iff_right₀ hc).mp (hm.trans_lt hthin)
    rw [abs_of_nonpos (sub_nonpos.mpr hq)]
    linarith only [ht]
  · have hs := iMixedParameterHeight_after_face hδ0.le hδ1 q k ha hb hq
    have hm : (δ/7)*((q : UnitSpace) 2-(k.val : ℝ))≤2*((1-δ)*r) := by linarith [(abs_le.mp hz).2]
    have ht := (mul_lt_mul_iff_right₀ hc).mp (hm.trans_lt hthin)
    rw [abs_of_nonneg (sub_nonneg.mpr hq)]
    exact ht

 theorem iIntegerFaceHeight_band_order {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) {r : ℝ}
    (hthin : 2*((1-δ)*r)<δ/7) (k l : Fin 50) (hkl : k.val<l.val) :
    iIntegerFaceHeight hδ0 hδ1 k+(1-δ)*r< iIntegerFaceHeight hδ0 hδ1 l-(1-δ)*r := by
  have hs := iIntegerFaceHeight_secant hδ0 hδ1 k l hkl.le
  have hgap : (k.val : ℝ)+1≤(l.val : ℝ) := by exact_mod_cast (show k.val+1≤l.val by omega)
  have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ)≤(l.val : ℝ)-(k.val : ℝ) by linarith)
    (div_nonneg hδ0 (by norm_num : (0 : ℝ)≤7))
  nlinarith only [hs,hm,hthin]

 theorem iIntegerFaceHeight_band_unique {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) {r z : ℝ}
    (hthin : 2*((1-δ)*r)<δ/7) (k l : Fin 50)
    (hk : |z-iIntegerFaceHeight hδ0 hδ1 k|≤(1-δ)*r)
    (hl : |z-iIntegerFaceHeight hδ0 hδ1 l|≤(1-δ)*r) : k=l := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := iIntegerFaceHeight_band_order hδ0 hδ1 hthin k l h
    linarith [(abs_le.mp hk).2,(abs_le.mp hl).1]
  · have hs := iIntegerFaceHeight_band_order hδ0 hδ1 hthin l k h
    linarith [(abs_le.mp hl).2,(abs_le.mp hk).1]

 theorem iIntegerFaceHeight_band_order_99 {r : ℝ} (hr : r≤3/7) (k l : Fin 50) (hkl : k.val<l.val) :
    iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) k+r/100<
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) l-r/100 := by
  have h := iIntegerFaceHeight_band_order (δ:=99/100) (by norm_num) (by norm_num) (r:=r)
    (by nlinarith only [hr]) k l hkl
  simpa only [show (1-(99/100 : ℝ))*r=r/100 by ring] using h

 theorem iMixedParameterHeight_near_face_half_99 (q : parameterCylinder) (k : Fin 50) {r : ℝ}
    (hr : r≤3/7) (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r)
    (hz : |iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q-
      iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) k|≤r/100) :
    |(q : UnitSpace) 2-(k.val : ℝ)|<1/2 := by
  apply iMixedParameterHeight_near_face_parameter_distance (δ:=99/100) (by norm_num) (by norm_num) q k ha hb
  · simpa only [show (1-(99/100 : ℝ))*r=r/100 by ring] using hz
  · nlinarith only [hr]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_before_face
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_after_face
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_parameter_between_faces
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_near_face_parameter_distance
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_band_order
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_band_unique
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_band_order_99
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_near_face_half_99
