module

public import RicciVerification.GrushinSourceBoundaryHeight
public import RicciVerification.GrushinThreeRegionSecants

/-! Strict global source-height order and joint continuity for the actual
tapered boundary height. The closed cap formulas and fixed-label middle
secants are glued through canonical monotone-union proofs. The scalar
height lies in the actual physical interval; no height inverse is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iSourceBoundaryHeight_secant {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) (z w : HorizontalLevel) (hzw : (z : ℝ)≤(w : ℝ)) :
    (99/100)*((w : ℝ)-(z : ℝ))≤ iSourceBoundaryHeight hη0 hη w θ-iSourceBoundaryHeight hη0 hη z θ := by
  let a : HorizontalLevel := ⟨1/7,by norm_num⟩
  let b : HorizontalLevel := ⟨48/7,by norm_num⟩
  have hab : a≤b := by change (1/7 : ℝ)≤48/7;norm_num
  refine threeRegion_secant a b hab (fun u => iSourceBoundaryHeight hη0 hη u θ)
    (fun u => (u : ℝ)) (99/100) ?_ ?_ ?_ z w hzw
  · intro u v huv hva
    change (v : ℝ)≤1/7 at hva
    change (u : ℝ)≤(v : ℝ) at huv
    have hv : 7*(v : ℝ)≤1 := by linarith only [hva]
    have hu : 7*(u : ℝ)≤1 := by linarith only [hva,huv]
    change (99/100)*((v : ℝ)-(u : ℝ))≤ iSourceBoundaryHeight hη0 hη v θ-iSourceBoundaryHeight hη0 hη u θ
    rw [iSourceBoundaryHeight_first_stub hη0 hη v θ hv,iSourceBoundaryHeight_first_stub hη0 hη u θ hu]
    linarith only [huv]
  · intro u v huv hau hvb
    change (1/7 : ℝ)≤(u : ℝ) at hau
    change (v : ℝ)≤48/7 at hvb
    exact iSourceBoundaryHeight_middle_secant hη0 hη u v θ
      (by linarith only [hau]) (by linarith only [hvb]) huv
  · intro u v huv hbu
    change (48/7 : ℝ)≤(u : ℝ) at hbu
    change (u : ℝ)≤(v : ℝ) at huv
    have hu : 48≤7*(u : ℝ) := by linarith only [hbu]
    have hv : 48≤7*(v : ℝ) := by linarith only [hbu,huv]
    change (99/100)*((v : ℝ)-(u : ℝ))≤ iSourceBoundaryHeight hη0 hη v θ-iSourceBoundaryHeight hη0 hη u θ
    rw [iSourceBoundaryHeight_last_stub hη0 hη v θ hv,iSourceBoundaryHeight_last_stub hη0 hη u θ hu]
    linarith only [huv]

 theorem iSourceBoundaryHeight_strictMono {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) : StrictMono (fun z : HorizontalLevel => iSourceBoundaryHeight hη0 hη z θ) := by
  intro z w hzw
  have h := iSourceBoundaryHeight_secant hη0 hη θ z w hzw.le
  have hp : (0 : ℝ)<(99/100)*((w : ℝ)-(z : ℝ)) := mul_pos (by norm_num) (sub_pos.mpr hzw)
  exact sub_pos.mp (hp.trans_le h)

 theorem iSourceBoundaryHeight_bounds {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iSourceBoundaryHeight hη0 hη z θ∈Icc (0 : ℝ) 7 := by
  have hm := (iSourceBoundaryHeight_strictMono hη0 hη θ).monotone
  have hl := hm (show (⟨0,by norm_num⟩ : HorizontalLevel)≤z from z.property.1)
  have hh := hm (show z≤(⟨7,by norm_num⟩ : HorizontalLevel) from z.property.2)
  change iSourceBoundaryHeight hη0 hη ⟨0,by norm_num⟩ θ≤ iSourceBoundaryHeight hη0 hη z θ at hl
  rw [iSourceBoundaryHeight_zero] at hl
  change iSourceBoundaryHeight hη0 hη z θ≤ iSourceBoundaryHeight hη0 hη ⟨7,by norm_num⟩ θ at hh
  rw [iSourceBoundaryHeight_top] at hh
  exact ⟨hl,hh⟩

 def iSourceBoundaryLevel {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) : HorizontalLevel :=
    ⟨iSourceBoundaryHeight hη0 hη z θ,iSourceBoundaryHeight_bounds hη0 hη z θ⟩

 theorem iSourceBoundaryLevel_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iSourceBoundaryLevel hη0 hη (horizontalLevelReflection z) θ=
      horizontalLevelReflection (iSourceBoundaryLevel hη0 hη z θ) := by
  apply Subtype.ext
  exact iSourceBoundaryHeight_reflection hη0 hη z θ

 theorem iSourceBoundaryHeight_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 40000 (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iSourceBoundaryHeight hη0 hη p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := iSourceBoundaryHeight_joint hη0 hη p.1 q.1 p.2 q.2
  have hz : dist p.1 q.1≤dist p q := by change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_left _ _
  have hθ : dist p.2 q.2≤dist p q := by change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_right _ _
  change |iSourceBoundaryHeight hη0 hη p.1 p.2-iSourceBoundaryHeight hη0 hη q.1 q.2|≤(40000 : ℝ)*dist p q
  linarith only [h,hz,hθ,dist_nonneg (x:=p) (y:=q)]

 theorem iSourceBoundaryLevel_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 40000 (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iSourceBoundaryLevel hη0 hη p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change |iSourceBoundaryHeight hη0 hη p.1 p.2-iSourceBoundaryHeight hη0 hη q.1 q.2|≤(40000 : ℝ)*dist p q
  exact (iSourceBoundaryHeight_joint_lipschitz hη0 hη).dist_le_mul p q

 theorem iSourceBoundaryLevel_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iSourceBoundaryLevel hη0 hη p.1 p.2) :=
    (iSourceBoundaryLevel_joint_lipschitz hη0 hη).continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_secant
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_strictMono
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_bounds
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_reflection
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryHeight_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_joint_continuous
