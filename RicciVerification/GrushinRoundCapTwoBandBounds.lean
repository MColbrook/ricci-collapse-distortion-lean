module

public import RicciVerification.GrushinRoundCapRadialCrossing

/-! Two-piece gluing on the two outermost radial bands. This is a genuine
all-pairs bound, including pairs on opposite sides of radius1/49; the
radial crossing point controls both source and target triangles. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidCapProfile_crossing_bilateral (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hxl : (1/49 : ℝ)≤‖x‖) (hyl : (1/2401 : ℝ)≤‖y‖) (hyu : ‖y‖≤(1/49 : ℝ)) :
    dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)≤2000000*dist x y ∧
      dist x y≤2000000*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := by
  have hyp : 0<‖y‖ := by linarith only [hyl]
  let z := roundCapThresholdPoint y
  have hzn : ‖z‖=(1/49 : ℝ) := roundCapThresholdPoint_norm y hyp
  have hz : ‖z‖≤1 := by rw [hzn];norm_num
  have ho := roundSolidCapProfile_outer_bilateral x z hx hz hxl (by rw [hzn])
  have hi := roundSolidCapProfile_inner_bilateral y z hy hz hyl (by rw [hzn];norm_num) hyu (by rw [hzn])
  have hs := roundSolidCapProfile_crossing_source x y hyp hyu hxl
  change dist y z≤dist x y ∧ dist x z≤2*dist x y at hs
  have ht := roundSolidCapProfile_crossing_target x y hx hy hyp hyu hxl
  change dist (roundSolidCapProfile y hy) (roundSolidCapProfile z hz)≤
    2*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) at ht
  have hst := dist_triangle x z y
  rw [dist_comm z y] at hst
  have htt := dist_triangle (roundSolidCapProfile x hx) (roundSolidCapProfile z hz) (roundSolidCapProfile y hy)
  rw [dist_comm (roundSolidCapProfile z hz) (roundSolidCapProfile y hy)] at htt
  have hxt := dist_triangle (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) (roundSolidCapProfile z hz)
  have hsn := dist_nonneg (x:=x) (y:=y)
  have htn := dist_nonneg (x:=roundSolidCapProfile x hx) (y:=roundSolidCapProfile y hy)
  constructor
  · nlinarith only [htt,ho.1,hi.1,hs.1,hs.2,hsn]
  · nlinarith only [hst,ho.2,hi.2,hxt,ht,htn]

 theorem roundSolidCapProfile_two_band_bilateral (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hxl : (1/2401 : ℝ)≤‖x‖) (hyl : (1/2401 : ℝ)≤‖y‖) :
    dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)≤2000000*dist x y ∧
      dist x y≤2000000*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := by
  by_cases hxo : (1/49 : ℝ)≤‖x‖
  · by_cases hyo : (1/49 : ℝ)≤‖y‖
    · have h := roundSolidCapProfile_outer_bilateral x y hx hy hxo hyo
      constructor <;> nlinarith only [h.1,h.2,dist_nonneg (x:=x) (y:=y),
        dist_nonneg (x:=roundSolidCapProfile x hx) (y:=roundSolidCapProfile y hy)]
    · exact roundSolidCapProfile_crossing_bilateral x y hx hy hxo hyl (le_of_not_ge hyo)
  · by_cases hyo : (1/49 : ℝ)≤‖y‖
    · have h := roundSolidCapProfile_crossing_bilateral y x hy hx hyo hxl (le_of_not_ge hxo)
      simpa only [dist_comm y x,dist_comm (roundSolidCapProfile y hy) (roundSolidCapProfile x hx)] using h
    · have h := roundSolidCapProfile_inner_bilateral x y hx hy hxl hyl (le_of_not_ge hxo) (le_of_not_ge hyo)
      constructor <;> nlinarith only [h.1,h.2,dist_nonneg (x:=x) (y:=y),
        dist_nonneg (x:=roundSolidCapProfile x hx) (y:=roundSolidCapProfile y hy)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_crossing_bilateral
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_two_band_bilateral
