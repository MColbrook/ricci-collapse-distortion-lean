module

public import RicciVerification.GrushinLTransferReparamBounds

/-! True ambient Euclidean upper and lower bounds for the ACTUAL source
reparametrization point map. The original X,Y coordinates stay unchanged;
vertical lower secants recover the source Z coordinate after explicitly
paying joint horizontal motion. No metric inverse is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferReparamPoint (q : UnitSpace) : UnitSpace :=
    WithLp.toLp 2 ![q 0,q 1,lTransferReparamHeight (q 0) (q 1) (q 2)]

 theorem lTransferReparamPoint_mem {q : UnitSpace} (hq : q∈iBlock) : lTransferReparamPoint q∈iBlock :=
    ⟨hq.1,hq.2.1,lTransferReparamHeight_mem (q 0) hq.2.1 hq.2.2⟩

 theorem lTransferReparamHeight_abs_bounds (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) (z w : ℝ) :
    |z-w|/200≤|lTransferReparamHeight x y z-lTransferReparamHeight x y w| ∧
      |lTransferReparamHeight x y z-lTransferReparamHeight x y w|≤49* |z-w| := by
  by_cases hz : z≤w
  · have hs := lTransferReparamHeight_secant x hy hz
    have hm := (lTransferReparamHeight_strictMono x hy).monotone hz
    simp only [abs_of_nonpos (sub_nonpos.mpr hz),abs_of_nonpos (sub_nonpos.mpr hm)]
    constructor <;> linarith only [hs.1,hs.2]
  · have hz' : w≤z := (lt_of_not_ge hz).le
    have hs := lTransferReparamHeight_secant x hy hz'
    have hm := (lTransferReparamHeight_strictMono x hy).monotone hz'
    simp only [abs_of_nonneg (sub_nonneg.mpr hz'),abs_of_nonneg (sub_nonneg.mpr hm)]
    exact hs

 theorem lTransferReparamPoint_upper {x y : UnitSpace} (hx : x∈iBlock) (hy : y∈iBlock) :
    dist (lTransferReparamPoint x) (lTransferReparamPoint y)≤25000*dist x y := by
  have ht := lTransferReparamHeight_difference (x:=x 0) (u:=y 0) hx.2.1 hy.2.1 hx.2.2 hy.2.2
  have hd := dist_le_coordinate_abs_sum (lTransferReparamPoint x) (lTransferReparamPoint y)
  change dist (lTransferReparamPoint x) (lTransferReparamPoint y)≤|x 0-y 0|+|x 1-y 1|+
    |lTransferReparamHeight (x 0) (x 1) (x 2)-lTransferReparamHeight (y 0) (y 1) (y 2)| at hd
  have h0 := coordinate_abs_sub_le_dist x y 0
  have h1 := coordinate_abs_sub_le_dist x y 1
  have h2 := coordinate_abs_sub_le_dist x y 2
  have hp : 0≤dist x y := dist_nonneg
  linarith only [ht,hd,h0,h1,h2,hp]

 theorem lTransferReparamPoint_lower {x y : UnitSpace} (hx : x∈iBlock) (hy : y∈iBlock) :
    dist x y≤4000000*dist (lTransferReparamPoint x) (lTransferReparamPoint y) := by
  have h0 := coordinate_abs_sub_le_dist (lTransferReparamPoint x) (lTransferReparamPoint y) 0
  have h1 := coordinate_abs_sub_le_dist (lTransferReparamPoint x) (lTransferReparamPoint y) 1
  have h2 := coordinate_abs_sub_le_dist (lTransferReparamPoint x) (lTransferReparamPoint y) 2
  change |x 0-y 0|≤dist (lTransferReparamPoint x) (lTransferReparamPoint y) at h0
  change |x 1-y 1|≤dist (lTransferReparamPoint x) (lTransferReparamPoint y) at h1
  change |lTransferReparamHeight (x 0) (x 1) (x 2)-lTransferReparamHeight (y 0) (y 1) (y 2)|≤
    dist (lTransferReparamPoint x) (lTransferReparamPoint y) at h2
  have hm := lTransferReparamHeight_difference (x:=x 0) (y:=x 1) (z:=y 2) (u:=y 0) (v:=y 1) (w:=y 2)
    hx.2.1 hy.2.1 hy.2.2 hy.2.2
  simp only [sub_self,abs_zero,add_zero] at hm
  have hs := (lTransferReparamHeight_abs_bounds (x 0) hx.2.1 (x 2) (y 2)).1
  have ht := abs_sub_le
    (lTransferReparamHeight (x 0) (x 1) (x 2))
    (lTransferReparamHeight (y 0) (y 1) (y 2))
    (lTransferReparamHeight (x 0) (x 1) (y 2))
  rw [abs_sub_comm (lTransferReparamHeight (y 0) (y 1) (y 2)) (lTransferReparamHeight (x 0) (x 1) (y 2))] at ht
  have hd := dist_le_coordinate_abs_sum x y
  have hp : 0≤dist (lTransferReparamPoint x) (lTransferReparamPoint y) := dist_nonneg
  linarith only [h0,h1,h2,hm,hs,ht,hd,hp]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_mem
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_abs_bounds
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_upper
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_lower
