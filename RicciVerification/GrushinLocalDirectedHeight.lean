module

public import RicciVerification.GrushinLocalHeightParameter
public import RicciVerification.GrushinVerticalScalarOrder

/-! Actual ordered-pair bounds for the original longitudinal data within
one physical I child. The whole inverse parameter and its range are actual
constructed functions. Different-child and exterior compatibility remain
separate obligations; no literature endpoint or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

 theorem iOriginalTubeParameter_mem (q : iThickCore) : iOriginalTubeParameter q∈Icc (0 : ℝ) 49 := by
  exact (iClosedStripSystem.gluedHomeomorph.symm q).property.2.2

 theorem iOriginalTubeParameter_mem_child (j : Fin 49) (q : iThickCore) (hq : (q : UnitSpace)∈iChildBlock j) :
    iOriginalTubeParameter q∈Icc (j.val : ℝ) ((j.val : ℝ)+1) := by
  have h := iClosedStripSystem.gluedHomeomorph_symm_mem j q hq
  exact h.2.2

 theorem iOriginalTubeParameter_lipschitz : LipschitzWith 1272 iOriginalTubeParameter := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  change |(iClosedStripSystem.gluedHomeomorph.symm q : UnitSpace) 2-
    (iClosedStripSystem.gluedHomeomorph.symm r : UnitSpace) 2|≤(1272 : ℝ)*dist q r
  exact (coordinate_abs_sub_le_dist _ _ 2).trans (iCore_inverse_bound q r)

/-- The actual target-height normalization, with original physical endpoint heights0 and7. -/
def iOriginalHeight (q : iThickCore) : ℝ := iOriginalTubeParameter q/7

 theorem iOriginalHeight_mem (q : iThickCore) : iOriginalHeight q∈Icc (0 : ℝ) 7 := by
  have h := iOriginalTubeParameter_mem q
  unfold iOriginalHeight
  constructor <;> linarith [h.1,h.2]

 theorem iOriginalHeight_lipschitz : LipschitzWith 182 iOriginalHeight := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  have h := iOriginalTubeParameter_lipschitz.dist_le_mul q r
  rw [Real.dist_eq] at h
  change |iOriginalTubeParameter q/7-iOriginalTubeParameter r/7|≤(182 : ℝ)*dist q r
  rw [show iOriginalTubeParameter q/7-iOriginalTubeParameter r/7=
    (iOriginalTubeParameter q-iOriginalTubeParameter r)/7 by ring,abs_div,
    abs_of_pos (by norm_num : (0 : ℝ)<7)]
  norm_num only [NNReal.coe_ofNat] at h
  nlinarith [dist_nonneg (x:=q) (y:=r)]

 theorem iLocalParameter_directed (j : Fin 49) (q r : UnitSpace) :
    iLocalParameter j q-iLocalParameter j r≤21*directedHeightCost q r := by
  exact vertical_mono_lipschitz_directed (iLocalParameter_lipschitz j)
    (fun hxy hz => iLocalParameter_vertical_mono j hxy hz) q r

/-- The normalized complete original data have a true directed bound for
any ordered pair in the same actual physical child, including its whole boundary. -/
theorem iOriginalHeight_directed_same_child (j : Fin 49) (q r : iThickCore)
    (hq : (q : UnitSpace)∈iChildBlock j) (hr : (r : UnitSpace)∈iChildBlock j) :
    iOriginalHeight q-iOriginalHeight r≤3*directedHeightCost q r := by
  have h := iLocalParameter_directed j q r
  rw [←iOriginalTubeParameter_eq_local j q hq,←iOriginalTubeParameter_eq_local j r hr] at h
  unfold iOriginalHeight
  linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_mem
#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_mem_child
#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_lipschitz
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_mem
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_lipschitz
#print axioms RicciVerification.Grushin.Wu.iLocalParameter_directed
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_directed_same_child
