module

public import RicciVerification.GrushinCollarRadial

/-! Actual transverse radial homeomorphisms in literal Euclidean three-space.
The two transverse coordinates use their genuine sup norm only to preserve
square cylinder sections. All stated metric bounds use the actual ambient
Euclidean distance, with the conversion estimates proved explicitly. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

abbrev CollarCross := Fin 2→ℝ

def collarCross (q : UnitSpace) : CollarCross := fun i => q i.castSucc
def collarJoin (v : CollarCross) (t : ℝ) : UnitSpace := stripPoint (v 0) (v 1) t

theorem continuous_collarCross : Continuous collarCross :=
  continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i.castSucc

theorem continuous_collarJoin : Continuous (fun x : CollarCross×ℝ => collarJoin x.1 x.2) := by
  unfold collarJoin stripPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

@[simp] theorem collarCross_join (v : CollarCross) (t : ℝ) : collarCross (collarJoin v t)=v := by
  funext i
  fin_cases i <;> rfl
@[simp] theorem collarJoin_height (v : CollarCross) (t : ℝ) : collarJoin v t 2=t := rfl
@[simp] theorem collarJoin_cross (q : UnitSpace) : collarJoin (collarCross q) (q 2)=q := by
  ext r
  fin_cases r <;> rfl

theorem collarCross_norm_le_iff {R : ℝ} (hR : 0 ≤ R) (q : UnitSpace) :
    ‖collarCross q‖ ≤ R ↔ q 0∈Icc (-R) R ∧ q 1∈Icc (-R) R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  constructor
  · intro h
    exact ⟨abs_le.mp (h 0),abs_le.mp (h 1)⟩
  · rintro ⟨h0,h1⟩ i
    fin_cases i
    · exact abs_le.mpr h0
    · exact abs_le.mpr h1

theorem collarCross_dist_le (q q' : UnitSpace) : dist (collarCross q) (collarCross q') ≤ dist q q' := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  simpa only [Pi.sub_apply,collarCross,Real.norm_eq_abs] using coordinate_abs_sub_le_dist q q' i.castSucc

theorem collarJoin_dist_le (v v' : CollarCross) (t t' : ℝ) :
    dist (collarJoin v t) (collarJoin v' t') ≤ 2*dist v v'+|t-t'| := by
  have hd := dist_le_coordinate_abs_sum (collarJoin v t) (collarJoin v' t')
  have h0 := norm_le_pi_norm (v-v') (0 : Fin 2)
  have h1 := norm_le_pi_norm (v-v') (1 : Fin 2)
  simp only [Pi.sub_apply,←dist_eq_norm,Real.dist_eq] at h0 h1
  change dist (collarJoin v t) (collarJoin v' t') ≤ |v 0-v' 0|+|v 1-v' 1|+|t-t'| at hd
  linarith

namespace CollarSqueezeData
variable (d : CollarSqueezeData)

def coordinateHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun q := collarJoin (d.radialHomeomorph (collarCross q)) (q 2)
  invFun q := collarJoin (d.radialHomeomorph.symm (collarCross q)) (q 2)
  left_inv q := by
    change collarJoin (d.radialHomeomorph.symm (collarCross (collarJoin
      (d.radialHomeomorph (collarCross q)) (q 2))))
      (collarJoin (d.radialHomeomorph (collarCross q)) (q 2) 2)=q
    rw [collarCross_join,collarJoin_height,Homeomorph.symm_apply_apply,collarJoin_cross]
  right_inv q := by
    change collarJoin (d.radialHomeomorph (collarCross (collarJoin
      (d.radialHomeomorph.symm (collarCross q)) (q 2))))
      (collarJoin (d.radialHomeomorph.symm (collarCross q)) (q 2) 2)=q
    rw [collarCross_join,collarJoin_height,Homeomorph.apply_symm_apply,collarJoin_cross]
  continuous_toFun := continuous_collarJoin.comp
    ((d.radialHomeomorph.continuous.comp continuous_collarCross).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
  continuous_invFun := continuous_collarJoin.comp
    ((d.radialHomeomorph.symm.continuous.comp continuous_collarCross).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

@[simp] theorem coordinateHomeomorph_cross (q : UnitSpace) :
    collarCross (d.coordinateHomeomorph q)=d.radialHomeomorph (collarCross q) := collarCross_join _ _
@[simp] theorem coordinateHomeomorph_height (q : UnitSpace) : d.coordinateHomeomorph q 2=q 2 := rfl

theorem coordinateHomeomorph_eq_self {q : UnitSpace} (hq : d.outer ≤ ‖collarCross q‖) :
    d.coordinateHomeomorph q=q := by
  change collarJoin (d.radialHomeomorph (collarCross q)) (q 2)=q
  rw [d.radialHomeomorph_eq_self hq,collarJoin_cross]

def coordinateForward : ℝ := 2*((2*d.upperNN+d.upperNN : NNReal) : ℝ)+1
def coordinateInverse : ℝ := 2*((2*d.inverseNN+d.inverseNN : NNReal) : ℝ)+1

theorem coordinateHomeomorph_dist_le (q q' : UnitSpace) :
    dist (d.coordinateHomeomorph q) (d.coordinateHomeomorph q') ≤ d.coordinateForward*dist q q' := by
  have hc := d.radialHomeomorph_lipschitz.dist_le_mul (collarCross q) (collarCross q')
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (collarCross_dist_le q q')
    (show (0:ℝ) ≤ ((2*d.upperNN+d.upperNN : NNReal) : ℝ) from NNReal.coe_nonneg _))
  have hj := collarJoin_dist_le (d.radialHomeomorph (collarCross q))
    (d.radialHomeomorph (collarCross q')) (q 2) (q' 2)
  change dist (d.coordinateHomeomorph q) (d.coordinateHomeomorph q') ≤ _ at hj
  dsimp [coordinateForward]
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at hc'
  nlinarith [coordinate_abs_sub_le_dist q q' 2]

theorem coordinateHomeomorph_symm_dist_le (q q' : UnitSpace) :
    dist (d.coordinateHomeomorph.symm q) (d.coordinateHomeomorph.symm q') ≤ d.coordinateInverse*dist q q' := by
  have hc := d.radialHomeomorph_symm_lipschitz.dist_le_mul (collarCross q) (collarCross q')
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (collarCross_dist_le q q')
    (show (0:ℝ) ≤ ((2*d.inverseNN+d.inverseNN : NNReal) : ℝ) from NNReal.coe_nonneg _))
  have hj := collarJoin_dist_le (d.radialHomeomorph.symm (collarCross q))
    (d.radialHomeomorph.symm (collarCross q')) (q 2) (q' 2)
  change dist (d.coordinateHomeomorph.symm q) (d.coordinateHomeomorph.symm q') ≤ _ at hj
  dsimp [coordinateInverse]
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at hc'
  nlinarith [coordinate_abs_sub_le_dist q q' 2]

end CollarSqueezeData
end RicciVerification.Grushin.Wu
end
