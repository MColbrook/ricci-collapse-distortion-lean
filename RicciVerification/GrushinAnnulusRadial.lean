module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The genuine argument-preserving round-to-square annulus map in Wu's
finite building construction. Both domains and the inverse are explicit.
This is the radial cross-section map, not the physical core-tube extension. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

abbrev CrossSpace := EuclideanSpace ℝ (Fin 2)

def crossGauge (x : CrossSpace) : ℝ := max |x 0| |x 1|

theorem crossGauge_nonneg (x : CrossSpace) : 0 ≤ crossGauge x :=
  (abs_nonneg (x 0)).trans (le_max_left _ _)

theorem crossGauge_le_norm (x : CrossSpace) : crossGauge x ≤ ‖x‖ := by
  apply max_le
  all_goals simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x _

theorem norm_le_two_crossGauge (x : CrossSpace) : ‖x‖ ≤ 2*crossGauge x := by
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at hn
  have h0 : |x 0| ≤ crossGauge x := le_max_left _ _
  have h1 : |x 1| ≤ crossGauge x := le_max_right _ _
  have hg := crossGauge_nonneg x
  have h0sq := pow_le_pow_left₀ (abs_nonneg (x 0)) h0 2
  have h1sq := pow_le_pow_left₀ (abs_nonneg (x 1)) h1 2
  rw [sq_abs] at h0sq h1sq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hg)).mp
  nlinarith [sq_nonneg (crossGauge x)]

theorem crossGauge_pos_of_norm_pos {x : CrossSpace} (hx : 0<‖x‖) : 0<crossGauge x := by
  linarith [norm_le_two_crossGauge x]

theorem continuous_crossGauge : Continuous crossGauge := by
  unfold crossGauge
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).abs).max
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).abs)

theorem crossGauge_smul (c : ℝ) (x : CrossSpace) : crossGauge (c • x)=|c| *crossGauge x := by
  simp only [crossGauge,PiLp.smul_apply,smul_eq_mul,abs_mul]
  by_cases h : |x 0| ≤ |x 1|
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h (abs_nonneg c))]
  · have h' : |x 1| ≤ |x 0| := le_of_not_ge h
    rw [max_eq_left h',max_eq_left (mul_le_mul_of_nonneg_left h' (abs_nonneg c))]

/-- The actual outer square gauge at round Euclidean radius r. -/
def squareRadius (r : ℝ) : ℝ := 3*((7/8)*r+1/8)

def inverseSquareRadius (R : ℝ) : ℝ := (8/21)*R-1/7

theorem squareRadius_pos {r : ℝ} (hr : 0 ≤ r) : 0<squareRadius r := by
  unfold squareRadius
  linarith

@[simp] theorem inverseSquareRadius_squareRadius (r : ℝ) :
    inverseSquareRadius (squareRadius r)=r := by unfold squareRadius inverseSquareRadius; ring

@[simp] theorem squareRadius_inverseSquareRadius (R : ℝ) :
    squareRadius (inverseSquareRadius R)=R := by unfold squareRadius inverseSquareRadius; ring

def roundCrossAnnulus : Set CrossSpace := {x | ‖x‖∈Icc (1/49 : ℝ) 1}
def squareCrossAnnulus : Set CrossSpace := {x | crossGauge x∈Icc (3/7 : ℝ) 3}

def roundToSquare (x : CrossSpace) : CrossSpace := (squareRadius ‖x‖/crossGauge x) • x
def squareToRound (y : CrossSpace) : CrossSpace := (inverseSquareRadius (crossGauge y)/‖y‖) • y

theorem roundToSquare_gauge {x : CrossSpace} (hx : 0<‖x‖) :
    crossGauge (roundToSquare x)=squareRadius ‖x‖ := by
  have hg := crossGauge_pos_of_norm_pos hx
  unfold roundToSquare
  rw [crossGauge_smul,abs_of_pos (div_pos (squareRadius_pos (norm_nonneg _)) hg)]
  exact div_mul_cancel₀ _ hg.ne'

theorem roundToSquare_norm {x : CrossSpace} (hx : 0<‖x‖) :
    ‖roundToSquare x‖=(squareRadius ‖x‖/crossGauge x)*‖x‖ := by
  unfold roundToSquare
  rw [norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos (squareRadius_pos (norm_nonneg _)) (crossGauge_pos_of_norm_pos hx))]

theorem inverseSquareRadius_pos {y : CrossSpace} (hy : y∈squareCrossAnnulus) :
    0 < inverseSquareRadius (crossGauge y) := by
  unfold inverseSquareRadius
  linarith [hy.1]

theorem squareAnnulus_norm_pos {y : CrossSpace} (hy : y∈squareCrossAnnulus) : 0<‖y‖ := by
  have hh := crossGauge_le_norm y
  linarith [hy.1]

theorem squareToRound_norm {y : CrossSpace} (hy : y∈squareCrossAnnulus) :
    ‖squareToRound y‖=inverseSquareRadius (crossGauge y) := by
  unfold squareToRound
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos
    (div_pos (inverseSquareRadius_pos hy) (squareAnnulus_norm_pos hy))]
  exact div_mul_cancel₀ _ (squareAnnulus_norm_pos hy).ne'

theorem squareToRound_gauge {y : CrossSpace} (hy : y∈squareCrossAnnulus) :
    crossGauge (squareToRound y)=
      (inverseSquareRadius (crossGauge y)/‖y‖)*crossGauge y := by
  unfold squareToRound
  rw [crossGauge_smul,abs_of_pos (div_pos (inverseSquareRadius_pos hy) (squareAnnulus_norm_pos hy))]

theorem roundToSquare_mem {x : CrossSpace} (hx : x∈roundCrossAnnulus) :
    roundToSquare x∈squareCrossAnnulus := by
  have hp : 0<‖x‖ := by linarith [hx.1]
  change crossGauge (roundToSquare x)∈Icc (3/7 : ℝ) 3
  rw [roundToSquare_gauge hp]
  constructor <;> unfold squareRadius <;> linarith [hx.1,hx.2]

theorem squareToRound_mem {y : CrossSpace} (hy : y∈squareCrossAnnulus) :
    squareToRound y∈roundCrossAnnulus := by
  change ‖squareToRound y‖∈Icc (1/49 : ℝ) 1
  rw [squareToRound_norm hy]
  constructor <;> unfold inverseSquareRadius <;> linarith [hy.1,hy.2]

theorem squareToRound_roundToSquare {x : CrossSpace} (hx : x∈roundCrossAnnulus) :
    squareToRound (roundToSquare x)=x := by
  have hp : 0<‖x‖ := by linarith [hx.1]
  have hg := crossGauge_pos_of_norm_pos hp
  have hs := squareRadius_pos (norm_nonneg x)
  unfold squareToRound
  rw [roundToSquare_gauge hp,roundToSquare_norm hp,inverseSquareRadius_squareRadius]
  unfold roundToSquare
  rw [smul_smul]
  have hc : (‖x‖/(squareRadius ‖x‖/crossGauge x*‖x‖))*(squareRadius ‖x‖/crossGauge x)=1 := by
    field_simp [hp.ne',hg.ne',hs.ne']
  rw [hc,one_smul]

theorem roundToSquare_squareToRound {y : CrossSpace} (hy : y∈squareCrossAnnulus) :
    roundToSquare (squareToRound y)=y := by
  have hp := squareAnnulus_norm_pos hy
  have hg : 0<crossGauge y := by linarith [hy.1]
  have hr := inverseSquareRadius_pos hy
  unfold roundToSquare
  rw [squareToRound_norm hy,squareToRound_gauge hy,squareRadius_inverseSquareRadius]
  unfold squareToRound
  rw [smul_smul]
  have hc : (crossGauge y/((inverseSquareRadius (crossGauge y)/‖y‖)*crossGauge y))*
      (inverseSquareRadius (crossGauge y)/‖y‖)=1 := by
    field_simp [hp.ne',hg.ne',hr.ne']
  rw [hc,one_smul]

theorem continuous_roundToSquare : Continuous (fun x : roundCrossAnnulus => roundToSquare x) := by
  unfold roundToSquare
  apply Continuous.smul (f:=fun x : roundCrossAnnulus => squareRadius ‖(x : CrossSpace)‖/crossGauge x)
    (g:=fun x : roundCrossAnnulus => (x : CrossSpace))
  · apply Continuous.div
    · unfold squareRadius
      fun_prop
    · exact continuous_crossGauge.comp continuous_subtype_val
    · intro x
      exact (crossGauge_pos_of_norm_pos (by linarith [x.property.1])).ne'
  · exact continuous_subtype_val

theorem continuous_squareToRound : Continuous (fun y : squareCrossAnnulus => squareToRound y) := by
  unfold squareToRound
  apply Continuous.smul (f:=fun y : squareCrossAnnulus => inverseSquareRadius (crossGauge y)/‖(y : CrossSpace)‖)
    (g:=fun y : squareCrossAnnulus => (y : CrossSpace))
  · apply Continuous.div
    · unfold inverseSquareRadius
      exact (continuous_const.mul (continuous_crossGauge.comp continuous_subtype_val)).sub continuous_const
    · fun_prop
    · intro y
      exact (squareAnnulus_norm_pos y.property).ne'
  · exact continuous_subtype_val

/-- Genuine explicit argument-preserving homeomorphism of the two closed source annuli. -/
def radialAnnulusHomeomorph : roundCrossAnnulus≃ₜsquareCrossAnnulus where
  toFun x := ⟨roundToSquare x,roundToSquare_mem x.property⟩
  invFun y := ⟨squareToRound y,squareToRound_mem y.property⟩
  left_inv x := Subtype.ext (squareToRound_roundToSquare x.property)
  right_inv y := Subtype.ext (roundToSquare_squareToRound y.property)
  continuous_toFun := continuous_roundToSquare.subtype_mk _
  continuous_invFun := continuous_squareToRound.subtype_mk _

end RicciVerification.Grushin.Wu
end
