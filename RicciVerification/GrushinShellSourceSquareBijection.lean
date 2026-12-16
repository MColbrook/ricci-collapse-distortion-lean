module

public import RicciVerification.GrushinShellSourceSquarePoint
public import RicciVerification.GrushinSquareRadialFrontier

/-! Genuine source square-annulus radial coverage and injectivity. The
variable-radius angle is obtained from the ACTUAL square-frontier sphere
homeomorphism, with explicit radius and closed time bounds. No radial
surjectivity or inverse is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] squareRadialSphereHomeomorph

 theorem iShellSourceSquarePoint_injective :
    Function.Injective (fun a : AngularContractionTime×sphere (0 : CrossSpace) 1 => iShellSourceSquarePoint a.1 a.2) := by
  rintro ⟨s,θ⟩ ⟨t,ψ⟩ h
  have hg := congrArg crossGauge h
  rw [iShellSourceSquarePoint_gauge,iShellSourceSquarePoint_gauge] at hg
  have hst : (s : ℝ)=(t : ℝ) := by
    unfold iShellSourceSquareRadius at hg
    linarith only [hg]
  have hn := congrArg NormedSpace.normalize h
  rw [iShellSourceSquarePoint_normalize,iShellSourceSquarePoint_normalize] at hn
  exact Prod.ext (Subtype.ext hst) (Subtype.ext hn)

 theorem iShellSourceSquarePoint_surjective {x : CrossSpace} (hx : x∈squareCrossAnnulus) :
    ∃a : AngularContractionTime×sphere (0 : CrossSpace) 1,iShellSourceSquarePoint a.1 a.2=x := by
  let r : ℝ := crossGauge x
  change r∈Icc (3/7 : ℝ) 3 at hx
  have hr : 0<r := (show (0 : ℝ)<3/7 by norm_num).trans_le hx.1
  let R : NNReal := ⟨r,hr.le⟩
  have hR : 0<R := by change (0 : ℝ)<r;exact hr
  have hfront : x∈frontier (referenceSectionRectangle (R : ℝ) R 0) :=
    (referenceSquare_frontier_iff hR x).mpr rfl
  let θ : sphere (0 : CrossSpace) 1 := (squareRadialSphereHomeomorph hR).symm ⟨x,hfront⟩
  let s : AngularContractionTime := ⟨(7/18)*(r-3/7),by
    constructor <;> linarith only [hx.1,hx.2]⟩
  have hs : iShellSourceSquareRadius s=r := by
    change 3/7+(18/7)*((7/18)*(r-3/7))=r
    ring
  have hθ : (squareRadialSphereHomeomorph hR θ : CrossSpace)=x := by
    have he := congrArg (fun q : frontier (referenceSectionRectangle (R : ℝ) R 0) => (q : CrossSpace))
      ((squareRadialSphereHomeomorph hR).apply_symm_apply ⟨x,hfront⟩)
    exact he
  have he : (squareRadialSphereHomeomorph hR θ : CrossSpace)=r • unitSquareDirection θ := by
    rw [squareRadialSphereHomeomorph_apply,unitSquareDirection,smul_smul]
    change (r/crossGauge (θ : CrossSpace)) • (θ : CrossSpace)=
      (r*(1/crossGauge (θ : CrossSpace))) • (θ : CrossSpace)
    congr 1
    ring
  refine ⟨(s,θ),?_⟩
  change iShellSourceSquareRadius s • unitSquareDirection θ=x
  rw [hs]
  exact he.symm.trans hθ

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_injective
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_surjective
