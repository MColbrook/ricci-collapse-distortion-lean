module

public import RicciVerification.TruncatedBaseGeometry
public import RicciVerification.WarpedMetric

/-! Actual smooth inclusion of a positive truncation into the paper's
positive radial base, with its exact native derivative. Both coordinate
systems use the original Cartesian/group coordinates. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def truncatedToPositive {δ : ℝ} (hδ : 0<δ) {m : ℕ} (a : TruncatedBase δ m) :
    Cartesian.WarpedBase m := (⟨Reduced.radial a.val,hδ.trans a.property⟩,a.val.2)

 theorem truncatedToPositive_comp {δ : ℝ} (hδ : 0<δ) (m : ℕ) :
    (@Cartesian.warpedBaseToReduced m) ∘ truncatedToPositive hδ=
      (Subtype.val : TruncatedBase δ m → Reduced.Space m) := by
  funext a
  apply Prod.ext
  · funext i
    have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
    change Reduced.radial a.val=a.val.1 i
    rw [hi]
    rfl
  · rfl

 theorem truncatedToPositive_contMDiff {δ : ℝ} (hδ : 0<δ) (m : ℕ) :
    ContMDiff 𝓘(ℝ,Reduced.Space m) (Cartesian.warpedBaseModel m) ∞ (@truncatedToPositive δ hδ m) := by
  have hr : ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,ℝ) ∞
      (fun a : TruncatedBase δ m => Reduced.radial a.val) :=
    (Cartesian.du 0 m 0).contDiff.contMDiff.comp
      (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞))
  have hpos : ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,ℝ) ∞
      (fun a : TruncatedBase δ m => (truncatedToPositive hδ a).1) :=
    (ContMDiff.subtypeVal_comp_iff Cartesian.positiveRadii _).mp hr
  have hgroup : ContMDiff 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Cartesian.GroupCoordinates m) ∞
      (fun a : TruncatedBase δ m => a.val.2) :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Cartesian.GroupCoordinates m)).contDiff.contMDiff.comp
      (contMDiff_subtypeVal (I := 𝓘(ℝ,Reduced.Space m)) (n := ∞))
  exact hpos.prodMk hgroup

 theorem truncatedToPositive_mfderiv {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a : TruncatedBase δ m)
    (v : TangentSpace 𝓘(ℝ,Reduced.Space m) a) :
    Cartesian.warpedBaseLinear m (mfderiv 𝓘(ℝ,Reduced.Space m) (Cartesian.warpedBaseModel m)
      (truncatedToPositive hδ) a v)=tangentSpaceOpenEquiv a v := by
  rw [←Cartesian.warpedBaseToReduced_mvfderiv]
  change mfderiv (Cartesian.warpedBaseModel m) 𝓘(ℝ,Reduced.Space m) Cartesian.warpedBaseToReduced
    (truncatedToPositive hδ a)
    (mfderiv 𝓘(ℝ,Reduced.Space m) (Cartesian.warpedBaseModel m) (truncatedToPositive hδ) a v)=_
  rw [←mfderiv_comp_apply a
    ((Cartesian.warpedBaseToReduced_contMDiff m).mdifferentiableAt (by simp))
    ((truncatedToPositive_contMDiff hδ m).mdifferentiableAt (by simp)),
    truncatedToPositive_comp,mfderiv_subtype_val]
  rfl

 theorem truncatedToPositive_injective {δ : ℝ} {m : ℕ} (hδ : 0<δ) :
    Function.Injective (@truncatedToPositive δ hδ m) := by
  intro a b hab
  apply Subtype.ext
  have h := congrArg (@Cartesian.warpedBaseToReduced m) hab
  change ((@Cartesian.warpedBaseToReduced m) ∘ truncatedToPositive hδ) a=
    ((@Cartesian.warpedBaseToReduced m) ∘ truncatedToPositive hδ) b at h
  simpa only [truncatedToPositive_comp] using h

 theorem truncatedToPositive_injective_mfderiv {δ : ℝ} {m : ℕ} (hδ : 0<δ) (a : TruncatedBase δ m) :
    Function.Injective (mfderiv 𝓘(ℝ,Reduced.Space m) (Cartesian.warpedBaseModel m)
      (truncatedToPositive hδ) a) := by
  intro u v huv
  apply (tangentSpaceOpenEquiv a).injective
  rw [←truncatedToPositive_mfderiv hδ a u,←truncatedToPositive_mfderiv hδ a v,huv]

#print axioms truncatedToPositive_comp
#print axioms truncatedToPositive_contMDiff
#print axioms truncatedToPositive_mfderiv
#print axioms truncatedToPositive_injective
#print axioms truncatedToPositive_injective_mfderiv

end
end RicciVerification.Blowdown
