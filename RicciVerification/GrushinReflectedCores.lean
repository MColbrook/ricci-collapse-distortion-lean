module

public import RicciVerification.GrushinParentFaces

/-! Exact reflection symmetry of the literal physical Wu child unions.
Finite signed integer-box certificates are lifted to the actual Euclidean
reflections and whole sets. No infinite or ambient-annulus map is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def reverseUnit (j : Fin 49) : Fin 49 := ⟨48-j.val,by omega⟩
def reverseComponent (a : Fin 2) : Fin 2 := ⟨1-a.val,by omega⟩

@[simp] theorem reverseUnit_reverseUnit (j : Fin 49) : reverseUnit (reverseUnit j)=j := by
  apply Fin.ext
  dsimp [reverseUnit]
  omega

def iReflectBox (B : IntegerBox) : IntegerBox where
  lower := ![B.lower 0,B.lower 1,98-B.upper 2]
  upper := ![B.upper 0,B.upper 1,98-B.lower 2]

def lReflectBox (B : IntegerBox) : IntegerBox where
  lower := ![B.lower 0,49-B.upper 2,49-B.upper 1]
  upper := ![B.upper 0,49-B.lower 2,49-B.lower 1]

theorem source_reflected_child_boxes :
    (∀(j : Fin 49)(a : Fin 2)(r : Fin 3),
      (iReflectBox (iChildBox j a)).lower r=(iChildBox (reverseUnit j) (reverseComponent a)).lower r ∧
      (iReflectBox (iChildBox j a)).upper r=(iChildBox (reverseUnit j) (reverseComponent a)).upper r) ∧
    (∀(j : Fin 49)(a : Fin 2)(r : Fin 3),
      (lReflectBox (lChildBox j a)).lower r=(lChildBox (reverseUnit j) (reverseComponent a)).lower r ∧
      (lReflectBox (lChildBox j a)).upper r=(lChildBox (reverseUnit j) (reverseComponent a)).upper r) := by decide

private theorem forall_three_iff (P : Fin 3→Prop) : (∀r,P r) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ r
    fin_cases r <;> assumption

private theorem actual_box_congr {a b : IntegerBox}
    (h : ∀r : Fin 3,a.lower r=b.lower r ∧ a.upper r=b.upper r) (d : ℝ) :
    scaledIntegerBox d a=scaledIntegerBox d b := by
  ext q
  simp only [scaledIntegerBox,Set.mem_setOf_eq]
  simp_rw [(h _).1,(h _).2]

theorem iBlockReflection_involution (q : UnitSpace) :
    iBlockReflection (iBlockReflection q)=q := by
  ext r
  fin_cases r <;> norm_num [iBlockReflection] <;> ring

def iReflectionHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun := iBlockReflection
  invFun := iBlockReflection
  left_inv := iBlockReflection_involution
  right_inv := iBlockReflection_involution
  continuous_toFun := by
    unfold iBlockReflection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  continuous_invFun := by
    unfold iBlockReflection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop

theorem iBlockReflection_dist (q q' : UnitSpace) :
    dist (iBlockReflection q) (iBlockReflection q')=dist q q' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [iBlockReflection]
  ring

theorem iBlockReflection_box_mem (B : IntegerBox) (q : UnitSpace) :
    iBlockReflection q∈scaledIntegerBox 14 B ↔ q∈scaledIntegerBox 14 (iReflectBox B) := by
  simp only [scaledIntegerBox,forall_three_iff]
  constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩
  all_goals norm_num [iBlockReflection,iReflectBox] at h0 h1 h2 h3 h4 h5 ⊢
  all_goals exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem iBlockReflection_image_box (B : IntegerBox) :
    iBlockReflection '' scaledIntegerBox 14 B=scaledIntegerBox 14 (iReflectBox B) := by
  change iReflectionHomeomorph '' scaledIntegerBox 14 B=_
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  exact iBlockReflection_box_mem B q

theorem lBlockReflection_involution (q : UnitSpace) :
    lBlockReflection (lBlockReflection q)=q := by
  ext r
  fin_cases r <;> norm_num [lBlockReflection] <;> ring

def lReflectionHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun := lBlockReflection
  invFun := lBlockReflection
  left_inv := lBlockReflection_involution
  right_inv := lBlockReflection_involution
  continuous_toFun := by
    unfold lBlockReflection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  continuous_invFun := by
    unfold lBlockReflection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop

theorem lBlockReflection_dist (q q' : UnitSpace) :
    dist (lBlockReflection q) (lBlockReflection q')=dist q q' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [lBlockReflection]
  ring

theorem lBlockReflection_box_mem (B : IntegerBox) (q : UnitSpace) :
    lBlockReflection q∈scaledIntegerBox 14 B ↔ q∈scaledIntegerBox 14 (lReflectBox B) := by
  simp only [scaledIntegerBox,forall_three_iff]
  constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩
  all_goals norm_num [lBlockReflection,lReflectBox] at h0 h1 h2 h3 h4 h5 ⊢
  all_goals exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem lBlockReflection_image_box (B : IntegerBox) :
    lBlockReflection '' scaledIntegerBox 14 B=scaledIntegerBox 14 (lReflectBox B) := by
  change lReflectionHomeomorph '' scaledIntegerBox 14 B=_
  rw [Homeomorph.image_eq_preimage_symm]
  ext q
  exact lBlockReflection_box_mem B q

/-- The actual reflection maps each whole physical child onto its reversed child. -/
theorem iBlockReflection_image_child (j : Fin 49) :
    iBlockReflection '' iChildBlock j=iChildBlock (reverseUnit j) := by
  rw [iChildBlock_eq_boxes,Set.image_union,iBlockReflection_image_box,iBlockReflection_image_box,
    actual_box_congr (source_reflected_child_boxes.1 j 0) 14,
    actual_box_congr (source_reflected_child_boxes.1 j 1) 14,iChildBlock_eq_boxes]
  simp only [reverseComponent]
  exact Set.union_comm _ _

/-- The entire literal source thick core is reflection invariant. -/
theorem iBlockReflection_image_core : iBlockReflection '' iThickCore=iThickCore := by
  change iBlockReflection '' (⋃j : Fin 49,iChildBlock j)=⋃j : Fin 49,iChildBlock j
  rw [Set.image_iUnion]
  simp_rw [iBlockReflection_image_child]
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨reverseUnit j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨reverseUnit j,?_⟩
    simpa only [reverseUnit_reverseUnit] using hj

theorem iBlockReflection_mem_core_iff (q : UnitSpace) :
    q∈iThickCore ↔ iBlockReflection q∈iThickCore := by
  have himage (x : UnitSpace) (hx : x∈iThickCore) : iBlockReflection x∈iThickCore := by
    rw [←iBlockReflection_image_core]
    exact Set.mem_image_of_mem _ hx
  constructor
  · exact himage q
  · intro hq
    simpa only [iBlockReflection_involution] using himage (iBlockReflection q) hq

/-- A genuine isometric involution of the entire physical finite core. -/
def iCoreReflectionHomeomorph : iThickCore≃ₜiThickCore :=
  iReflectionHomeomorph.subtype iBlockReflection_mem_core_iff

/-- The actual reflection maps each whole physical child onto its reversed child. -/
theorem lBlockReflection_image_child (j : Fin 49) :
    lBlockReflection '' lChildBlock j=lChildBlock (reverseUnit j) := by
  rw [lChildBlock_eq_boxes,Set.image_union,lBlockReflection_image_box,lBlockReflection_image_box,
    actual_box_congr (source_reflected_child_boxes.2 j 0) 14,
    actual_box_congr (source_reflected_child_boxes.2 j 1) 14,lChildBlock_eq_boxes]
  simp only [reverseComponent]
  exact Set.union_comm _ _

/-- The entire literal source thick core is reflection invariant. -/
theorem lBlockReflection_image_core : lBlockReflection '' lThickCore=lThickCore := by
  change lBlockReflection '' (⋃j : Fin 49,lChildBlock j)=⋃j : Fin 49,lChildBlock j
  rw [Set.image_iUnion]
  simp_rw [lBlockReflection_image_child]
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨reverseUnit j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨reverseUnit j,?_⟩
    simpa only [reverseUnit_reverseUnit] using hj

theorem lBlockReflection_mem_core_iff (q : UnitSpace) :
    q∈lThickCore ↔ lBlockReflection q∈lThickCore := by
  have himage (x : UnitSpace) (hx : x∈lThickCore) : lBlockReflection x∈lThickCore := by
    rw [←lBlockReflection_image_core]
    exact Set.mem_image_of_mem _ hx
  constructor
  · exact himage q
  · intro hq
    simpa only [lBlockReflection_involution] using himage (lBlockReflection q) hq

/-- A genuine isometric involution of the entire physical finite core. -/
def lCoreReflectionHomeomorph : lThickCore≃ₜlThickCore :=
  lReflectionHomeomorph.subtype lBlockReflection_mem_core_iff

end RicciVerification.Grushin.Wu
end
