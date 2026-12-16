module

public import RicciVerification.IntegerRunCharges

/-! Translation covariance of actual integer cuts, crossings and runs.
All finite sets and endpoint locations are constructed. The arguments
reuse pinned Mathlib finite images and extrema, with original Apache2
attribution. These identities add no regularity or corona assumption. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
namespace RicciVerification.L1Perimeter.IntegerRuns
noncomputable section

 def translateCut (S : Finset ℤ) (k : ℤ) : Finset ℤ := S.image (fun x => x-k)

 theorem mem_translateCut (S : Finset ℤ) (k n : ℤ) :
    n∈translateCut S k ↔ n+k∈S := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    have hh : x=n+k := by omega
    simpa only [hh] using hx
  · intro h
    exact Finset.mem_image.mpr ⟨n+k,h,by omega⟩

 theorem mem_crossingStarts_translate (S : Finset ℤ) (k n : ℤ) :
    n∈crossingStarts (translateCut S k) ↔ n+k∈crossingStarts S := by
  rw [mem_crossingStarts,mem_crossingStarts,mem_translateCut,mem_translateCut]
  have he : n+1+k=n+k+1 := by omega
  rw [he]

 theorem futureCrossings_translate_nonempty (S : Finset ℤ) (k p : ℤ) :
    (futureCrossings (translateCut S k) p).Nonempty ↔
      (futureCrossings S (p+k)).Nonempty := by
  constructor
  · rintro ⟨q,hq⟩
    have hq' := Finset.mem_filter.mp hq
    exact ⟨q+k,Finset.mem_filter.mpr
      ⟨(mem_crossingStarts_translate S k q).mp hq'.1,by omega⟩⟩
  · rintro ⟨q,hq⟩
    have hq' := Finset.mem_filter.mp hq
    refine ⟨q-k,Finset.mem_filter.mpr ⟨?_,by omega⟩⟩
    apply (mem_crossingStarts_translate S k (q-k)).mpr
    simpa using hq'.1

 theorem mem_runTags_translate (S : Finset ℤ) (k p : ℤ) :
    p∈runTags (translateCut S k) ↔ p+k∈runTags S := by
  simp only [runTags,Finset.mem_filter,mem_crossingStarts_translate,
    futureCrossings_translate_nonempty]

 theorem nextCrossing_translate {S : Finset ℤ} {k p : ℤ}
    (hp : p+k∈runTags S) :
    nextCrossing (translateCut S k) p+k=nextCrossing S (p+k) := by
  have hpt := (mem_runTags_translate S k p).mpr hp
  have hs := nextCrossing_spec hp
  have ht := nextCrossing_spec hpt
  have hle := hs.2.2 (nextCrossing (translateCut S k) p+k)
    ((mem_crossingStarts_translate S k _).mp ht.2.1) (by omega)
  have hcross : nextCrossing S (p+k)-k∈crossingStarts (translateCut S k) := by
    apply (mem_crossingStarts_translate S k _).mpr
    simpa using hs.2.1
  have hge := ht.2.2 (nextCrossing S (p+k)-k) hcross (by omega)
  omega

 theorem mem_run_translate {S : Finset ℤ} {k p : ℤ}
    (hp : p+k∈runTags S) (n : ℤ) :
    n∈run (translateCut S k) p ↔ n+k∈run S (p+k) := by
  have he := nextCrossing_translate hp
  simp only [run,Finset.mem_Ioc]
  omega

 theorem runLength_translate {S : Finset ℤ} {k p : ℤ}
    (hp : p+k∈runTags S) : runLength (translateCut S k) p=runLength S (p+k) := by
  have he := nextCrossing_translate hp
  unfold runLength
  congr 1
  omega

 theorem runScale_translate {S : Finset ℤ} {k p : ℤ}
    (hp : p+k∈runTags S) : runScale (translateCut S k) p=runScale S (p+k) := by
  simp only [runScale,runLength_translate hp]

end
end RicciVerification.L1Perimeter.IntegerRuns

#print axioms RicciVerification.L1Perimeter.IntegerRuns.translateCut
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_translateCut
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_crossingStarts_translate
#print axioms RicciVerification.L1Perimeter.IntegerRuns.futureCrossings_translate_nonempty
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_runTags_translate
#print axioms RicciVerification.L1Perimeter.IntegerRuns.nextCrossing_translate
#print axioms RicciVerification.L1Perimeter.IntegerRuns.mem_run_translate
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runLength_translate
#print axioms RicciVerification.L1Perimeter.IntegerRuns.runScale_translate
