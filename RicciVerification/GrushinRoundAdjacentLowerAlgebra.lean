module

public import RicciVerification.GrushinRoundChildEndpointBounds

/-! Exact lower-bound algebra for adjacent children. Positive reference
normals control the two source endpoint heights and actual image-to-cap
legs. A shared filled face supplies transverse control. All radial
weights and distances may vanish; the proof never divides by them. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem adjacent_pair_lower_sq_algebra (L B K r s e h l t n m E v w c : ℝ)
    (hL : 1≤L) (hB : 1≤B) (hK : 1≤K)
    (hr : 0≤r) (hs : 0≤s) (he : 0≤e) (hh : 0≤h) (hl : 0≤l) (ht : 0≤t)
    (hn : 0≤n) (hm : 0≤m) (hE : 0≤E) (hv : 0≤v) (hw : 0≤w) (hc : 0≤c)
    (hgap : n+m≤E) (hge : l+t≤e) (hhe : h≤e) (hsource : e^2=h^2+(l+t)^2)
    (hleft : l^2≤L*(r+l)*n^2) (hright : t^2≤L*(s+t)*m^2)
    (hvNormal : v^2≤B*n^2) (hwNormal : w^2≤B*m^2)
    (hcapTri : c≤v+E+w) (hcap : h^2≤K*(r+s+h)*c^2) :
    e^2≤(3*K*(2*B+1)+2*L)*(r+s+e)*E^2 := by
  have hL0 : 0≤L := by linarith only [hL]
  have hB0 : 0≤B := by linarith only [hB]
  have hK0 : 0≤K := by linarith only [hK]
  have hR0 : 0≤r+s+e := by positivity
  have hnE : n≤E := by linarith only [hgap,hm]
  have hmE : m≤E := by linarith only [hgap,hn]
  have hn2 := pow_le_pow_left₀ hn hnE 2
  have hm2 := pow_le_pow_left₀ hm hmE 2
  have hln := mul_le_mul_of_nonneg_left hn2 (mul_nonneg hL0 (add_nonneg hr hl))
  have htm := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hL0 (add_nonneg hs ht))
  have hsum : l^2+t^2≤L*(r+s+l+t)*E^2 := by nlinarith only [hleft,hright,hln,htm]
  have hweight : r+s+l+t≤r+s+e := by linarith only [hge]
  have hp := mul_le_mul_of_nonneg_right hweight (mul_nonneg hL0 (sq_nonneg E))
  have hheight : (l+t)^2≤2*L*(r+s+e)*E^2 := by nlinarith only [hsum,hp,sq_nonneg (l-t)]
  have hbn := mul_le_mul_of_nonneg_left hn2 hB0
  have hbm := mul_le_mul_of_nonneg_left hm2 hB0
  have hcap2 := (sq_le_sq₀ hc (by positivity : 0≤v+E+w)).2 hcapTri
  have hthree : (v+E+w)^2≤3*(v^2+E^2+w^2) := by
    nlinarith only [sq_nonneg (v-E),sq_nonneg (v-w),sq_nonneg (E-w)]
  have hcE : c^2≤3*(2*B+1)*E^2 := by nlinarith only [hcap2,hthree,hvNormal,hwNormal,hbn,hbm]
  have hcapWeight : r+s+h≤r+s+e := by linarith only [hhe]
  have hscale := mul_le_mul_of_nonneg_right hcapWeight (mul_nonneg hK0 (sq_nonneg c))
  have hcross : h^2≤K*(r+s+e)*c^2 := by nlinarith only [hcap,hscale]
  have hscale2 := mul_le_mul_of_nonneg_left hcE (mul_nonneg hK0 hR0)
  nlinarith only [hsource,hheight,hcross,hscale2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.adjacent_pair_lower_sq_algebra
