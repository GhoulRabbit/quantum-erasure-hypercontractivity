import Erasure.Chords

/-! The two competing upper bounds on the squared scale are equal at 2r/(r+1). -/
namespace Flag
open Real Set
noncomputable section
set_option maxHeartbeats 1300000

def bend (r z : ℝ) := log (1+r*z) - log (1-z)

lemma bendChord {r z v : ℝ} (hr : 1 < r) (hz : 0 < z) (hv : z ≤ v)
    (hb : 2*r*v = r-1) : bend r v / v ≤ bend r z / z := by
  have hr0 : 0 < r := by linarith
  have hv1 : v < 1 := by nlinarith
  have pos (x : ℝ) (hx : x ∈ Icc 0 v) : 0 < (1+r*x)*(1-x) :=
    mul_pos (by have := hx.1; positivity) (by linarith [hx.2])
  let g := fun x : ℝ => (r+1)/((1+r*x)*(1-x))
  have h : (bend r v - bend r 0) / (v-0) ≤ (bend r z - bend r 0) / (z-0) := by
    apply chord (g:=g) hz hv
    · intro x hx
      have hxp := hx.1
      have hp : 0 < 1+r*x := by positivity
      have hm : 0 < 1-x := by linarith [hx.2]
      have hi := hasDerivAt_id' x
      have hd := ((((hi.const_mul r).const_add 1).log hp.ne').sub
        ((hi.const_sub 1).log hm.ne'))
      unfold bend g
      convert hd using 1
      field_simp
      ring
    · intro x hx y hy hxy
      refine div_le_div_of_nonneg_left (by linarith) (pos x hx) ?_
      have ha : 0 ≤ r-1-r*(x+y) := by nlinarith [hx.2,hy.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) ha]
  simpa only [bend, mul_zero, add_zero, sub_zero, log_one] using h

lemma lowLog {r t : ℝ} (hr : 1 < r) (ht : 1 < t)
    (hl : (r+1)*t ≤ 2*r) :
    2*r*(t-1)*log r ≤ t*(r-1)*log ((r+1)*t-r) := by
  have hp : 0 < r := by linarith
  have h1 : 0 < r-1 := by linarith
  have h2 : 0 < t-1 := by linarith
  have ht0 : 0 < t := by linarith
  let z := (t-1)/t
  let v := (r-1)/(2*r)
  have hz : 0 < z := by unfold z; positivity
  have hv : 0 < v := by unfold v; positivity
  have hvz : z ≤ v := by
    unfold v z
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hvv : 2*r*v=r-1 := by unfold v; field_simp
  have ev : bend r v = log r := by
    unfold bend
    rw [← Real.log_div (by positivity) (show 1-v ≠ 0 by nlinarith)]
    congr 1
    rw [div_eq_iff (show 1-v ≠ 0 by nlinarith)]
    nlinarith
  have ez : bend r z = log ((r+1)*t-r) := by
    have hz1 : z < 1 := (div_lt_one ht0).mpr (by linarith)
    unfold bend
    rw [← Real.log_div (by positivity) (by linarith)]
    congr 1
    unfold z
    field_simp
    ring
  have h := bendChord hr hz hvz hvv
  rw [ev, ez, div_le_div_iff₀ hv hz] at h
  unfold z v at h
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ ht0 (by positivity)] at h
  linarith

end
end Flag
