import Erasure.Chords

/-! The logarithmic comparison on the high side of the switch. -/
namespace Flag
open Real Set
noncomputable section
set_option maxHeartbeats 1200000

lemma top {t z : ℝ} (ht : 1 < t) (htz : t ≤ z) :
    z^2 * (z^2 - 1) * (1+t) / z ≤ (z^2+t)*(z^2-1) := by
  have hz : 1 < z := ht.trans_le htz
  have hp : 0 < z := by linarith
  rw [show z^2 * (z^2 - 1) * (1+t) / z = z*(1+t)*(z^2-1) by field_simp; ring]
  apply mul_le_mul_of_nonneg_right _ (by nlinarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr htz) (show 0 ≤ z-1 by linarith)]

lemma highNumerator {t y : ℝ} (ht : 1 < t) (hty : t^2 ≤ y) :
    y*(1+t)*log y ≤ (y+t)*(y-1) := by
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hty
  have hy := Real.sq_sqrt hy0.le
  have htz := (Real.le_sqrt ht0.le hy0.le).mpr hty
  have hz := Real.sqrt_pos_of_pos hy0
  have h := logRatio (ht.le.trans htz)
  rw [hy] at h
  have h' := top ht htz
  rw [hy] at h'
  refine le_trans ?_ h'
  rw [le_div_iff₀ hz]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ y*(1+t) by positivity)]

lemma highLog {r t : ℝ} (ht : 1 < t) (hr : t^2 ≤ r) :
    log t/(t-1) ≤ (r+t)*log r/(2*t*(r-1)) := by
  have ht0 : 0 < t := by linarith
  have hr1 : 0 < r-1 := by nlinarith
  let f := fun y : ℝ => (y+t)*log y/(y-1)
  have h : f (t^2) ≤ f r := by
    apply rises hr
    intro y hy
    have hy1 : 0 < y-1 := by nlinarith [hy.1]
    have hp : 0 < y := by linarith
    have hi := hasDerivAt_id' y
    have hd := ((hi.add_const t).mul (hi.log hp.ne')).div (hi.sub_const 1) hy1.ne'
    refine ⟨((y+t)*(y-1)-y*(1+t)*log y)/(y*(y-1)^2),
      div_nonneg (sub_nonneg.mpr (highNumerator ht hy.1)) (by positivity), ?_⟩
    unfold f
    convert hd using 1
    field_simp
    ring
  have ht1 : 0 < t-1 := by linarith
  have ht2 : 0 < t^2-1 := by nlinarith
  unfold f at h
  rw [log_pow, Nat.cast_ofNat] at h
  have he : (t^2+t)*(2*log t)/(t^2-1) = (log t/(t-1))*(2*t) := by
    field_simp
    ring
  rw [he] at h
  rw [show (r+t)*log r/(2*t*(r-1)) = ((r+t)*log r/(r-1))/(2*t) by simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  exact (le_div_iff₀ (by positivity)).mpr h

end
end Flag
