import Erasure.Low
import Erasure.High

/-! Sign of the logarithmic expression governing the derivative at 2.
Here S is the square of the root mean square modified by the input coefficient. -/
namespace Flag
open Real
noncomputable section
set_option maxHeartbeats 1600000

def gap (r t S : ℝ) : ℝ :=
  (r-t)*((log S - log (t^2))/(S-t^2))/2 + log t/(t-1) - r*log r/(t*(r-1))

lemma lowerScale {r t S K : ℝ} (ht : 1 < t) (hr : t < r)
    (hS : t^2 < S) (hK : S ≤ K) : gap r t K ≤ gap r t S := by
  have hp : 0 < t := by linarith
  have hl := logChord (show 0 < t^2 by positivity) hS hK
  unfold gap
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr.le)]

lemma atChord {r t : ℝ} (ht : 1 < t) (hr : t < r) (hl : (r+1)*t ≤ 2*r) :
    0 ≤ gap r t ((r+1)*t-r) := by
  have hp : 0 < t := by linarith
  have hu : 0 < t-1 := by linarith
  have hv : 0 < r-1 := by linarith
  have hw : 0 < (r+1)*t-r-t^2 := by nlinarith [mul_pos hu (sub_pos.mpr hr)]
  have he : gap r t ((r+1)*t-r) =
      (t*(r-1)*log ((r+1)*t-r) - 2*r*(t-1)*log r)/(2*(t-1)*t*(r-1)) := by
    unfold gap
    rw [log_pow,Nat.cast_ofNat]
    field_simp
    ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (lowLog (ht.trans hr) ht hl)) (by positivity)

lemma atSquare {r t : ℝ} (ht : 1 < t) (hr : t^2 < r) (hh : 2*r ≤ (r+1)*t) :
    0 ≤ gap r t r := by
  have hp : 0 < t := by linarith
  have hu : 0 < t-1 := by linarith
  have hv : 0 < r-1 := by nlinarith
  have hw := sub_pos.mpr hr
  have he : gap r t r =
      (((r+1)*t-2*r)/(r-t^2))*((r+t)*log r/(2*t*(r-1))-log t/(t-1)) := by
    unfold gap
    rw [log_pow,Nat.cast_ofNat]
    field_simp
    ring
  rw [he]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hh) hw.le)
    (sub_nonneg.mpr (highLog ht hr.le))

theorem slopeSign {r t S : ℝ} (ht : 1 < t) (hS : t^2 < S) (hr : S ≤ r)
    (hc : S ≤ (r+1)*t-r) : 0 ≤ gap r t S := by
  have htr : t < r := by nlinarith
  rcases le_total ((r+1)*t) (2*r) with hl | hh
  · exact le_trans (atChord ht htr hl) (lowerScale ht htr hS hc)
  · exact le_trans (atSquare ht (hS.trans_le hr) hh) (lowerScale ht htr hS hr)

end
end Flag
