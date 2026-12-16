import Erasure.Residual

/-! Positivity for every real output exponent greater than two. -/
namespace Flag
open Real
noncomputable section
set_option maxHeartbeats 1800000

lemma leading {r t S : ℝ} (ht : 1 < t) (hS : t^2 < S) (hr : S ≤ r) :
    0 < S/(S-t^2)/r - 1/(r-t) := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by nlinarith
  have hrt : 0 < r-t := by nlinarith
  have hSn := sub_pos.mpr hS
  have hrt' : 0 < r*t-S := by nlinarith
  have he : S/(S-t^2)/r - 1/(r-t) = t*(r*t-S)/((S-t^2)*r*(r-t)) := by
    field_simp
    ring
  rw [he]
  positivity

lemma split (r t S : ℝ) :
    residual r t S =
      wave (-(S/(S-t^2)) - 1/(t-1)) 0 +
      (wave (S/(S-t^2)) (log t-log S/2) +
      (wave (1/(r-t)+1/(t-1)) (log t) +
      (wave (-(S/(S-t^2)/r)) (log r+(log t-log S/2)) +
       wave (S/(S-t^2)/r - 1/(r-t)) (log r)))) := by
  ext x
  simp only [Pi.add_apply, wave, residual, zero_mul, exp_zero,
    add_mul (log r) (log t-log S/2) x, exp_add]
  simp only [div_eq_mul_inv]
  ring

/-- Main scalar sign test in the proof. The scale S need not be at an endpoint. -/
theorem positive {r t S q : ℝ} (ht : 1 < t) (hS : t^2 < S) (hr : S ≤ r)
    (hc : S ≤ (r+1)*t-r) (hq : 2 < q) : 0 < residual r t S q := by
  have ht0 : 0 < t := by linarith
  have hr1 : 1 < r := by nlinarith
  have he := log_pos hr1
  have htr := Real.log_lt_log ht0 (show t < r by nlinarith)
  have hgap : log t-log S/2 < 0 := by
    have h := Real.log_lt_log (show 0 < t^2 by positivity) hS
    rw [log_pow,Nat.cast_ofNat] at h
    linarith
  obtain ⟨z₀,z₁,z₂⟩ := roots ht hS hr
  have hs : 0 ≤ deriv (residual r t S) 2 := by
    rw [slope ht hS hr]
    have hp : 0 < r-t := by nlinarith
    have hu := sub_pos.mpr hr1
    exact mul_nonneg (by positivity) (slopeSign ht hS hr hc)
  rw [split] at z₀ z₁ z₂ hs ⊢
  exact five he (hgap.trans he) htr (add_lt_of_neg_right _ hgap)
    (leading ht hS hr) hq z₀ z₁ z₂ hs

end
end Flag
