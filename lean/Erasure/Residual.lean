import Erasure.Slope
import Erasure.Five

/-! The exponential polynomial occurring in the comparison of secants. -/
namespace Flag
open Real
noncomputable section
set_option maxHeartbeats 2200000

def residual (r t S x : ℝ) : ℝ :=
  S/(S-t^2) * (exp (log r*x)/r - 1) * (1-exp ((log t-log S/2)*x)) -
  (exp (log r*x)-exp (log t*x))/(r-t) + (exp (log t*x)-1)/(t-1)

lemma doubled {y : ℝ} (hy : 0 < y) : exp (log y*2) = y^2 := by
  rw [mul_two, exp_add,exp_log hy, sq]

lemma pair {t S : ℝ} (ht : 0 < t) (hS : 0 < S) :
    exp ((log t-log S/2)*2) = t^2/S := by
  rw [sub_mul,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),exp_sub,doubled ht,exp_log hS]

theorem roots {r t S : ℝ} (ht : 1 < t) (hS : t^2 < S) (hr : S ≤ r) :
    residual r t S 0 = 0 ∧ residual r t S 1 = 0 ∧ residual r t S 2 = 0 := by
  have ht0 : 0 < t := by linarith
  have ht1 := sub_pos.mpr ht
  have hrt : 0 < r-t := by nlinarith
  have hS0 : 0 < S := by nlinarith
  have hr0 : 0 < r := by linarith
  have hSn := sub_pos.mpr hS
  unfold residual
  refine ⟨?_,?_,?_⟩
  · simp
  · simp only [mul_one,exp_log hr0, exp_log ht0,div_self hr0.ne',sub_self,mul_zero,
      zero_mul,div_self hrt.ne',div_self ht1.ne']
    ring
  · rw [doubled ht0,doubled hr0,pair ht0 hS0]
    field_simp
    ring

theorem slope {r t S : ℝ} (ht : 1 < t) (hS : t^2 < S) (hr : S ≤ r) :
    deriv (residual r t S) 2 = (r-1)*t^2/(r-t)*gap r t S := by
  have ht0 : 0 < t := by linarith
  have ht1 := sub_pos.mpr ht
  have hrt : 0 < r-t := by nlinarith
  have hr1 : 0 < r-1 := by nlinarith
  have hS0 : 0 < S := by nlinarith
  have hr0 : 0 < r := by linarith
  have hSn := sub_pos.mpr hS
  have hi := hasDerivAt_id' (2:ℝ)
  have hd (z : ℝ) := (hi.const_mul z).exp
  have d₁ := ((((hd (log r)).div_const r).sub_const 1).const_mul (S/(S-t^2))).mul
      ((hd (log t-log S/2)).const_sub 1)
  have d₂ := ((hd (log r)).sub (hd (log t))).div_const (r-t)
  have d₃ := ((hd (log t)).sub_const 1).div_const (t-1)
  unfold residual
  rw [((d₁.sub d₂).add d₃).deriv]
  simp only [doubled ht0,doubled hr0,pair ht0 hS0,mul_one]
  unfold gap
  rw [log_pow,Nat.cast_ofNat]
  field_simp
  ring

end
end Flag
