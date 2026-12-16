import Erasure.Bounds

/-! Derivatives of the two Jensen differences before division.
Exponentiation of a positive base is expressed with exp and log. -/
namespace Flag
open Real
noncomputable section
set_option maxHeartbeats 1400000

def power (v x : ℝ) := exp (log v*x)

def excess (m q r : ℝ) := m*power r q + 1 - m - power (mean m r) q

def cost (m c q r : ℝ) := power (size m c r) (q/2) - power (mean m r) q

lemma powerDeriv {f : ℝ → ℝ} {v x : ℝ} (h : HasDerivAt f v x) (hp : 0 < f x) (q : ℝ) :
    HasDerivAt (fun z => power (f z) q) (power (f x) q * ((v/f x)*q)) x :=
  ((h.log hp.ne').mul_const q).exp

lemma dMean (m r : ℝ) : HasDerivAt (mean m) m r := by
  simpa only [mul_one] using (((hasDerivAt_id' r).sub_const 1).const_mul m).const_add 1

lemma dSize (m c r : ℝ) : HasDerivAt (size m c) (2*m*(mean m r+c*(r-mean m r))) r := by
  have hd := ((dMean m r).pow 2).add ((((hasDerivAt_id' r).sub_const 1).pow 2).const_mul (c*m*(1-m)))
  unfold size
  convert hd using 1
  norm_num [mean]
  ring

theorem dExcess {m r : ℝ} (q : ℝ) (hp : 0 < r) (ht : 0 < mean m r) :
    HasDerivAt (excess m q) (m*q*(power r q/r - power (mean m r) q/mean m r)) r := by
  have h := ((((powerDeriv (hasDerivAt_id' r) hp q).const_mul m).add_const 1).sub_const m).sub
      (powerDeriv (dMean m r) ht q)
  unfold excess
  convert h using 1
  ring

theorem dCost {m c r : ℝ} (q : ℝ) (ht : 0 < mean m r) (hs : 0 < size m c r) :
    HasDerivAt (cost m c q) (m*q*(power (size m c r) (q/2)/size m c r*
      (mean m r+c*(r-mean m r))-power (mean m r) q/mean m r)) r := by
  have h := (powerDeriv (dSize m c r) hs (q/2)).sub (powerDeriv (dMean m r) ht q)
  unfold cost
  convert h using 1
  ring

lemma denom {m c r q : ℝ} (ht : 1 < mean m r) (hs : mean m r ^ 2 < size m c r)
    (hq : 2 < q) : 0 < cost m c q r := by
  unfold cost power
  apply sub_pos.mpr
  apply exp_lt_exp.mpr
  have h := log_lt_log (show 0 < mean m r ^ 2 by nlinarith) hs
  rw [log_pow,Nat.cast_ofNat] at h
  nlinarith only [mul_lt_mul_of_pos_right h (show 0 < q by linarith)]

end
end Flag
