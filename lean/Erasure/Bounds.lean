import Erasure.SignTest

/-! The scale constraint is exactly the range from 1 to the second contact. -/
namespace Flag
open Real
noncomputable section
set_option maxHeartbeats 1500000

def mean (m r : ℝ) := 1 + m*(r-1)
def size (m c r : ℝ) := mean m r ^ 2 + c*m*(1-m)*(r-1)^2
def contact (m c : ℝ) := ((1-m)^2+c*m*(1-m))/(m^2+c*m*(1-m))

lemma limits {m c r : ℝ} (hm : 0 < m) (hm' : m < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hr : 1 < r) (he : r ≤ contact m c) :
    1 < mean m r ∧ mean m r ^ 2 < size m c r ∧ size m c r ≤ r ∧
      size m c r ≤ (r+1)*mean m r-r := by
  have h : 0 < 1-m := by linarith
  have h₁ := sub_pos.mpr hr
  have e₁ : 1 < mean m r := by
    unfold mean
    linarith [mul_pos hm h₁]
  have e₂ : mean m r ^ 2 < size m c r := by
    unfold size
    exact lt_add_of_pos_right _ (by positivity)
  refine ⟨e₁,e₂,?_,?_⟩
  · unfold contact at he
    rw [le_div_iff₀ (by positivity)] at he
    have hp := mul_nonneg h₁.le (sub_nonneg.mpr he)
    unfold size mean
    linarith
  · have hp := mul_nonneg (sub_nonneg.mpr hc') (show 0 ≤ m*(1-m)*(r-1)^2 by positivity)
    unfold size mean
    linarith

lemma contactFormula {L R : ℝ} (hL : 1 < L) (hR : L ≤ R) (hU : R < L^2) :
    let m := 1/(1+L)
    let c := (L^2-R)/(L*(R-1))
    0 < m ∧ m < 1 ∧ 0 < c ∧ c ≤ 1 ∧ contact m c = R := by
  have h0 : 0 < L := by linarith
  have h1 : 0 < R-1 := by linarith
  intro m c
  have hm : 0 < m := by unfold m; positivity
  have hm' : m < 1 := by
    unfold m
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hc : 0 < c := div_pos (sub_pos.mpr hU) (by positivity)
  have hum : 0 < 1-m := by linarith
  refine ⟨hm,hm',hc,?_,?_⟩
  · unfold c
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · unfold contact
    rw [div_eq_iff (show 0 < m^2+c*m*(1-m) by positivity).ne']
    unfold m c
    field_simp
    ring

lemma divdiff {m r A B : ℝ} (hm : 0 < m) (hm' : m < 1) (hr : 1 < r) :
    let t := mean m r
    m*A+1-m-B = m*(1-m)*(r-1)*((A-B)/(r-t)-(B-1)/(t-1)) := by
  intro t
  have h₁ := sub_pos.mpr hr
  have h₂ : 0 < 1-m := by linarith
  have hr' : 0 < r-t := by unfold t mean; nlinarith
  have ht : 0 < t-1 := by unfold t mean; nlinarith
  field_simp
  unfold t mean
  ring

end
end Flag
