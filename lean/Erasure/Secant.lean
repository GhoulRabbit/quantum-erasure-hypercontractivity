import Erasure.Balance

/-! Monotonicity of the quotient of Jensen differences throughout the overlap. -/
namespace Flag
open Real Set
noncomputable section
set_option maxHeartbeats 2000000

def quotient (m c q r : ℝ) := excess m q r / cost m c q r

lemma pointwise {m c r q : ℝ} (hm : 0 < m) (hm' : m < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hr : 1 < r) (he : r ≤ contact m c) (hq : 2 < q) :
    ∃ z > 0, HasDerivAt (quotient m c q) z r := by
  obtain ⟨ht,hS,hub,hch⟩ := limits hm hm' hc hc' hr he
  have ht0 : 0 < mean m r := by linarith
  have hs0 : 0 < size m c r := by nlinarith
  have hpr : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hcm : 0 < 1-m := by linarith
  have hsn := sub_pos.mpr hS
  have hd := denom ht hS hq
  have hpos := positive ht hS hub hch hq
  unfold residual at hpos
  rw [ratioExp] at hpos
  have hu : 0 < power (size m c r) (q/2) := exp_pos _
  have hc₀ := balance (q:=q) (A:=power r q) (B:=power (mean m r) q)
    hpr ht0 hS hm hm' hr rfl rfl hu
  have hder := (dExcess q hpr ht0).div (dCost q ht0 hs0) hd.ne'
  refine ⟨_,?_,hder⟩
  apply div_pos _ (by positivity)
  apply pos_of_mul_pos_right _ ht0.le
  unfold cost excess
  rw [hc₀]
  exact mul_pos (by positivity) hpos

/-- Strict increase, with no rationality assumption on the exponent. -/
theorem increases {m c q a b : ℝ} (hm : 0 < m) (hm' : m < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (ha : 1 < a) (hab : a < b) (hb : b ≤ contact m c) (hq : 2 < q) :
    quotient m c q a < quotient m c q b := by
  let f := quotient m c q
  have hf (v : ℝ) (hv : v ∈ Icc a b) :
      ∃ z > 0, HasDerivAt f z v :=
    pointwise hm hm' hc hc' (ha.trans_le hv.1) (hv.2.trans hb) hq
  have hf' : ContinuousOn f (Icc a b) := by
    intro x hx
    obtain ⟨_,_,hd⟩ := hf x hx
    exact hd.continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℝ f (Ioo a b) := by
    intro x hx
    obtain ⟨_,_,hd⟩ := hf x (Ioo_subset_Icc_self hx)
    exact hd.differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hab hf' hd'
  obtain ⟨z,hz,hd⟩ := hf x (Ioo_subset_Icc_self hx)
  rw [hd.deriv,eq_div_iff (sub_pos.mpr hab).ne'] at he
  exact sub_pos.mp (he ▸ mul_pos hz (sub_pos.mpr hab) : 0 < f b - f a)

end
end Flag
