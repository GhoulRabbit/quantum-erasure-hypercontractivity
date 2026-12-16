import Erasure.Signs

/-! Two elementary forms of the mean value theorem for the slope test. -/
namespace Flag
open Real Set
noncomputable section

theorem rises {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ c ≥ 0, HasDerivAt f c x) : f a ≤ f b := by
  have ha : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      obtain ⟨c, _, hc⟩ := h x hx
      exact hc.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨c, _, hc⟩ := h x (interior_subset hx)
      exact hc.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨c, h0, hc⟩ := h x (interior_subset hx)
      rw [hc.deriv]
      exact h0
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem chord {f g : ℝ → ℝ} {a x b : ℝ} (hax : a < x) (hxb : x ≤ b)
    (hd : ∀ u ∈ Icc a b, HasDerivAt f (g u) u)
    (hm : AntitoneOn g (Icc a b)) :
    (f b - f a) / (b-a) ≤ (f x - f a) / (x-a) := by
  rcases hxb.eq_or_lt with rfl | h
  · exact le_rfl
  have hc : ContinuousOn f (Icc a b) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_slope f g hax
    (hc.mono (Icc_subset_Icc_right hxb))
    (fun u hu => hd u ⟨hu.1.le,hu.2.le.trans hxb⟩)
  obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_slope f g h
    (hc.mono (Icc_subset_Icc_left hax.le))
    (fun v hv => hd v ⟨hax.le.trans hv.1.le,hv.2.le⟩)
  have hvu := hm (show u ∈ Icc a b from ⟨hu.1.le,hu.2.le.trans hxb⟩)
    (show v ∈ Icc a b from ⟨hax.le.trans hv.1.le,hv.2.le⟩) (hu.2.le.trans hv.1.le)
  rw [eu,ev,div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hax)] at hvu
  rw [div_le_div_iff₀ (sub_pos.mpr (hax.trans h)) (sub_pos.mpr hax)]
  linarith

lemma logChord {t u v : ℝ} (ht : 0 < t) (htu : t < u) (huv : u ≤ v) :
    (log v - log t)/(v-t) ≤ (log u - log t)/(u-t) := by
  refine chord (g:=fun y => y⁻¹) htu huv (fun y hy =>
    Real.hasDerivAt_log (ht.trans_le hy.1).ne') ?_
  intro y hy z _ hyz
  simpa only [one_div] using one_div_le_one_div_of_le (ht.trans_le hy.1) hyz

lemma logRatio {x : ℝ} (hx : 1 ≤ x) : x * log (x^2) ≤ x^2-1 := by
  let f := fun y : ℝ => y - 1/y - 2 * log y
  have h : f 1 ≤ f x := by
    apply rises hx
    intro y hy
    have hpos : 0 < y := by linarith [hy.1]
    have hi := hasDerivAt_id' y
    have hd := (hi.sub ((hasDerivAt_const y (1:ℝ)).div hi hpos.ne')).sub ((hi.log hpos.ne').const_mul 2)
    refine ⟨(y-1)^2/y^2, by positivity, ?_⟩
    convert hd using 1
    field_simp
    ring
  simp only [f, log_one, div_one, sub_self, mul_zero] at h
  rw [log_pow, Nat.cast_ofNat]
  have hp : 0 < x := by linarith
  have hb := mul_le_mul_of_nonneg_left h hp.le
  have he : x * (1/x) = 1 := by field_simp
  nlinarith

end
end Flag
