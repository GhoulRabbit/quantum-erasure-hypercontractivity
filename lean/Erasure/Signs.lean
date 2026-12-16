import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Convert

/-! Four successive applications of the mean value theorem with integrating factors. -/
namespace Flag
open Real Set
noncomputable section

def Next (k : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, HasDerivAt f (k * f x + g x) x

variable {k : ℝ} {f g : ℝ → ℝ} {x y : ℝ}

lemma Next.rescale (h : Next k f g) (x : ℝ) :
    HasDerivAt (fun z => exp (-k * z) * f z) (exp (-k * x) * g x) x := by
  have hd := (((hasDerivAt_id' x).const_mul (-k)).exp.mul (h x))
  convert hd using 1
  ring

lemma Next.middle (h : Next k f g) (hxy : x < y) :
    ∃ u ∈ Ioo x y, exp (-k * u) * g u =
      (exp (-k * y) * f y - exp (-k * x) * f x) / (y-x) := by
  exact exists_hasDerivAt_eq_slope (fun z => exp (-k * z) * f z)
    (fun z => exp (-k * z) * g z) hxy
    (fun z _ => (h.rescale z).continuousAt.continuousWithinAt) (fun z _ => h.rescale z)

lemma Next.between (h : Next k f g) (hxy : x < y) (hx : f x = 0) (hy : f y = 0) :
    ∃ u ∈ Ioo x y, g u = 0 := by
  obtain ⟨u, hu, he⟩ := h.middle hxy
  refine ⟨u,hu,?_⟩
  simp [hy,hx,Real.exp_ne_zero] at he
  exact he

lemma Next.up (h : Next k f g) (hxy : x < y) (hx : f x ≤ 0) (hy : 0 ≤ f y) :
    ∃ u ∈ Ioo x y, 0 ≤ g u := by
  obtain ⟨u, hu, he⟩ := h.middle hxy
  refine ⟨u,hu,nonneg_of_mul_nonneg_right ?_ (exp_pos (-k*u))⟩
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hx)
    (mul_nonneg (exp_pos _).le hy))) (sub_nonneg.mpr hxy.le)

lemma Next.down (h : Next k f g) (hxy : x < y) (hx : 0 ≤ f x) (hy : f y ≤ 0) :
    ∃ u ∈ Ioo x y, g u ≤ 0 := by
  obtain ⟨u, hu, he⟩ := h.middle hxy
  refine ⟨u,hu,nonpos_of_mul_nonpos_right ?_ (exp_pos (-k*u))⟩
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hy)
    (mul_nonneg (exp_pos _).le hx))) (sub_nonneg.mpr hxy.le)

/-- At three prescribed roots, a nonnegative last slope suffices. -/
theorem propagation {a b c d q : ℝ} {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (d₁ : Next a f₀ f₁) (d₂ : Next b f₁ f₂) (d₃ : Next c f₂ f₃)
    (d₄ : Next d f₃ f₄) (last : ∀ t, 0 < f₄ t)
    (z₀ : f₀ 0 = 0) (z₁ : f₀ 1 = 0) (z₂ : f₀ 2 = 0)
    (slope : 0 ≤ deriv f₀ 2) (hq : 2 < q) : 0 < f₀ q := by
  by_contra! hq'
  rw [(d₁ 2).deriv,z₂,mul_zero,zero_add] at slope
  obtain ⟨u, hu, zu⟩ := d₁.between (by norm_num) z₀ z₁
  obtain ⟨v, hv, zv⟩ := d₁.between (by norm_num) z₁ z₂
  obtain ⟨w, hw, zw⟩ := d₁.down hq z₂.ge hq'
  obtain ⟨l, hl, zl⟩ := d₂.between (hu.2.trans hv.1) zu zv
  obtain ⟨m, hm, zm⟩ := d₂.up hv.2 zv.le slope
  obtain ⟨n, hn, zn⟩ := d₂.down hw.1 slope zw
  obtain ⟨r, hr, zr⟩ := d₃.up (hl.2.trans hm.1) zl.le zm
  obtain ⟨s, hs, zs⟩ := d₃.down (hm.2.trans hn.1) zm zn
  obtain ⟨t, _, zt⟩ := d₄.down (hr.2.trans hs.1) zr zs
  exact not_le_of_gt (last t) zt

end
end Flag
