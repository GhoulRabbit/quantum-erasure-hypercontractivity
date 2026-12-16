import Erasure.Signs

/-! An exponential sum with at most five distinct bases, one strictly largest. -/
namespace Flag
open Real
noncomputable section

def wave (a k : ℝ) : ℝ → ℝ := fun x => a * exp (k*x)

lemma lead (a k : ℝ) : Next k (wave a k) 0 := by
  intro x
  unfold wave
  simp only [Pi.zero_apply,add_zero]
  convert (((hasDerivAt_id' x).const_mul k).exp.const_mul a) using 1
  ring

lemma shift (a k l : ℝ) : Next l (wave a k) (wave (a*(k-l)) k) := by
  intro x
  unfold wave
  convert (((hasDerivAt_id' x).const_mul k).exp.const_mul a) using 1
  ring

lemma Next.plus {f g h j : ℝ → ℝ} {l : ℝ} (u : Next l f g) (v : Next l h j) :
    Next l (f+h) (g+j) := by
  intro x
  simp only [Pi.add_apply]
  convert (u x).add (v x) using 1
  ring

lemma pop {h j : ℝ → ℝ} {k : ℝ} (a : ℝ) (v : Next k h j) :
    Next k (wave a k + h) j := by
  simpa only [zero_add] using (lead a k).plus v

/-- The four lower frequencies may coincide and have arbitrary coefficients. -/
theorem five {a b c d e A B C D E q : ℝ}
    (ha : a < e) (hb : b < e) (hc : c < e) (hd : d < e) (hp : 0 < E) (hq : 2 < q) :
    let F := wave A a + (wave B b + (wave C c + (wave D d + wave E e)))
    F 0 = 0 → F 1 = 0 → F 2 = 0 → 0 ≤ deriv F 2 → 0 < F q := by
  intro F z₀ z₁ z₂ sl
  have d₁ := pop A ((shift B b a).plus ((shift C c a).plus
    ((shift D d a).plus (shift E e a))))
  have d₂ := pop (k:=b) (B*(b-a)) ((shift (C*(c-a)) c b).plus
    ((shift (D*(d-a)) d b).plus (shift (E*(e-a)) e b)))
  have d₃ := pop (k:=c) (C*(c-a)*(c-b))
    ((shift (D*(d-a)*(d-b)) d c).plus (shift (E*(e-a)*(e-b)) e c))
  have d₄ := pop (k:=d) (D*(d-a)*(d-b)*(d-c)) (shift (E*(e-a)*(e-b)*(e-c)) e d)
  refine propagation d₁ d₂ d₃ d₄ ?_ z₀ z₁ z₂ sl hq
  intro t
  unfold wave
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr hc
  have h₄ := sub_pos.mpr hd
  positivity

end
end Flag
