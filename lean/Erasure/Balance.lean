import Erasure.Derivatives

/-! Factorization of the derivative numerator. -/
namespace Flag
open Real
noncomputable section
set_option maxHeartbeats 2600000

theorem balance {m c r t S q A B U : ℝ} (hp : 0 < r) (ht : 0 < t) (hx : t^2 < S)
    (hm : 0 < m) (hm' : m < 1) (hr : 1 < r)
    (et : t = mean m r) (es : S = size m c r) (hu : 0 < U) :
    t * (m*q*(A/r-B/t)*(U-B) - (m*A+1-m-B)*(m*q*(U/S*(t+c*(r-t))-B/t))) =
    q*m*(1-m)*(S-t^2)*U/S*
       (S/(S-t^2)*(A/r-1)*(1-B/U) - (A-B)/(r-t) + (B-1)/(t-1)) := by
  have hs : 0 < S := by nlinarith
  have hst := sub_pos.mpr hx
  have e₁ : t*(m*q*(A/r-B/t))-m*q*(m*A+1-m-B) = q*m*(1-m)*(A/r-1) := by
    field_simp
    rw [et]
    unfold mean
    ring
  have e₂ : t*(m*q*(U/S*(t+c*(r-t))-B/t))-m*q*(U-B) =
      q*m*(1-m)*c*(r-1)*U/S := by
    field_simp
    rw [et,es]
    unfold size mean
    ring
  have e₃ : c*(r-1)*(m*A+1-m-B) =
      (S-t^2)*((A-B)/(r-t)-(B-1)/(t-1)) := by
    rw [et,es,divdiff hm hm' hr (A:=A) (B:=B)]
    unfold size
    ring
  have e₄ : U*(1-B/U) = U-B := by field_simp
  have e₅ : (S-t^2)*(S/(S-t^2)) = S := by field_simp
  calc
    _ = (t*(m*q*(A/r-B/t))-m*q*(m*A+1-m-B))*(U-B) -
       (t*(m*q*(U/S*(t+c*(r-t))-B/t))-m*q*(U-B))*(m*A+1-m-B) := by ring
    _ = q*m*(1-m)*(A/r-1)*(U*(1-B/U)) -
       (q*m*(1-m)*U/S)*(c*(r-1)*(m*A+1-m-B)) := by rw [e₁,e₂,e₄]; ring
    _ = (q*m*(1-m)*U/S)*
        (S*(A/r-1)*(1-B/U) - (S-t^2)*((A-B)/(r-t)-(B-1)/(t-1))) := by
      rw [e₃]
      field_simp
      ring
    _ = _ := by
      conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [← e₅]
      ring

lemma ratioExp {S t q : ℝ} :
    exp ((log t-log S/2)*q) = power t q / power S (q/2) := by
  unfold power
  rw [sub_mul,exp_sub,show log S/2*q=log S*(q/2) by ring]

end
end Flag
