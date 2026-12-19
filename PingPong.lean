import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Local algebra and quantitative sign tests for PC-623.
The existence and regularity of the flow and the analytic PDE theorem
are proved on paper. This file does not state the benchmark theorem.
-/
namespace PingPong

theorem phase_velocity (s a d χ χr b m : ℝ) :
    2 * (-(b/2)*s*χ + (-(b/2)*d*s + 11*m*(2*s*a))*χr)
    = (-s) * (b*χ + (b*d-44*m*a)*χr) := by ring

/-- The logarithmic imaginary equation, after differentiating the inverse flow. -/
theorem transport (p J K v vr : ℝ) (hJ : J ≠ 0) :
    p*(-v*J) + (-vr*J-v*K)/(2*J)
      + v*(p*J+K/(2*J)) + vr/2 = 0 := by
  field_simp
  ring

/-- The second derivative of a transported amplitude from its logarithmic slope. -/
theorem curvature (p q J K L : ℝ) (hJ : J ≠ 0) :
    (q-p^2)*J^2 + p*K + L/(2*J) - K^2/(2*J^2) + (p*J+K/(2*J))^2
    = q*J^2 + 2*p*K + L/(2*J) - K^2/(4*J^2) := by
  field_simp
  ring

theorem gaussian_difference (r R u : ℝ) (hu : 1 < u) :
    ((((r-R)^2-1)*u - ((r+R)^2-1))/(u-1))
      = (r-R)^2-1-4*r*R/(u-1) := by
  have h : u-1 ≠ 0 := by linarith
  field_simp
  ring

/-- Here z is exp (2*w). The supporting line hypothesis is explicit. -/
theorem gaussian_correction (w z : ℝ) (hw : 0 < w) (h : 2*w+1 ≤ z) :
    4*w/(z-1) ≤ 2 := by
  have hz : 0 < z-1 := by linarith
  exact (div_le_iff₀ hz).2 (by linarith)

theorem core_sign (a d w z : ℝ) (hw : 0 < w) (h : 2*w+1 ≤ z) :
    2 ≤ ((d-8*a)^2-1-4*w/(z-1))
     - (1-4*d*a+22*(2*a^2-1)) - 16*(1-a^2) := by
  nlinarith [gaussian_correction w z hw h, sq_nonneg (d-6*a)]

theorem exterior (p p' h z : ℝ) (hp : p ≤ -2) (hdp : -2 ≤ p')
    (hh : 0 ≤ h) (hz : 0 ≤ z) :
    1 ≤ h*p' + z*(-1-p) + (h*p-(1-h))^2 := by
  have u : 0 ≤ z*(-1-p) := mul_nonneg hz (by linarith)
  have v : -2*h ≤ h*p' := by nlinarith
  have b : h*p-(1-h) ≤ -(1+h) := by nlinarith
  have a : (1+h)^2 ≤ (h*p-(1-h))^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -(1+h)-(h*p-(1-h)) by linarith)
      (show 0 ≤ (1+h)-(h*p-(1-h)) by linarith)]
  nlinarith [sq_nonneg h]

theorem scale_numbers :
    (307:ℝ)*(11/32768) < 1/8 ∧
    (307:ℝ)*(11/32768)^2 < 1/1000 ∧
    (307:ℝ)*(11/32768)^3 < 1/1000 ∧
    (4:ℝ)+(12*32768+11)*11/32768 ≤ 147 := by
  norm_num

theorem buffer_sign (q J K L p st sr : ℝ)
    (hq : 32768^2/4-3 ≤ q) (hj : 1/2 ≤ J) (hk : |K| ≤ 1)
    (hl : |L| ≤ 1) (hp : |p| ≤ 4*32768)
    (ht : st ≤ 13*32768) (hr : |sr| ≤ 147) :
    0 < q*J^2+2*p*K+L/(2*J)-K^2/(4*J^2)-st-sr^2 := by
  have hjp : 0 < J := by linarith
  have hj2 : 1/4 ≤ J^2 := by nlinarith
  have h1 : (32768^2/4-3)/4 ≤ q*J^2 := by
    nlinarith [mul_nonneg (show 0 ≤ q-(32768^2/4-3) by linarith)
      (sq_nonneg J)]
  have h2a : |p*K| ≤ 4*32768 := by
    rw [abs_mul]
    nlinarith [abs_nonneg p, mul_nonneg (abs_nonneg p)
      (show 0 ≤ 1-|K| by linarith)]
  have h2 := (abs_le.mp h2a).1
  have h3 : -1 ≤ L/(2*J) :=
    (le_div_iff₀ (by linarith : 0 < 2*J)).2 (by linarith [(abs_le.mp hl).1])
  have h4 : K^2/(4*J^2) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 4*J^2)).2
    nlinarith [(abs_le.mp hk).1, (abs_le.mp hk).2]
  have h5 : sr^2 ≤ 147^2 := by nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  linarith

theorem angular_slope (r R k t : ℝ) (hr : r ≠ 0) :
    (-k/r^2-1+R^2*(1-t^2)) + (k/r-r+R*t)^2 - k*(k-1)/r^2
      = (r-R)^2-1-2*k+2*r*R*(1-t)+2*k*R*t/r := by
  field_simp
  ring

theorem angular_core (a d b m e : ℝ) (hb : b^2 = 64*m) :
    (d-b*a)^2-(e-b/2*d*a+22*m*(2*a^2-1))-b^2/4*(1-a^2)
      = ((d-b*a)+b*a/4)^2+6*m-e := by
  have h := congrArg (fun x : ℝ => x*a^2) hb
  linarith

theorem angular_exterior (p p' g g' h z k : ℝ)
    (hk : 0 < k) (hgap : 3/k ≤ g-p) (hg : g ≤ -k/2)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hd : -3 ≤ p'-g') :
    g' + g^2 ≤ h*p'+(1-h)*g'+z*(g-p)+(h*p+(1-h)*g)^2 := by
  have h0 : 0 ≤ g-p := le_trans (div_nonneg (by norm_num) hk.le) hgap
  have h1 := (div_le_iff₀ hk).1 hgap
  have h2 := mul_nonneg h0 (show 0 ≤ -2*g-k by linarith)
  have h3 : 3 ≤ (g-p)*(-2*g) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hh, mul_nonneg hz h0,
    mul_le_mul_of_nonneg_left h3 hh, sq_nonneg (h*(g-p))]

#print axioms phase_velocity
#print axioms transport
#print axioms curvature
#print axioms gaussian_difference
#print axioms gaussian_correction
#print axioms core_sign
#print axioms exterior
#print axioms scale_numbers
#print axioms buffer_sign
#print axioms angular_slope
#print axioms angular_core
#print axioms angular_exterior
end PingPong

