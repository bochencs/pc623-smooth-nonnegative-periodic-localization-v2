import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independent finite tests of the change of radius in EXPLICIT.md.
No smoothness result for the coordinate map is asserted here. -/
namespace RadiusTest

theorem phase_gradient (D Dt Dy Dty : ℝ) (h : D*Dty = Dt*Dy) :
    Dt/2 + (Dy*Dt+D*Dty)/4 = (1+Dy)*Dt/2 := by linarith

theorem phase_time (ell D Dt Dtt I : ℝ) :
    -(ell-I/2+(Dt^2+D*Dtt)/4-Dt^2/2)-(Dt/2)^2
    = -ell+I/2-D*Dtt/4 := by ring

theorem transformed_curvature (p p' J L K : ℝ) (h : J ≠ 0) :
    ((p'-K/(2*J)+L^2/(2*J^2))+(p-L/(2*J))^2)/J^2
       -(p-L/(2*J))*L/J^3
     = (p'+p^2)/J^2 - 2*p*L/J^3 - K/(2*J^3) + 5*L^2/(4*J^4) := by
  field_simp
  ring

theorem core (a d b m : ℝ) (hb : b^2 = 64*m) :
    d^2 + (b*a*d-12*m*(2*a^2-1))/2 - b*a*(-b*a)/4
    = (d+b*a/4)^2 + 6*m := by
  have h := congrArg (fun x : ℝ => x*a^2) hb
  linarith

theorem buffer (q p J L K D Dtt I : ℝ)
    (hq : 192^2-3 ≤ q) (hp : |p| ≤ 16*192) (hj1 : 1/2 ≤ J) (hj2 : J ≤ 3/2)
    (hl : |L| ≤ 8*(11/192)^2) (hk : |K| ≤ 8*(11/192)^3)
    (hd : |D| ≤ 8) (ht : |Dtt| ≤ 8) (hi : -(80*192+24) ≤ I) :
    7300 < q/J^2 - 2*p*L/J^3 - K/(2*J^3) + 5*L^2/(4*J^4)
       - 1 + I/2 - D*Dtt/4 := by
  have h2 : 1/4 ≤ J^2 := by nlinarith
  have h3 : 1/8 ≤ J^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ J by linarith)]
  have h4 : 1/16 ≤ J^4 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg J)]
  have a : 4/9*(192^2-3) ≤ q/J^2 := by
    apply (le_div_iff₀ (by linarith : 0 < J^2)).2
    nlinarith
  have b : 2*p*L/J^3 ≤ 256*192*8*(11/192)^2 := by
    apply (div_le_iff₀ (by linarith : 0 < J^3)).2
    have u := mul_le_mul hp hl (abs_nonneg L) (by norm_num)
    rw [← abs_mul] at u
    linarith [(abs_le.mp u).2]
  have c : K/(2*J^3) ≤ 4*8*(11/192)^3 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*J^3)).2
    linarith [(abs_le.mp hk).2]
  have d : 0 ≤ 5*L^2/(4*J^4) := div_nonneg
    (by nlinarith [sq_nonneg L]) (by linarith)
  have e : D*Dtt ≤ 64 := by
    have u := mul_le_mul hd ht (abs_nonneg Dtt) (by norm_num)
    rw [← abs_mul] at u
    linarith [(abs_le.mp u).2]
  linarith

#print axioms phase_gradient
#print axioms phase_time
#print axioms transformed_curvature
#print axioms core
#print axioms buffer
end RadiusTest

