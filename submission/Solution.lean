import Mathlib

/-!
# PC-623. A compactly supported nonnegative periodic trap

The positive result is proved by a forward change of radius, a radial lift,
and a direct verification of the weak equation and tightness.
The initial definitions follow Physics Commons (OpenRSI-Physics), problem PC-623.
https://openrsi.foundation/openrsi-physics/#commons/p/PC-623
A. Soffer, Quantum ping-pong, §14.2, doi:10.1186/s13662-024-03831-6.
AIM Open Applied Problems, problem 445.
-/

-- Official

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap Laplacian InnerProductSpace

abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

abbrev WaveSpace3 : Type := Lp ℂ 2 (volume : Measure Space3)

def SpaceTimeHalf : Set (ℝ × Space3) :=
  { p : ℝ × Space3 | 0 ≤ p.1 }

def IsAdmissiblePotential (V : ℝ × Space3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ V SpaceTimeHalf ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : Space3, 0 ≤ V (t, x)) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : Space3,
      ‖iteratedFDerivWithin ℝ k V SpaceTimeHalf (t, x)‖ ≤ C) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 ≤ t →
      tsupport (fun x : Space3 ↦ V (t, x)) ⊆ Metric.ball (0 : Space3) R)

def IsSchrodingerEvolution (V : ℝ × Space3 → ℝ) (ψ₀ : WaveSpace3)
    (ψ : ℝ → WaveSpace3) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧
    ψ 0 = ψ₀ ∧
    ∀ (φ : 𝓢(Space3, ℂ)) (t : ℝ), 0 ≤ t →
      Complex.I * (⟪φ.toLp 2, ψ t⟫_ℂ - ⟪φ.toLp 2, ψ₀⟫_ℂ) =
        ∫ s in (0 : ℝ)..t,
          (⟪(-(Δ φ)).toLp 2, ψ s⟫_ℂ +
            ∫ x : Space3, (V (s, x) : ℂ) * starRingEnd ℂ (φ x) * (ψ s : Space3 → ℂ) x)

def IsUniformlyTight (ψ : ℝ → WaveSpace3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ t : ℝ, 0 ≤ t → ∫ x in {x : Space3 | L < ‖x‖}, ‖(ψ t : Space3 → ℂ) x‖ ^ 2 < ε

def ExistsUniformlyTightOrbit : Prop :=
  ∃ (V : ℝ × Space3 → ℝ) (ψ₀ : WaveSpace3) (ψ : ℝ → WaveSpace3),
    IsAdmissiblePotential V ∧
    ‖ψ₀‖ = 1 ∧
    IsSchrodingerEvolution V ψ₀ ψ ∧
    IsUniformlyTight ψ
end

-- ProfileSpec

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace PC623

/-- A smooth radial amplitude with two exact tails and a Gaussian logarithmic slope. -/
structure IsReferenceProfile (N : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  pos : ∀ r : ℝ, 0 < r → 0 < f r
  origin : ∀ r : ℝ, r ≤ 1 → f r = r * Real.exp (r ^ 2)
  slope : ∀ r : ℝ, |r - 4*N| ≤ 3*N → deriv f r / f r = 4*N - r
  curvature : ∀ r : ℝ, |r - 4*N| ≤ 3*N →
    deriv (deriv f) r / f r = (4*N - r)^2 - 1
  exterior : ∀ r : ℝ, 0 < r → N ≤ |r - 4*N| →
    1 ≤ deriv (deriv f) r / f r
  tail : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 8*N ≤ r → f r = c * Real.exp (-r)

end PC623
end

-- Profile

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace PC623
namespace Ref623

def step (a r : ℝ) := Real.smoothTransition (r - a)

theorem step_zero {a r : ℝ} (h : r ≤ a) : step a r = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem step_one {a r : ℝ} (h : a + 1 ≤ r) : step a r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_mono (a : ℝ) : Monotone (step a) :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h a)

theorem step_smooth (a : ℝ) : ContDiff ℝ ∞ (step a) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub (contDiff_const (c := a)))

theorem step_deriv (a r : ℝ) : HasDerivAt (step a) (deriv (step a) r) r :=
  ((step_smooth a).differentiable (by simp) r).hasDerivAt

def p (N r : ℝ) : ℝ :=
  2*r + step 1 r * (4*N - 3*r - r⁻¹) + step (7*N+1) r * (r - 4*N - 1)

def primitive (N r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, p N s

def profile (N r : ℝ) : ℝ := r * Real.exp (primitive N r)

def slope (N r : ℝ) : ℝ := r⁻¹ + p N r

variable {N r : ℝ}

theorem p_left (hN : 100 ≤ N) (hr : r ≤ 1) : p N r = 2*r := by
  simp [p, step_zero hr, step_zero (show r ≤ 7*N+1 by linarith)]

theorem p_smooth (hN : 100 ≤ N) : ContDiff ℝ ∞ (p N) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  have hI : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t) r := contDiffAt_id
  by_cases hr : r = 0
  · apply ((contDiffAt_const (c := (2:ℝ))).mul hI).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show r < 1 by linarith)] with s hs
    exact p_left hN hs.le
  · exact ((contDiffAt_const.mul hI).add ((step_smooth 1).contDiffAt.mul
      ((contDiffAt_const.sub (contDiffAt_const.mul hI)).sub (hI.inv hr)))).add
      ((step_smooth (7*N+1)).contDiffAt.mul ((hI.sub contDiffAt_const).sub contDiffAt_const))

theorem primitive_deriv (hN : 100 ≤ N) (r : ℝ) :
    HasDerivAt (primitive N) (p N r) r := by
  have h := (p_smooth hN).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 r)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem primitive_smooth (hN : 100 ≤ N) : ContDiff ℝ ∞ (primitive N) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (primitive_deriv hN r).differentiableAt, ?_⟩
  rw [show deriv (primitive N) = p N from funext fun r => (primitive_deriv hN r).deriv]
  exact p_smooth hN

theorem smooth (hN : 100 ≤ N) : ContDiff ℝ ∞ (profile N) :=
  contDiff_id.mul (primitive_smooth hN).exp

theorem pos (N : ℝ) (hr : 0 < r) : 0 < profile N r :=
  mul_pos hr (Real.exp_pos _)

theorem origin (hN : 100 ≤ N) (hr : r ≤ 1) :
    profile N r = r * Real.exp (r^2) := by
  have eq : primitive N r = r^2 := by
    have d : ∀ x ∈ Set.uIcc 0 r, HasDerivAt (fun s : ℝ => s^2) (p N x) x := by
      intro x hx
      have hx1 : x ≤ 1 := le_trans hx.2 (sup_le (by norm_num) hr)
      rw [p_left hN hx1]
      have d := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      simpa [Pi.mul_def, pow_two, two_mul] using d
    simpa [primitive] using intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((p_smooth hN).continuous.intervalIntegrable 0 r)
  simp [profile, eq]

theorem profile_deriv (hN : 100 ≤ N) (hr : 0 < r) :
    HasDerivAt (profile N) (slope N r * profile N r) r := by
  have d := (hasDerivAt_id' r).mul (primitive_deriv hN r).exp
  have eq : slope N r * profile N r = 1 * Real.exp (primitive N r) +
      r * (Real.exp (primitive N r) * p N r) := by
    unfold profile slope
    field_simp
  rw [eq]
  exact d

theorem curvature_eq (hN : 100 ≤ N) (hr : 0 < r) {s' : ℝ}
    (hs : HasDerivAt (slope N) s' r) :
    deriv (deriv (profile N)) r / profile N r = s' + (slope N r)^2 := by
  have h1 : deriv (profile N) =ᶠ[𝓝 r] slope N * profile N := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (profile_deriv hN hx).deriv
  rw [h1.deriv_eq, (hs.mul (profile_deriv hN hr)).deriv]
  field_simp [(pos N hr).ne']


theorem slope_mid (hr : 2 < r) (ht : r < 7*N+1) :
    slope N =ᶠ[𝓝 r] (fun x => 4*N - x) := by
  filter_upwards [lt_mem_nhds hr, gt_mem_nhds ht] with x hx hx'
  unfold slope p
  rw [step_one (show (1:ℝ) + 1 ≤ x by linarith), step_zero hx'.le]
  ring

theorem curvature_mid (hN : 100 ≤ N) (hr : 2 < r) (ht : r < 7*N+1) :
    deriv (deriv (profile N)) r / profile N r = (4*N-r)^2-1 := by
  have he := slope_mid hr ht
  have hd := ((hasDerivAt_id' r).const_sub (4*N)).congr_of_eventuallyEq he
  rw [curvature_eq hN (by linarith : 0 < r) hd, he.eq_of_nhds]
  ring

theorem curvature_origin (hN : 100 ≤ N) (hr : 0 < r) (ht : r < 1) :
    1 ≤ deriv (deriv (profile N)) r / profile N r := by
  have he : slope N =ᶠ[𝓝 r] (fun x : ℝ => x⁻¹ + 2*x) := by
    filter_upwards [gt_mem_nhds ht] with x hx
    simp [slope, p_left hN hx.le]
  have hi := hasDerivAt_id' r
  have hd := ((hi.inv hr.ne').add (hi.const_mul 2)).congr_of_eventuallyEq he
  rw [curvature_eq hN hr hd, he.eq_of_nhds]
  change 1 ≤ (-1/r^2 + 2*1) + (r⁻¹ + 2*r)^2
  field_simp
  nlinarith [sq_nonneg (r^2)]

theorem curvature_left (hN : 100 ≤ N) (hr : 1 ≤ r) (ht : r ≤ 2) :
    1 ≤ deriv (deriv (profile N)) r / profile N r := by
  have hr0 : 0 < r := by linarith
  have he : slope N =ᶠ[𝓝 r] (fun x : ℝ =>
      x⁻¹ + 2*x + step 1 x * (4*N-3*x-x⁻¹)) := by
    filter_upwards [gt_mem_nhds (show r < 7*N+1 by linarith)] with x hx
    unfold slope p
    rw [step_zero hx.le]
    ring
  have hi := hasDerivAt_id' r
  have hd := (((hi.inv hr0.ne').add (hi.const_mul 2)).add
    ((step_deriv 1 r).mul (((hi.const_mul 3).const_sub (4*N)).sub (hi.inv hr0.ne')))).congr_of_eventuallyEq he
  rw [curvature_eq hN hr0 hd, he.eq_of_nhds]
  change 1 ≤ -1/r^2 + 2*1 +
    (deriv (step 1) r * (4*N - 3*r - r⁻¹) + step 1 r * (-(3*1) - -1/r^2)) +
      (r⁻¹ + 2*r + step 1 r * (4*N-3*r-r⁻¹))^2
  have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hsq : 1 / r^2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hr0)).mpr (by nlinarith)
  have h1 : 0 ≤ step 1 r := Real.smoothTransition.nonneg _
  have h2 : step 1 r ≤ 1 := Real.smoothTransition.le_one _
  have h3 : 0 ≤ deriv (step 1) r := (step_mono 1).deriv_nonneg
  have h4 : 0 ≤ 4*N-3*r-r⁻¹ := by linarith
  have h5 : 2 ≤ r⁻¹ + 2*r + step 1 r * (4*N-3*r-r⁻¹) := by
    linarith [mul_nonneg h1 h4, inv_pos.mpr hr0]
  rw [neg_div]
  nlinarith only [hsq, h1, h2, h5, mul_nonneg h3 h4,
    mul_nonneg h1 (one_div_nonneg.mpr (sq_nonneg r))]

theorem curvature_right (hN : 100 ≤ N) (hr : 7*N ≤ r) :
    1 ≤ deriv (deriv (profile N)) r / profile N r := by
  let a := 7*N+1
  have he : slope N =ᶠ[𝓝 r] (fun x : ℝ =>
      4*N - x + step a x * (x-4*N-1)) := by
    filter_upwards [lt_mem_nhds (show 2 < r by linarith)] with x hx
    unfold slope p
    rw [step_one (show (1:ℝ)+1 ≤ x by linarith)]
    dsimp [a]
    ring
  have hi := hasDerivAt_id' r
  have hd := ((hi.const_sub (4*N)).add ((step_deriv a r).mul
      ((hi.sub_const (4*N)).sub_const 1))).congr_of_eventuallyEq he
  rw [curvature_eq hN (by linarith : 0 < r) hd, he.eq_of_nhds]
  change 1 ≤ -1 + (deriv (step a) r * (r-4*N-1) + step a r * 1) +
      (4*N - r + step a r * (r-4*N-1))^2
  have hx : 1 ≤ r - 4*N - 1 := by linarith
  have hy : 0 ≤ 1 - step a r := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hz : 0 ≤ deriv (step a) r := (step_mono a).deriv_nonneg
  have hq : 4*N - r + step a r * (r-4*N-1) ≤ -1 - (1-step a r) := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hx)]
  nlinarith only [hy, hq, mul_nonneg hz (show 0 ≤ r-4*N-1 by linarith)]


theorem exterior (hN : 100 ≤ N) (hr : 0 < r) (he : N ≤ |r - 4*N|) :
    1 ≤ deriv (deriv (profile N)) r / profile N r := by
  by_cases h1 : r < 1
  · exact curvature_origin hN hr h1
  by_cases h2 : r ≤ 2
  · exact curvature_left hN (le_of_not_gt h1) h2
  by_cases h7 : 7*N ≤ r
  · exact curvature_right hN h7
  rw [curvature_mid hN (by linarith) (by linarith)]
  have hsq : N^2 ≤ |r - 4*N|^2 := by
    exact pow_le_pow_left₀ (by linarith) he 2
  rw [sq_abs] at hsq
  nlinarith

theorem tail (hN : 100 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 8*N ≤ r → profile N r = c * Real.exp (-r) := by
  let F := fun r : ℝ => profile N r * Real.exp r
  have hd : ∀ r ∈ Set.Ioi (7*N+2), HasDerivAt F 0 r := by
    intro r hr
    have hr' : 7*N+2 < r := hr
    have hS : slope N r = -1 := by
      unfold slope p
      rw [step_one (show (1:ℝ)+1 ≤ r by linarith),
          step_one (show 7*N+1+1 ≤ r by linarith)]
      ring
    have d := (profile_deriv hN (by linarith : 0 < r)).mul (Real.hasDerivAt_exp r)
    rwa [hS, neg_one_mul, neg_mul, neg_add_cancel] at d
  have hconst : ∀ x ∈ Set.Ioi (7*N+2), F x = F (8*N) := by
    intro x hx
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hx (show 7*N+2 < 8*N by linarith)
  refine ⟨F (8*N), mul_pos (pos N (by linarith)) (Real.exp_pos _), ?_⟩
  intro r hr
  rw [← hconst r (show 7*N+2 < r by linarith)]
  simp [F, mul_assoc, ← Real.exp_add]

end Ref623

theorem exists_referenceProfile (N : ℝ) (hN : 100 ≤ N) :
    ∃ f : ℝ → ℝ, IsReferenceProfile N f := by
  refine ⟨Ref623.profile N, Ref623.smooth hN, fun _ h => Ref623.pos N h,
    fun _ h => Ref623.origin hN h, ?_, ?_,
    fun _ hr he => Ref623.exterior hN hr he, Ref623.tail hN⟩
  · intro r hr
    obtain ⟨hl, hu⟩ := abs_le.mp hr
    have hr0 : 0 < r := by linarith
    rw [(Ref623.profile_deriv hN hr0).deriv,
      mul_div_cancel_right₀ _ (Ref623.pos N hr0).ne']
    exact (Ref623.slope_mid (by linarith : 2 < r)
      (by linarith : r < 7*N+1)).eq_of_nhds
  · intro r hr
    obtain ⟨hl, hu⟩ := abs_le.mp hr
    exact Ref623.curvature_mid hN (by linarith) (by linarith)

end PC623
end

-- ShapeSpec

noncomputable section
open scoped ContDiff
namespace PC623

structure Shape (C : ℝ) where
  U : ℝ → ℝ
  smU : ContDiff ℝ ∞ U
  boundU0 : ∀ z : ℝ, |U z| ≤ C
  boundU1 : ∀ z : ℝ, |(deriv (U)) z| ≤ C
  boundU2 : ∀ z : ℝ, |(deriv (deriv (U))) z| ≤ C
  boundU3 : ∀ z : ℝ, |(deriv (deriv (deriv (U)))) z| ≤ C
  boundU4 : ∀ z : ℝ, |(deriv (deriv (deriv (deriv (U))))) z| ≤ C
  coreU0 : ∀ z : ℝ, |z| ≤ 1 → U z = z
  coreU1 : ∀ z : ℝ, |z| ≤ 1 → (deriv (U)) z = 1
  coreU2 : ∀ z : ℝ, |z| ≤ 1 → (deriv (deriv (U))) z = 0
  coreU3 : ∀ z : ℝ, |z| ≤ 1 → (deriv (deriv (deriv (U)))) z = 0
  coreU4 : ∀ z : ℝ, |z| ≤ 1 → (deriv (deriv (deriv (deriv (U))))) z = 0
  farU0 : ∀ z : ℝ, 3 ≤ |z| → U z = 0
  farU1 : ∀ z : ℝ, 3 ≤ |z| → (deriv (U)) z = 0
  farU2 : ∀ z : ℝ, 3 ≤ |z| → (deriv (deriv (U))) z = 0
  farU3 : ∀ z : ℝ, 3 ≤ |z| → (deriv (deriv (deriv (U)))) z = 0
  farU4 : ∀ z : ℝ, 3 ≤ |z| → (deriv (deriv (deriv (deriv (U))))) z = 0
  B : ℝ → ℝ
  smB : ContDiff ℝ ∞ B
  boundB0 : ∀ z : ℝ, |B z| ≤ C
  boundB1 : ∀ z : ℝ, |(deriv (B)) z| ≤ C
  boundB2 : ∀ z : ℝ, |(deriv (deriv (B))) z| ≤ C
  boundB3 : ∀ z : ℝ, |(deriv (deriv (deriv (B)))) z| ≤ C
  boundB4 : ∀ z : ℝ, |(deriv (deriv (deriv (deriv (B))))) z| ≤ C
  coreB0 : ∀ z : ℝ, |z| ≤ 1 → B z = 1
  coreB1 : ∀ z : ℝ, |z| ≤ 1 → (deriv (B)) z = 0
  coreB2 : ∀ z : ℝ, |z| ≤ 1 → (deriv (deriv (B))) z = 0
  coreB3 : ∀ z : ℝ, |z| ≤ 1 → (deriv (deriv (deriv (B)))) z = 0
  coreB4 : ∀ z : ℝ, |z| ≤ 1 → (deriv (deriv (deriv (deriv (B))))) z = 0
  farB0 : ∀ z : ℝ, 3 ≤ |z| → B z = 0
  farB1 : ∀ z : ℝ, 3 ≤ |z| → (deriv (B)) z = 0
  farB2 : ∀ z : ℝ, 3 ≤ |z| → (deriv (deriv (B))) z = 0
  farB3 : ∀ z : ℝ, 3 ≤ |z| → (deriv (deriv (deriv (B)))) z = 0
  farB4 : ∀ z : ℝ, 3 ≤ |z| → (deriv (deriv (deriv (deriv (B))))) z = 0
  cross12 : ∀ z : ℝ, deriv U z * deriv (deriv B) z = 0
  cross21 : ∀ z : ℝ, deriv (deriv U) z * deriv B z = 0

end PC623
end

-- Shape

noncomputable section
open Filter
open scoped ContDiff Topology

namespace PC623

private def innerCut : ContDiffBump (0 : ℝ) :=
  ⟨5/4, 3/2, by norm_num, by norm_num⟩

private def outerCut : ContDiffBump (0 : ℝ) :=
  ⟨2, 5/2, by norm_num, by norm_num⟩

private def linearCut (z : ℝ) := z * innerCut z

private theorem linearCut_core {z : ℝ} (hz : |z| ≤ 1) :
    linearCut =ᶠ[𝓝 z] id := by
  have h : |z| < 5/4 := by linarith
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with y hy
  have hc : innerCut y = 1 := innerCut.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact le_of_lt hy)
  simp [linearCut, hc]

private theorem linearCut_zero {z : ℝ} (hz : 3/2 < |z|) :
    linearCut =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds hz)] with y hy
  have hc : innerCut y = 0 := innerCut.zero_of_le_dist
    (by rw [Real.dist_eq, sub_zero]; exact le_of_lt hy)
  simp [linearCut, hc]

private theorem outerCut_core {z : ℝ} (hz : |z| < 2) :
    (fun y : ℝ ↦ outerCut y) =ᶠ[𝓝 z] (fun _ ↦ 1) := by
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hz)] with y hy
  exact outerCut.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact le_of_lt hy)

private theorem outerCut_zero {z : ℝ} (hz : 3 ≤ |z|) :
    (fun y : ℝ ↦ outerCut y) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  have h : 5/2 < |z| := by linarith
  filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds h)] with y hy
  exact outerCut.zero_of_le_dist
    (by rw [Real.dist_eq, sub_zero]; exact le_of_lt hy)

private theorem bounded_jet (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≤ N → ∀ z : ℝ, |iteratedDeriv n f z| ≤ C := by
  have bound (n : ℕ) : ∃ C : ℝ, ∀ z : ℝ, |iteratedDeriv n f z| ≤ C := by
    have hs : HasCompactSupport (iteratedDeriv n f) := by
      induction n with
      | zero => simpa using hc
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    obtain ⟨C,hC⟩ := ((hf.continuous_iteratedDeriv n (by simp)).norm
      ).bddAbove_range_of_hasCompactSupport hs.norm
    exact ⟨C, fun z ↦ hC (Set.mem_range_self z)⟩
  induction N with
  | zero =>
    obtain ⟨A,hA⟩ := bound 0
    refine ⟨max 1 A, le_max_left _ _, ?_⟩
    intro n hn z
    rw [Nat.eq_zero_of_le_zero hn]
    exact (hA z).trans (le_max_right _ _)
  | succ N ih =>
    obtain ⟨A,hA,hAn⟩ := ih
    obtain ⟨B,hB⟩ := bound (N+1)
    refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
    intro n hn z
    by_cases h : n = N+1
    · rw [h]; exact (hB z).trans (le_max_right _ _)
    · exact (hAn n (by omega) z).trans (le_max_left _ _)

/-- The two transitions are disjoint. All derivatives through order four,
    including order zero, have a common global bound. -/
theorem exists_shape : ∃ C : ℝ, 1 ≤ C ∧ Nonempty (Shape C) := by
  have hu : ContDiff ℝ ∞ linearCut := contDiff_id.mul innerCut.contDiff
  have hb : ContDiff ℝ ∞ (fun y : ℝ ↦ outerCut y) := outerCut.contDiff
  have hc : HasCompactSupport linearCut := innerCut.hasCompactSupport.mul_left (f := id)
  obtain ⟨A,hA,hAn⟩ := bounded_jet _ hu hc 4
  obtain ⟨B,_,hBn⟩ := bounded_jet _ hb outerCut.hasCompactSupport 4
  have hU (n : ℕ) (hn : n ≤ 4) (z : ℝ) :
      |iteratedDeriv n linearCut z| ≤ max A B :=
    (hAn n hn z).trans (le_max_left _ _)
  have hB (n : ℕ) (hn : n ≤ 4) (z : ℝ) :
      |iteratedDeriv n (fun y ↦ outerCut y) z| ≤ max A B :=
    (hBn n hn z).trans (le_max_right _ _)
  refine ⟨max A B, hA.trans (le_max_left _ _), ⟨{
    U := linearCut
    smU := hu
    boundU0 := by
      simpa only [iteratedDeriv_zero] using hU 0 (by decide)
    boundU1 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hU 1 (by decide)
    boundU2 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hU 2 (by decide)
    boundU3 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hU 3 (by decide)
    boundU4 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hU 4 (by decide)
    coreU0 := by
      intro z hz
      exact (linearCut_core hz).eq_of_nhds
    coreU1 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_core hz).deriv_eq
    coreU2 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_core hz).deriv.deriv_eq
    coreU3 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_core hz).deriv.deriv.deriv_eq
    coreU4 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_core hz).deriv.deriv.deriv.deriv_eq
    farU0 := by
      intro z hz
      exact (linearCut_zero (z := z) (by linarith)).eq_of_nhds
    farU1 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_zero (z := z) (by linarith)).deriv_eq
    farU2 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_zero (z := z) (by linarith)).deriv.deriv_eq
    farU3 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_zero (z := z) (by linarith)).deriv.deriv.deriv_eq
    farU4 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (linearCut_zero (z := z) (by linarith)).deriv.deriv.deriv.deriv_eq
    B := outerCut
    smB := hb
    boundB0 := by
      simpa only [iteratedDeriv_zero] using hB 0 (by decide)
    boundB1 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 1 (by decide)
    boundB2 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 2 (by decide)
    boundB3 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 3 (by decide)
    boundB4 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 4 (by decide)
    coreB0 := by
      intro z hz
      exact (outerCut_core (z := z) (by linarith)).eq_of_nhds
    coreB1 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_core (z := z) (by linarith)).deriv_eq
    coreB2 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_core (z := z) (by linarith)).deriv.deriv_eq
    coreB3 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_core (z := z) (by linarith)).deriv.deriv.deriv_eq
    coreB4 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_core (z := z) (by linarith)).deriv.deriv.deriv.deriv_eq
    farB0 := by
      intro z hz
      exact (outerCut_zero hz).eq_of_nhds
    farB1 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_zero hz).deriv_eq
    farB2 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_zero hz).deriv.deriv_eq
    farB3 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_zero hz).deriv.deriv.deriv_eq
    farB4 := by
      intro z hz
      simpa only [deriv_id', deriv_const'] using (outerCut_zero hz).deriv.deriv.deriv.deriv_eq
    cross12 := by
      intro z
      by_cases hz : |z| < 2
      · rw [(outerCut_core hz).deriv.deriv_eq, deriv_const', deriv_const, mul_zero]
      · rw [(linearCut_zero (z := z) (by linarith)).deriv_eq, deriv_const, zero_mul]
    cross21 := by
      intro z
      by_cases hz : |z| < 2
      · rw [(outerCut_core hz).deriv_eq, deriv_const, mul_zero]
      · rw [(linearCut_zero (z := z) (by linarith)).deriv.deriv_eq, deriv_const',
          deriv_const, zero_mul]
  }⟩⟩

end PC623
end

-- Drive

noncomputable section
open scoped ContDiff Real Topology
open Filter

namespace PC623

/-- Data in the reference coordinate y. X is the forward transformation. -/
structure Drive (N : ℝ) where
  X : ℝ × ℝ → ℝ
  J : ℝ × ℝ → ℝ
  K : ℝ × ℝ → ℝ
  L : ℝ × ℝ → ℝ
  w : ℝ × ℝ → ℝ
  E : ℝ × ℝ → ℝ
  S : ℝ × ℝ → ℝ
  Z : ℝ × ℝ → ℝ
  smX : ContDiff ℝ ∞ X
  smJ : ContDiff ℝ ∞ J
  smK : ContDiff ℝ ∞ K
  smL : ContDiff ℝ ∞ L
  smw : ContDiff ℝ ∞ w
  smE : ContDiff ℝ ∞ E
  smS : ContDiff ℝ ∞ S
  Xy : ∀ t y, HasDerivAt (fun r => X (t,r)) (J (t,y)) y
  Xt : ∀ t y, HasDerivAt (fun s => X (s,y)) (w (t,y)) t
  Jy : ∀ t y, HasDerivAt (fun r => J (t,r)) (K (t,y)) y
  Jt : ∀ t y, HasDerivAt (fun s => J (s,y)) (Z (t,y)) t
  Ky : ∀ t y, HasDerivAt (fun r => K (t,r)) (L (t,y)) y
  wy : ∀ t y, HasDerivAt (fun r => w (t,r)) (Z (t,y)) y
  Sy : ∀ t y, HasDerivAt (fun r => S (t,r)) (w (t,y) * J (t,y) / 2) y
  St : ∀ t y, HasDerivAt (fun s => S (s,y)) (E (t,y)) t
  jac : ∀ t y, (1:ℝ)/2 ≤ J (t,y) ∧ J (t,y) ≤ 3/2
  curv : ∀ t y, |K (t,y)| ≤ 1 ∧ |L (t,y)| ≤ 1
  rate : ∀ t y, E (t,y) - w (t,y)^2 / 4 ≤ N^2 / 100
  core : ∀ t y, |y - 4*N| ≤ N → J (t,y) = 1 ∧ K (t,y) = 0 ∧ L (t,y) = 0 ∧
    ∃ a : ℝ, E (t,y) - w (t,y)^2 / 4 = -5 - 4*a*(y-4*N) - 4*a^2
  far : ∀ t y, 3*N ≤ |y - 4*N| → X (t,y) = y ∧ J (t,y) = 1 ∧
    K (t,y) = 0 ∧ L (t,y) = 0 ∧ w (t,y) = 0 ∧ E (t,y) = 1 ∧ S (t,y) = t
  per : ∀ t y, X (t+2*π,y) = X (t,y) ∧
    J (t+2*π,y) = J (t,y) ∧
    K (t+2*π,y) = K (t,y) ∧
    L (t+2*π,y) = L (t,y) ∧
    w (t+2*π,y) = w (t,y) ∧
    E (t+2*π,y) = E (t,y) ∧
    S (t+2*π,y) = S (t,y) + 2*π

namespace Drive

variable {N : ℝ} (D : Drive N)

theorem jac_pos (t y : ℝ) : 0 < D.J (t,y) := by linarith [(D.jac t y).1]

theorem inc (t : ℝ) : StrictMono fun y => D.X (t,y) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(D.Xy t y).deriv]
  exact D.jac_pos t y

theorem onto (hN : 100 ≤ N) (t : ℝ) : Function.Surjective (fun y => D.X (t,y)) := by
  intro x
  let a := min x 0
  let b := max x (8*N)
  have ha : a ≤ x := min_le_left _ _
  have hb : x ≤ b := le_max_left _ _
  have ha' : a ≤ 0 := min_le_right _ _
  have hb' : 8*N ≤ b := le_max_right _ _
  have hfa := (D.far t a (by linarith [neg_le_abs (a-4*N)])).1
  have hfb := (D.far t b (by linarith [le_abs_self (b-4*N)])).1
  have hcont : Continuous fun y => D.X (t,y) :=
    D.smX.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (ha.trans hb) hcont.continuousOn
    (show x ∈ Set.Icc (D.X (t,a)) (D.X (t,b)) from ⟨hfa.symm ▸ ha, hfb.symm ▸ hb⟩)
  exact ⟨y,hy⟩

/-- Pullback of the physical potential. -/
def potential (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv f) p.2 / f p.2 / D.J p ^ 2 -
  2 * (deriv f p.2 / f p.2) * D.K p / D.J p ^ 3 -
  D.L p / (2 * D.J p ^ 3) + 5 * D.K p ^ 2 / (4 * D.J p ^ 4) -
  (D.E p - D.w p ^ 2 / 4)

end Drive
end PC623
end

-- Motion

noncomputable section
open scoped ContDiff Real Topology
open Real
namespace PC623.Shape

variable {C : ℝ} (A : Shape C) (N : ℝ)

def coord (N : ℝ) (y : ℝ) : ℝ := (y-4*N)/N
def d (p : ℝ × ℝ) : ℝ :=
  8*cos p.1 * (deriv (A.U)) (coord N p.2) -
  6*cos p.1^2 * (deriv (A.B)) (coord N p.2) / N
def J (p : ℝ × ℝ) : ℝ :=
  1 + (8*cos p.1 * (deriv (deriv (A.U))) (coord N p.2) / N -
  6*cos p.1^2 * (deriv (deriv (A.B))) (coord N p.2) / N^2)
def K (p : ℝ × ℝ) : ℝ :=
  8*cos p.1 * (deriv (deriv (deriv (A.U)))) (coord N p.2) / N^2 -
  6*cos p.1^2 * (deriv (deriv (deriv (A.B)))) (coord N p.2) / N^3
def L (p : ℝ × ℝ) : ℝ :=
  8*cos p.1 * (deriv (deriv (deriv (deriv (A.U))))) (coord N p.2) / N^3 -
  6*cos p.1^2 * (deriv (deriv (deriv (deriv (A.B))))) (coord N p.2) / N^4
def X (p : ℝ × ℝ) : ℝ :=
  p.2 + A.d N p
def w (p : ℝ × ℝ) : ℝ :=
  -8*sin p.1 * (deriv (A.U)) (coord N p.2) +
  12*cos p.1*sin p.1 * (deriv (A.B)) (coord N p.2) / N
def Z (p : ℝ × ℝ) : ℝ :=
  -8*sin p.1 * (deriv (deriv (A.U))) (coord N p.2) / N +
  12*cos p.1*sin p.1 * (deriv (deriv (A.B))) (coord N p.2) / N^2
def acc (p : ℝ × ℝ) : ℝ :=
  -8*cos p.1 * (deriv (A.U)) (coord N p.2) +
  12*(cos p.1^2-sin p.1^2) * (deriv (A.B)) (coord N p.2) / N
def Gt (p : ℝ × ℝ) : ℝ :=
  -8*sin p.1*N * A.U (coord N p.2) +
  12*cos p.1*sin p.1 * A.B (coord N p.2)
def Gtt (p : ℝ × ℝ) : ℝ :=
  -8*cos p.1*N * A.U (coord N p.2) +
  12*(cos p.1^2-sin p.1^2) * A.B (coord N p.2)
def S (p : ℝ × ℝ) : ℝ :=
  p.1 + A.Gt N p / 2 + A.d N p * A.w N p / 4
def E (p : ℝ × ℝ) : ℝ :=
  1 + A.Gtt N p / 2 + (A.w N p ^ 2 + A.d N p * A.acc N p) / 4

end PC623.Shape
end

-- MotionSmooth

noncomputable section
open scoped ContDiff Real Topology
open Real
namespace PC623.Shape

variable {C : ℝ} (A : Shape C) (N : ℝ)

theorem smU1 : ContDiff ℝ ∞ (deriv (A.U)) :=
  (contDiff_infty_iff_deriv.mp A.smU).2

theorem smU2 : ContDiff ℝ ∞ (deriv (deriv (A.U))) :=
  (contDiff_infty_iff_deriv.mp A.smU1).2

theorem smU3 : ContDiff ℝ ∞ (deriv (deriv (deriv (A.U)))) :=
  (contDiff_infty_iff_deriv.mp A.smU2).2

theorem smU4 : ContDiff ℝ ∞ (deriv (deriv (deriv (deriv (A.U))))) :=
  (contDiff_infty_iff_deriv.mp A.smU3).2

theorem smB1 : ContDiff ℝ ∞ (deriv (A.B)) :=
  (contDiff_infty_iff_deriv.mp A.smB).2

theorem smB2 : ContDiff ℝ ∞ (deriv (deriv (A.B))) :=
  (contDiff_infty_iff_deriv.mp A.smB1).2

theorem smB3 : ContDiff ℝ ∞ (deriv (deriv (deriv (A.B)))) :=
  (contDiff_infty_iff_deriv.mp A.smB2).2

theorem smB4 : ContDiff ℝ ∞ (deriv (deriv (deriv (deriv (A.B))))) :=
  (contDiff_infty_iff_deriv.mp A.smB3).2

theorem smd : ContDiff ℝ ∞ (A.d N) := by
  have hu := A.smU1
  have hb := A.smB1
  unfold d coord
  fun_prop

theorem smJ : ContDiff ℝ ∞ (A.J N) := by
  have hu := A.smU2
  have hb := A.smB2
  unfold J coord
  fun_prop

theorem smK : ContDiff ℝ ∞ (A.K N) := by
  have hu := A.smU3
  have hb := A.smB3
  unfold K coord
  fun_prop

theorem smL : ContDiff ℝ ∞ (A.L N) := by
  have hu := A.smU4
  have hb := A.smB4
  unfold L coord
  fun_prop

theorem smX : ContDiff ℝ ∞ (A.X N) := by
  have hu := A.smU1
  have hb := A.smB1
  unfold X d coord
  fun_prop

theorem smw : ContDiff ℝ ∞ (A.w N) := by
  have hu := A.smU1
  have hb := A.smB1
  unfold w coord
  fun_prop

theorem smacc : ContDiff ℝ ∞ (A.acc N) := by
  have hu := A.smU1
  have hb := A.smB1
  unfold acc coord
  fun_prop

theorem smGt : ContDiff ℝ ∞ (A.Gt N) := by
  have hu := A.smU
  have hb := A.smB
  unfold Gt coord
  fun_prop

theorem smGtt : ContDiff ℝ ∞ (A.Gtt N) := by
  have hu := A.smU
  have hb := A.smB
  unfold Gtt coord
  fun_prop

theorem smS : ContDiff ℝ ∞ (A.S N) := by
  have hu := A.smU1
  have hb := A.smB1
  have hu0 := A.smU
  have hb0 := A.smB
  unfold S Gt d w coord
  fun_prop

theorem smE : ContDiff ℝ ∞ (A.E N) := by
  have hu := A.smU1
  have hb := A.smB1
  have hu0 := A.smU
  have hb0 := A.smB
  unfold E Gtt w d acc coord
  fun_prop

end PC623.Shape
end

-- Spatial

noncomputable section
open scoped ContDiff Real Topology
open Real
namespace PC623.Shape

variable {C : ℝ} (A : Shape C) (N : ℝ)

private theorem coord_derivative {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (y : ℝ) :
    HasDerivAt (fun r => F (coord N r)) (deriv F (coord N y) * (1/N)) y :=
  ((contDiff_infty_iff_deriv.mp hf).1 _).hasDerivAt.comp y
    (((hasDerivAt_id' y).sub_const (4*N)).div_const N)

theorem dy (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.d N (t,r)) (A.J N (t,y) - 1) y := by
  refine (((coord_derivative N A.smU1 y).const_mul (8*cos t)).sub
    (((coord_derivative N A.smB1 y).const_mul (6*cos t^2)).div_const N)).congr_deriv ?_
  unfold J
  dsimp only
  field_simp
  ring

theorem Jy (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.J N (t,r)) (A.K N (t,y)) y := by
  refine (((((coord_derivative N A.smU2 y).const_mul (8*cos t)).div_const N).sub
    (((coord_derivative N A.smB2 y).const_mul (6*cos t^2)).div_const (N^2))).const_add 1).congr_deriv ?_
  unfold K
  dsimp only
  field_simp

theorem Ky (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.K N (t,r)) (A.L N (t,y)) y := by
  refine ((((coord_derivative N A.smU3 y).const_mul (8*cos t)).div_const (N^2)).sub
    (((coord_derivative N A.smB3 y).const_mul (6*cos t^2)).div_const (N^3))).congr_deriv ?_
  unfold L
  dsimp only
  field_simp

theorem wy (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.w N (t,r)) (A.Z N (t,y)) y := by
  refine (((coord_derivative N A.smU1 y).const_mul (-8*sin t)).add
    (((coord_derivative N A.smB1 y).const_mul (12*cos t*sin t)).div_const N)).congr_deriv ?_
  unfold Z
  dsimp only
  field_simp

theorem Gty (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.Gt N (t,r)) (A.w N (t,y)) y := by
  refine (((coord_derivative N A.smU y).const_mul (-8*sin t*N)).add
    ((coord_derivative N A.smB y).const_mul (12*cos t*sin t))).congr_deriv ?_
  unfold w
  dsimp only
  field_simp

theorem Xy (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.X N (t,r)) (A.J N (t,y)) y := by
  exact ((hasDerivAt_id' y).add (A.dy N hN t y)).congr_deriv (by ring)

end PC623.Shape
end

-- Temporal

noncomputable section
open scoped ContDiff Real Topology
open Real
namespace PC623.Shape

variable {C : ℝ} (A : Shape C) (N : ℝ)

theorem dt (t y : ℝ) :
    HasDerivAt (fun s => A.d N (s,y)) (A.w N (t,y)) t := by
  refine ((((hasDerivAt_cos t).const_mul 8).mul_const ((deriv (A.U)) (coord N y))).sub
    (((((hasDerivAt_cos t).pow 2).const_mul 6).mul_const ((deriv (A.B)) (coord N y))).div_const N)).congr_deriv ?_
  unfold w
  norm_num
  ring

theorem Jt (t y : ℝ) :
    HasDerivAt (fun s => A.J N (s,y)) (A.Z N (t,y)) t := by
  refine ((((((hasDerivAt_cos t).const_mul 8).mul_const ((deriv (deriv (A.U))) (coord N y))).div_const N).sub
    (((((hasDerivAt_cos t).pow 2).const_mul 6).mul_const ((deriv (deriv (A.B))) (coord N y))).div_const (N^2))).const_add 1).congr_deriv ?_
  unfold Z
  norm_num
  ring

theorem wt (t y : ℝ) :
    HasDerivAt (fun s => A.w N (s,y)) (A.acc N (t,y)) t := by
  refine ((((hasDerivAt_sin t).const_mul (-8)).mul_const ((deriv (A.U)) (coord N y))).add
    (((((hasDerivAt_cos t).const_mul 12).mul (hasDerivAt_sin t)).mul_const ((deriv (A.B)) (coord N y))).div_const N)).congr_deriv ?_
  unfold acc
  norm_num
  ring

theorem Gt_time (t y : ℝ) :
    HasDerivAt (fun s => A.Gt N (s,y)) (A.Gtt N (t,y)) t := by
  refine (((((hasDerivAt_sin t).const_mul (-8)).mul_const N).mul_const (A.U (coord N y))).add
    ((((hasDerivAt_cos t).const_mul 12).mul (hasDerivAt_sin t)).mul_const (A.B (coord N y)))).congr_deriv ?_
  unfold Gtt
  dsimp only
  ring

theorem Xt (t y : ℝ) :
    HasDerivAt (fun s => A.X N (s,y)) (A.w N (t,y)) t :=
  (A.dt N t y).const_add y

theorem St (t y : ℝ) :
    HasDerivAt (fun s => A.S N (s,y)) (A.E N (t,y)) t := by
  refine (((hasDerivAt_id' t).add ((A.Gt_time N t y).div_const 2)).add
    (((A.dt N t y).mul (A.wt N t y)).div_const 4)).congr_deriv ?_
  unfold E
  ring

end PC623.Shape
end

-- Phase

noncomputable section
open scoped ContDiff Real Topology
open Real
namespace PC623.Shape

variable {C : ℝ} (A : Shape C) (N : ℝ)

theorem comm (hN : 0 < N) (t y : ℝ) :
    A.d N (t,y) * A.Z N (t,y) = A.w N (t,y) * (A.J N (t,y)-1) := by
  unfold d Z w J
  dsimp only
  rw [add_sub_cancel_left]
  field_simp
  linear_combination 48 * N * cos t^2 * sin t * (A.cross12 (coord N y)) -
    48 * N * cos t^2 * sin t * (A.cross21 (coord N y))

theorem Sy (hN : 0 < N) (t y : ℝ) :
    HasDerivAt (fun r => A.S N (t,r)) (A.w N (t,y) * A.J N (t,y) / 2) y := by
  refine ((((A.Gty N hN t y).div_const 2).const_add t).add
    (((A.dy N hN t y).mul (A.wy N hN t y)).div_const 4)).congr_deriv ?_
  rw [A.comm N hN]
  ring

end PC623.Shape
end

-- MotionBands

noncomputable section
open scoped Real
open Real

namespace PC623.Shape
variable {C : ℝ} (A : Shape C) (N : ℝ)

theorem core (hN : 0 < N) (t y : ℝ) (hy : |y - 4*N| ≤ N) :
    A.J N (t,y) = 1 ∧ A.K N (t,y) = 0 ∧ A.L N (t,y) = 0 ∧
    ∃ a : ℝ, A.E N (t,y) - A.w N (t,y)^2 / 4 = -5 - 4*a*(y-4*N) - 4*a^2 := by
  have h : |coord N y| ≤ 1 := by
    rw [coord, abs_div, abs_of_pos hN, div_le_iff₀ hN, one_mul]
    exact hy
  refine ⟨?_, ?_, ?_, cos t, ?_⟩
  · simp [J, A.coreU2 _ h, A.coreB2 _ h]
  · simp [K, A.coreU3 _ h, A.coreB3 _ h]
  · simp [L, A.coreU4 _ h, A.coreB4 _ h]
  · simp only [E, Gtt, w, d, acc, A.coreU0 _ h, A.coreU1 _ h, A.coreB0 _ h,
      A.coreB1 _ h, mul_one, mul_zero, zero_div, add_zero, sub_zero]
    rw [Real.sin_sq]
    unfold coord
    field_simp
    ring

theorem far (hN : 0 < N) (t y : ℝ) (hy : 3*N ≤ |y - 4*N|) :
    A.X N (t,y) = y ∧ A.J N (t,y) = 1 ∧ A.K N (t,y) = 0 ∧
    A.L N (t,y) = 0 ∧ A.w N (t,y) = 0 ∧ A.E N (t,y) = 1 ∧ A.S N (t,y) = t := by
  have h : 3 ≤ |coord N y| := by
    rw [coord, abs_div, abs_of_pos hN, le_div_iff₀ hN]
    exact hy
  simp [X, J, K, L, w, E, S, Gt, Gtt, d, A.farU0 _ h, A.farU1 _ h, A.farU2 _ h,
    A.farU3 _ h, A.farU4 _ h, A.farB0 _ h, A.farB1 _ h, A.farB2 _ h,
    A.farB3 _ h, A.farB4 _ h]

theorem per (t y : ℝ) :
    A.X N (t+2*π,y) = A.X N (t,y) ∧
    A.J N (t+2*π,y) = A.J N (t,y) ∧
    A.K N (t+2*π,y) = A.K N (t,y) ∧
    A.L N (t+2*π,y) = A.L N (t,y) ∧
    A.w N (t+2*π,y) = A.w N (t,y) ∧
    A.E N (t+2*π,y) = A.E N (t,y) ∧
    A.S N (t+2*π,y) = A.S N (t,y) + 2*π := by
  simp only [X, J, K, L, w, E, S, Gt, Gtt, d, acc, cos_add_two_pi, sin_add_two_pi,
    true_and, eq_self]
  ring

end PC623.Shape
end

-- MotionBounds

noncomputable section
open scoped Real
open Real
namespace PC623.Shape

variable {C : ℝ} (A : Shape C) (N : ℝ)

private theorem norm_factor {a b : ℝ} (r : ℝ) (hr : 0 ≤ r)
    (ha : |a| ≤ 1) (hb : |b| ≤ C) : |r*a*b| ≤ r*C := by
  rw [abs_mul, abs_mul, abs_of_nonneg hr]
  calc
    _ ≤ r*1*C := by gcongr
    _ = _ := by ring

private theorem cos_sq_bound (t : ℝ) : |cos t ^ 2| ≤ 1 := by
  rw [abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one t) 2

private theorem motion_part (hC : 1 ≤ C) (hN : 1000000*C ≤ N)
    {a b : ℝ} (ha : |a| ≤ 8*C) (hb : |b| ≤ 6*C)
    (m : ℕ) (hm : 1 ≤ m) :
    |a / N^m - b / N^(m+1)| ≤ 1/2 := by
  have hn : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have h1 : N ≤ N^m := le_self_pow₀ hn (by omega)
  have h2 : N ≤ N^(m+1) := le_self_pow₀ hn (by omega)
  have ha' : |a/N^m| ≤ 1/4 := by
    rw [abs_div, abs_of_pos (pow_pos hp _), div_le_iff₀ (pow_pos hp _)]
    linarith
  have hb' : |b/N^(m+1)| ≤ 1/4 := by
    rw [abs_div, abs_of_pos (pow_pos hp _), div_le_iff₀ (pow_pos hp _)]
    linarith
  exact (abs_sub _ _).trans (by linarith)

theorem jac (hC : 1 ≤ C) (hN : 1000000*C ≤ N) :
    ∀ t y, (1:ℝ)/2 ≤ A.J N (t,y) ∧ A.J N (t,y) ≤ 3/2 := by
  intro t y
  have h := motion_part N hC hN
    (norm_factor 8 (by norm_num) (abs_cos_le_one t) (A.boundU2 (coord N y)))
    (norm_factor 6 (by norm_num) (cos_sq_bound t) (A.boundB2 (coord N y))) 1 le_rfl
  norm_num [abs_le] at h
  simp only [J]
  constructor <;> linarith

theorem curv (hC : 1 ≤ C) (hN : 1000000*C ≤ N) :
    ∀ t y, |A.K N (t,y)| ≤ 1 ∧ |A.L N (t,y)| ≤ 1 := by
  intro t y
  have hK := motion_part N hC hN
    (norm_factor 8 (by norm_num) (abs_cos_le_one t) (A.boundU3 (coord N y)))
    (norm_factor 6 (by norm_num) (cos_sq_bound t) (A.boundB3 (coord N y))) 2 (by decide)
  have hL := motion_part N hC hN
    (norm_factor 8 (by norm_num) (abs_cos_le_one t) (A.boundU4 (coord N y)))
    (norm_factor 6 (by norm_num) (cos_sq_bound t) (A.boundB4 (coord N y))) 3 (by decide)
  exact ⟨hK.trans (by norm_num), hL.trans (by norm_num)⟩

private theorem osc_bound (t : ℝ) : |cos t ^ 2 - sin t ^ 2| ≤ 1 := by
  simpa only [Real.cos_two_mul'] using abs_cos_le_one (2*t)

private theorem div_abs {b : ℝ} (hN : 1 ≤ N) : |b/N| ≤ |b| := by
  have hn : 0 < N := by linarith
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact le_mul_of_one_le_right (abs_nonneg _) hN

theorem rate (hC : 1 ≤ C) (hN : 1000000*C ≤ N) :
    ∀ t y, A.E N (t,y) - A.w N (t,y)^2 / 4 ≤ N^2 / 100 := by
  intro t y
  have hn : 1 ≤ N := by linarith
  have hn0 : 0 ≤ N := by linarith
  have hc : 0 ≤ C := by linarith
  have hcn : C ≤ C*N := le_mul_of_one_le_right hc hn
  have hd : |A.d N (t,y)| ≤ 14*C := by
    simp only [d]
    refine (abs_sub _ _).trans ((add_le_add
      (norm_factor 8 (by norm_num) (abs_cos_le_one t) (A.boundU1 (coord N y)))
      ((div_abs N hn).trans
        (norm_factor 6 (by norm_num) (cos_sq_bound t) (A.boundB1 (coord N y))))).trans ?_)
    linarith
  have ha : |A.acc N (t,y)| ≤ 20*C := by
    simp only [acc, neg_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add
      (norm_factor 8 (by norm_num) (abs_cos_le_one t) (A.boundU1 (coord N y)))
      ((div_abs N hn).trans
        (norm_factor 12 (by norm_num) (osc_bound t) (A.boundB1 (coord N y))))).trans ?_
    linarith
  have hg : |A.Gtt N (t,y)| ≤ 20*C*N := by
    simp only [Gtt, neg_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, mul_right_comm (8 * cos t) N, abs_mul _ N, abs_of_nonneg hn0]
    refine (add_le_add (mul_le_mul_of_nonneg_right
      (norm_factor 8 (by norm_num) (abs_cos_le_one t) (A.boundU0 (coord N y))) hn0)
      (norm_factor 12 (by norm_num) (osc_bound t) (A.boundB0 (coord N y)))).trans ?_
    linarith
  have hdacc : A.d N (t,y) * A.acc N (t,y) ≤ 14*C*(20*C) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd ha (abs_nonneg _) (by positivity)
  have hsq : C*C ≤ C*N := mul_le_mul_of_nonneg_left (by linarith) hc
  have hbig := mul_le_mul_of_nonneg_right hN hn0
  have hgt := (le_abs_self _).trans hg
  rw [E]
  linarith only [hgt, hdacc, hsq, hbig, hcn, hC]

end PC623.Shape
end

-- Inverse

noncomputable section
open Filter
open scoped ContDiff Topology

namespace PC623

private theorem real_linear_invertible (f : ℝ →L[ℝ] ℝ) (hf : f 1 ≠ 0) :
    f.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext_ring
    change f ((f 1)⁻¹ • (1 : ℝ)) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]
  · apply ContinuousLinearMap.ext_ring
    change (f 1)⁻¹ • f 1 = (1 : ℝ)
    rw [smul_eq_mul, inv_mul_cancel₀ hf]

/-- The inverses of increasing smooth real diffeomorphisms depend smoothly on the parameter. -/
theorem exists_smooth_inverse (X : ℝ × ℝ → ℝ) (hX : ContDiff ℝ ∞ X)
    (hpos : ∀ t y : ℝ, 0 < deriv (fun s => X (t,s)) y)
    (hsurj : ∀ t : ℝ, Function.Surjective (fun y => X (t,y))) :
    ∃ Y : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Y ∧
      (∀ t x : ℝ, X (t,Y (t,x)) = x) ∧ (∀ t y : ℝ, Y (t,X (t,y)) = y) := by
  have hinj (t : ℝ) : Function.Injective (fun y => X (t,y)) :=
    (strictMono_of_deriv_pos (hpos t)).injective
  let Y := fun u : ℝ × ℝ => (hsurj u.1 u.2).choose
  have hr (u : ℝ × ℝ) : X (u.1,Y u) = u.2 := (hsurj u.1 u.2).choose_spec
  refine ⟨Y, ?_, fun t x => hr (t,x), fun t y => hinj t (hr (t,X (t,y)))⟩
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z => X (z.1.1,z.2) - z.1.2
  have hF : ContDiff ℝ ∞ F := by
    unfold F
    fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro u
  have hu : ContDiffAt ℝ ∞ F (u,Y u) := hF.contDiffAt
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : ((fderiv ℝ F (u,Y u)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)).IsInvertible := by
    apply real_linear_invertible
    have hd := (hu.differentiableAt pn).hasFDerivAt.comp (Y u)
      (hasFDerivAt_prodMk_right u (Y u))
    have hd' : HasDerivAt (fun s => X (u.1,s) - u.2)
        (((fderiv ℝ F (u,Y u)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)) 1)
        (Y u) := hd.hasDerivAt
    have hg : Differentiable ℝ (fun s => X (u.1,s)) := by
      have h : Differentiable ℝ X := hX.differentiable pn
      fun_prop
    rw [← hd'.deriv, ((hg (Y u)).hasDerivAt.sub_const u.2).deriv]
    exact (hpos u.1 (Y u)).ne'
  apply (hu.contDiffAt_implicitFunction pn hi).congr_of_eventuallyEq
  filter_upwards [hu.eventually_apply_implicitFunction pn hi] with z hz
  apply hinj z.1
  change X (z.1,Y z) = X (z.1,hu.implicitFunction pn hi z)
  change X (z.1,hu.implicitFunction pn hi z) - z.2 = X (u.1,Y u) - u.2 at hz
  rw [hr u, sub_self] at hz
  rw [hr z, sub_eq_zero.mp hz]

end PC623
end

-- Sign

noncomputable section
open scoped ContDiff Topology
open Filter

namespace PC623.Drive
variable {N : ℝ} (D : Drive N) {f : ℝ → ℝ}

theorem potential_smooth (hf : IsReferenceProfile N f) (t y : ℝ) (hy : 0 < y) :
    ContDiffAt ℝ ∞ (D.potential f) (t,y) := by
  have h1 := (contDiff_infty_iff_deriv.mp hf.smooth).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have h0 := hf.smooth
  have hj := D.smJ
  have hk := D.smK
  have hl := D.smL
  have he := D.smE
  have hw := D.smw
  have hj0 := D.jac_pos t y
  have hf0 := hf.pos y hy
  unfold potential
  fun_prop (disch := simp only; positivity)

private theorem potential_far (t y : ℝ) (hfary : 3*N ≤ |y-4*N|) :
    D.potential f (t,y) = deriv (deriv f) y / f y + (-1) := by
  obtain ⟨_, hJ, hK, hL, hw, hE, _⟩ := D.far t y hfary
  simp [potential, hJ, hK, hL, hw, hE, sub_eq_add_neg]

theorem potential_tail (hN : 1000 ≤ N) (hf : IsReferenceProfile N f)
    (t y : ℝ) (hy : 8*N < y) : D.potential f (t,y) = 0 := by
  rw [D.potential_far t y (by linarith [le_abs_self (y-4*N)])]
  obtain ⟨c, hc, htail⟩ := hf.tail
  have eq : f =ᶠ[𝓝 y] (fun s : ℝ => c * Real.exp (-s)) := by
    filter_upwards [lt_mem_nhds hy] with r hr
    exact htail r hr.le
  have d (s : ℝ) : HasDerivAt (fun r : ℝ => c * Real.exp (-r))
      (-(c * Real.exp (-s))) s := by
    have hh := ((hasDerivAt_id' s).neg.exp).const_mul c
    simpa [Pi.neg_def] using hh
  have d1 : deriv (fun s : ℝ => c * Real.exp (-s)) =
      fun s => -(c * Real.exp (-s)) := funext fun s => (d s).deriv
  have d2 := (d y).neg.deriv
  simp only [Pi.neg_def, neg_neg] at d2
  rw [eq.deriv.deriv_eq, d1, d2, eq.eq_of_nhds]
  rw [div_self (mul_pos hc (Real.exp_pos _)).ne']
  norm_num

theorem potential_origin (hN : 1000 ≤ N) (hf : IsReferenceProfile N f)
    (t y : ℝ) (hy : 0 < y) (hy' : y < 1) :
    D.potential f (t,y) = 6 + 4*y^2 + (-1) := by
  rw [D.potential_far t y (by linarith [neg_le_abs (y-4*N)])]
  have eq : f =ᶠ[𝓝 y] (fun s : ℝ => s * Real.exp (s^2)) := by
    filter_upwards [gt_mem_nhds hy'] with r hr
    exact hf.origin r hr.le
  have dsq (s : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
    simpa [Pi.mul_def, pow_two, two_mul] using
      (hasDerivAt_id' s).mul (hasDerivAt_id' s)
  have d1 : deriv (fun s : ℝ => s * Real.exp (s^2)) =
      (fun s => (1+2*s^2)*Real.exp (s^2)) := by
    funext s
    have h := ((hasDerivAt_id' s).mul (dsq s).exp).deriv
    simp only [Pi.mul_def] at h
    rw [h]
    ring
  have d2 := ((((dsq y).const_mul 2).const_add 1).mul (dsq y).exp).deriv
  simp only [Pi.mul_def] at d2
  rw [eq.deriv.deriv_eq, d1, d2, eq.eq_of_nhds]
  field_simp
  ring



private theorem potential_buffer (hN : 1000 ≤ N) (hf : IsReferenceProfile N f)
    (t y : ℝ) (h1 : N ≤ |y-4*N|) (h3 : |y-4*N| ≤ 3*N) :
    0 ≤ D.potential f (t,y) := by
  obtain ⟨hj,hj'⟩ := D.jac t y
  have hj0 := D.jac_pos t y
  obtain ⟨hk,hl⟩ := D.curv t y
  have hs : N^2 ≤ (4*N-y)^2 := by
    have hh : N^2 ≤ |y-4*N|^2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [sq_abs] at hh
    nlinarith
  have hsq : D.J (t,y)^2 ≤ 3 := by nlinarith
  have hcu : (1:ℝ)/8 ≤ D.J (t,y)^3 := by
    have h := pow_le_pow_left₀ (by norm_num) hj 3
    norm_num at h
    exact h
  have hterm₁ : (N^2-1)/3 ≤ ((4*N-y)^2-1)/D.J (t,y)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < D.J (t,y)^2)).mpr
    have hn : 0 ≤ (N^2-1)/3 := by nlinarith
    nlinarith only [hs, mul_le_mul_of_nonneg_left hsq hn]
  have hterm₂ : 2*(4*N-y)*D.K (t,y)/D.J (t,y)^3 ≤ 48*N := by
    apply (div_le_iff₀ (by positivity : 0 < D.J (t,y)^3)).mpr
    have hprod : (4*N-y)*D.K (t,y) ≤ 3*N := by
      apply le_trans (le_abs_self _)
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans (by simpa using h3)
    nlinarith only [hprod, mul_le_mul_of_nonneg_left hcu (show 0 ≤ N by linarith)]
  have hterm₃ : D.L (t,y)/(2*D.J (t,y)^3) ≤ 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*D.J (t,y)^3)).mpr
    linarith [(abs_le.mp hl).2]
  have hterm₄ : 0 ≤ 5*D.K (t,y)^2/(4*D.J (t,y)^4) := by positivity
  unfold potential
  dsimp only
  rw [hf.curvature y h3, hf.slope y h3]
  nlinarith only [hN, hterm₁, hterm₂, hterm₃, hterm₄, D.rate t y, sq_nonneg (N-1000)]

theorem potential_nonneg (hN : 1000 ≤ N) (hf : IsReferenceProfile N f)
    (t y : ℝ) (hy : 0 < y) : 0 ≤ D.potential f (t,y) := by
  by_cases h3 : 3*N ≤ |y-4*N|
  · rw [D.potential_far t y h3]
    linarith [hf.exterior y hy (by linarith)]
  by_cases h1 : N ≤ |y-4*N|
  · exact D.potential_buffer hN hf t y h1 (le_of_not_ge h3)
  obtain ⟨hj, hk, hl, a, he⟩ := D.core t y (le_of_not_ge h1)
  unfold potential
  dsimp only
  rw [hf.curvature y (le_of_not_ge h3), hj, hk, hl, he]
  norm_num
  nlinarith only [sq_nonneg ((y-4*N)+2*a)]

end PC623.Drive
end

-- Chain

noncomputable section
open scoped ContDiff Real Topology
open Filter

namespace PC623.Drive

variable {N : ℝ} (D : Drive N)

theorem slice_smooth {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    ContDiff ℝ ∞ fun x => u (t,x) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

theorem along_space {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (t y : ℝ) :
    HasDerivAt (fun r => u (D.X (t,r))) ((D.J (t,y) : ℂ) * deriv u (D.X (t,y))) y := by
  rw [← Complex.real_smul]
  exact ((hu.differentiable (by simp) _).hasDerivAt).scomp y (D.Xy t y)

theorem along_time {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (t y : ℝ) :
    HasDerivAt (fun s => u (s,D.X (s,y)))
      (deriv (fun s => u (s, D.X (t,y))) t +
       (D.w (t,y) : ℂ) * deriv (fun x => u (t,x)) (D.X (t,y))) t := by
  let F := fderiv ℝ u (t,D.X (t,y))
  have hF : HasFDerivAt u F (t,D.X (t,y)) :=
    (hu.differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun s => u (s,D.X (t,y))) (F (1,0)) t :=
    hF.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (D.X (t,y))))
  have h2 : HasDerivAt (fun x => u (t,x)) (F (0,1)) (D.X (t,y)) :=
    hF.comp_hasDerivAt _ ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _))
  have h3 : HasDerivAt (fun s => u (s,D.X (s,y))) (F (1,D.w (t,y))) t :=
    hF.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (D.Xt t y))
  rw [h1.deriv,h2.deriv,← Complex.real_smul,← map_smul,← map_add]
  simpa using h3

end PC623.Drive
end

-- Amp

noncomputable section
open scoped ContDiff Real Topology
open Filter Complex

namespace PC623.Drive

private theorem exp_div_sqrt {s j : ℝ → ℝ} {s' j' x : ℝ}
    (hs : HasDerivAt s s' x) (hj : HasDerivAt j j' x) (hp : 0 < j x) :
    HasDerivAt (fun r => Complex.exp (I * (s r : ℂ)) / (Real.sqrt (j r) : ℂ))
      (Complex.exp (I * (s x : ℂ)) / (Real.sqrt (j x) : ℂ) *
        (-(j' : ℂ) / (2 * j x) + I * s')) x := by
  have hq : (Real.sqrt (j x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have h0 : (j x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsq : (Real.sqrt (j x) : ℂ)^2 = (j x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  convert (hs.ofReal_comp.const_mul I).cexp.div (hj.sqrt hp.ne').ofReal_comp hq using 1
  push_cast
  field_simp
  linear_combination -(j' : ℂ) * hsq

variable {N : ℝ} (D : Drive N)

def M (p : ℝ × ℝ) : ℂ := Complex.exp (I * (D.S p : ℂ)) / (Real.sqrt (D.J p) : ℂ)
def wave (f : ℝ → ℝ) (p : ℝ × ℝ) : ℂ := f p.2 * D.M p

theorem M_time (t y : ℝ) : HasDerivAt (fun s => D.M (s,y))
    (D.M (t,y) * (-(D.Z (t,y) : ℂ) / (2 * D.J (t,y)) + I * D.E (t,y))) t :=
  exp_div_sqrt (D.St t y) (D.Jt t y) (D.jac_pos t y)

theorem M_space (t y : ℝ) : HasDerivAt (fun r => D.M (t,r))
    (D.M (t,y) * (-(D.K (t,y) : ℂ) / (2 * D.J (t,y)) +
      I * ((D.w (t,y) : ℂ) * D.J (t,y) / 2))) y := by
  simpa only [M, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    using exp_div_sqrt (D.Sy t y) (D.Jy t y) (D.jac_pos t y)

theorem smooth_wave {f : ℝ → ℝ} (hf : IsReferenceProfile N f) :
    ContDiff ℝ ∞ (D.wave f) := by
  have hco : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hs := hco.comp D.smS
  have hj := hco.comp (D.smJ.sqrt (fun p => (D.jac_pos p.1 p.2).ne'))
  unfold wave M
  simp only [div_eq_mul_inv]
  exact (hco.comp (hf.smooth.comp contDiff_snd)).mul
    (((contDiff_const (c := I)).mul hs).cexp.mul (hj.inv (fun p => by
      change (Real.sqrt (D.J p) : ℂ) ≠ 0
      exact_mod_cast (Real.sqrt_pos.mpr (D.jac_pos p.1 p.2)).ne')))

end PC623.Drive
end

-- Slope

noncomputable section
open scoped ContDiff Real Topology
open Filter Complex

namespace PC623.Drive
variable {N : ℝ} (D : Drive N) {f : ℝ → ℝ} {u : ℝ × ℝ → ℂ}

def H (f : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (↑(deriv f p.2) : ℂ) / D.J p - (f p.2 : ℂ) * D.K p / (2 * (D.J p : ℂ)^2) +
  I * f p.2 * D.w p / 2

def Hy (f : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (↑(deriv (deriv f) p.2) : ℂ) / D.J p - (↑(deriv f p.2) : ℂ) * D.K p / (D.J p : ℂ)^2 -
  ((↑(deriv f p.2) : ℂ) * D.K p + (f p.2 : ℂ) * D.L p) / (2 * (D.J p : ℂ)^2) +
  (f p.2 : ℂ) * (D.K p : ℂ)^2 / (D.J p : ℂ)^3 +
  I * ((↑(deriv f p.2) : ℂ) * D.w p + (f p.2 : ℂ) * D.Z p) / 2

theorem cjac (t y : ℝ) : (D.J (t,y) : ℂ) ≠ 0 := by exact_mod_cast (D.jac_pos t y).ne'

set_option maxHeartbeats 800000 in
theorem H_space (hf : IsReferenceProfile N f) (t y : ℝ) :
    HasDerivAt (fun r => D.H f (t,r)) (D.Hy f (t,y)) y := by
  have h0 := D.cjac t y
  have h1 := ((contDiff_infty_iff_deriv.mp hf.smooth).1 y).hasDerivAt.ofReal_comp
  have h2 := ((contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp hf.smooth).2).1 y).hasDerivAt.ofReal_comp
  have hj := (D.Jy t y).ofReal_comp
  have hk := (D.Ky t y).ofReal_comp
  have hw := (D.wy t y).ofReal_comp
  have hsq : 2 * (D.J (t,y) : ℂ)^2 ≠ 0 := by exact mul_ne_zero two_ne_zero (pow_ne_zero _ h0)
  convert ((h2.div hj h0).sub ((h1.mul hk).div ((hj.pow 2).const_mul 2) hsq)).add
    (((h1.const_mul I).mul hw).div_const 2) using 1
  · rfl
  unfold Hy
  norm_num
  field_simp
  ring

theorem ux (hf : IsReferenceProfile N f) (hu : ContDiff ℝ ∞ u)
    (hrel : ∀ t y, u (t,D.X (t,y)) = D.wave f (t,y)) (t y : ℝ) :
    deriv (fun x => u (t,x)) (D.X (t,y)) = D.M (t,y) * D.H f (t,y) := by
  have h1 := ((contDiff_infty_iff_deriv.mp hf.smooth).1 y).hasDerivAt.ofReal_comp
  have ha := D.along_space (slice_smooth hu t) t y
  have hb := h1.mul (D.M_space t y)
  rw [show (fun r => u (t,D.X (t,r))) = (fun r => (f r : ℂ) * D.M (t,r))
    from funext (hrel t)] at ha
  have h0 := D.cjac t y
  apply mul_left_cancel₀ h0
  rw [ha.unique hb]
  unfold H
  dsimp only
  field_simp
  ring

theorem uxx (hf : IsReferenceProfile N f) (hu : ContDiff ℝ ∞ u)
    (hrel : ∀ t y, u (t,D.X (t,y)) = D.wave f (t,y)) (t y : ℝ) :
    (D.J (t,y) : ℂ) * deriv (deriv (fun x => u (t,x))) (D.X (t,y)) =
      D.M (t,y) * (-(D.K (t,y) : ℂ) / (2 * D.J (t,y)) +
        I * ((D.w (t,y) : ℂ) * D.J (t,y) / 2)) * D.H f (t,y) +
      D.M (t,y) * D.Hy f (t,y) := by
  have ha := D.along_space (contDiff_infty_iff_deriv.mp (slice_smooth hu t)).2 t y
  rw [show (fun r => deriv (fun x => u (t,x)) (D.X (t,r))) =
      (fun r => D.M (t,r) * D.H f (t,r)) from funext (D.ux hf hu hrel t)] at ha
  exact ha.unique ((D.M_space t y).mul (D.H_space hf t y))

theorem ut (hf : IsReferenceProfile N f) (hu : ContDiff ℝ ∞ u)
    (hrel : ∀ t y, u (t,D.X (t,y)) = D.wave f (t,y)) (t y : ℝ) :
    deriv (fun s => u (s,D.X (t,y))) t =
      (f y : ℂ) * (D.M (t,y) * (-(D.Z (t,y) : ℂ) / (2 * D.J (t,y)) +
        I * D.E (t,y))) - (D.w (t,y) : ℂ) * (D.M (t,y) * D.H f (t,y)) := by
  have ha := D.along_time hu t y
  rw [show (fun s => u (s,D.X (s,y))) = (fun s => (f y : ℂ) * D.M (s,y))
      from funext (fun s => hrel s y), D.ux hf hu hrel] at ha
  exact eq_sub_of_add_eq (ha.unique ((D.M_time t y).const_mul (f y : ℂ)))

end PC623.Drive
end

-- PDE

noncomputable section
open scoped ContDiff Real Topology
open Complex
namespace PC623.Drive

set_option maxHeartbeats 2000000 in
theorem pde {N : ℝ} (D : Drive N) {f : ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hf : IsReferenceProfile N f) (hu : ContDiff ℝ ∞ u)
    (hrel : ∀ t y, u (t,D.X (t,y)) = D.wave f (t,y)) (t y : ℝ) (hy : 0 < y) :
    Complex.I * deriv (fun s => u (s,D.X (t,y))) t =
      -deriv (deriv (fun x => u (t,x))) (D.X (t,y)) +
      (D.potential f (t,y) : ℂ) * u (t,D.X (t,y)) := by
  have hj := D.cjac t y
  have hf0 : (f y : ℂ) ≠ 0 := by exact_mod_cast (hf.pos y hy).ne'
  rw [D.ut hf hu hrel,hrel]
  apply mul_left_cancel₀ hj
  rw [mul_add _ (-_) _, mul_neg, D.uxx hf hu hrel]
  unfold wave potential H Hy
  dsimp only
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end PC623.Drive
end

-- PhysicalSpec

noncomputable section
open scoped ContDiff Real Topology

namespace PC623

structure OneD (u : ℝ × ℝ → ℂ) (v : ℝ × ℝ → ℝ) : Prop where
  smoothU : ContDiff ℝ ∞ u
  smoothV : ∀ t x : ℝ, 0 < x → ContDiffAt ℝ ∞ v (t,x)
  perU : ∀ t x : ℝ, u (t+2*π,x) = u (t,x)
  perV : ∀ t x : ℝ, v (t+2*π,x) = v (t,x)
  nonneg : ∀ t x : ℝ, 0 < x → 0 ≤ v (t,x)
  originU : ∀ t x : ℝ, 0 < x → x < 1 →
      u (t,x) = (x : ℂ) * (Real.exp (x^2) : ℂ) * Complex.exp (Complex.I * t)
  originV : ∀ t x : ℝ, 0 < x → x < 1 → v (t,x) = 6 + 4*x^2 + (-1)
  tail : ∃ (R : ℝ) (C : ℂ), 1 ≤ R ∧
    (∀ t x : ℝ, R < x → u (t,x) = C * Complex.exp (Complex.I * t - x)) ∧
    (∀ t x : ℝ, R < x → v (t,x) = 0)
  pde : ∀ t x : ℝ, 0 < x →
    Complex.I * deriv (fun s => u (s,x)) t =
      -deriv (deriv (fun r => u (t,r))) x + (v (t,x) : ℂ) * u (t,x)

end PC623
end

-- Physical

noncomputable section
open scoped ContDiff Real Topology
open Filter

namespace PC623
namespace Drive

variable {N : ℝ} (D : Drive N) {f : ℝ → ℝ}

/-- The forward map is stationary to the left of the driven annulus. -/
theorem forward_left (hN : 1000 ≤ N) (t x : ℝ) (hx : x ≤ 1) : D.X (t,x) = x :=
  (D.far t x (by linarith [neg_le_abs (x - 4*N)])).1

theorem forward_pos (hN : 1000 ≤ N) (t y : ℝ) : 0 < D.X (t,y) ↔ 0 < y := by
  have h : D.X (t,0) < D.X (t,y) ↔ 0 < y := (D.inc t).lt_iff_lt
  rw [D.forward_left hN t 0 (by norm_num)] at h
  exact h

theorem forward_neg (hN : 1000 ≤ N) (t y : ℝ) : D.X (t,y) < 0 ↔ y < 0 := by
  have h : D.X (t,y) < D.X (t,0) ↔ y < 0 := (D.inc t).lt_iff_lt
  rw [D.forward_left hN t 0 (by norm_num)] at h
  exact h

theorem forward_inverse (hN : 1000 ≤ N) :
    ∃ Y : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Y ∧
      (∀ t x : ℝ, D.X (t,Y (t,x)) = x) ∧ (∀ t y : ℝ, Y (t,D.X (t,y)) = y) :=
  exists_smooth_inverse D.X D.smX (by
    intro t y
    rw [(D.Xy t y).deriv]
    exact D.jac_pos t y) (D.onto (by linarith))

theorem wave_periodic (f : ℝ → ℝ) (t y : ℝ) :
    D.wave f (t+2*π,y) = D.wave f (t,y) := by
  obtain ⟨_, hj, _, _, _, _, hs⟩ := D.per t y
  unfold wave M
  dsimp only
  rw [hj, hs, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_add, mul_comm Complex.I (2 * (π : ℂ)), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem potential_periodic (f : ℝ → ℝ) (t y : ℝ) :
    D.potential f (t+2*π,y) = D.potential f (t,y) := by
  obtain ⟨_, hj, hk, hl, hw, he, _⟩ := D.per t y
  simp only [potential, hj, hk, hl, hw, he]

theorem wave_far (f : ℝ → ℝ) (t y : ℝ) (hy : 3*N ≤ |y - 4*N|) :
    D.wave f (t,y) = (f y : ℂ) * Complex.exp (Complex.I * t) := by
  obtain ⟨_, hj, _, _, _, _, hs⟩ := D.far t y hy
  simp [wave, M, hj, hs]

end Drive

theorem make_oneD {N : ℝ} (D : Drive N) {f : ℝ → ℝ}
    (hf : IsReferenceProfile N f) (hN : 1000 ≤ N)
    (hpde : ∀ {u : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ u →
      (∀ t y, u (t,D.X (t,y)) = D.wave f (t,y)) →
      ∀ t y : ℝ, 0 < y →
        Complex.I * deriv (fun s => u (s,D.X (t,y))) t =
        -deriv (deriv (fun x => u (t,x))) (D.X (t,y)) +
          (D.potential f (t,y) : ℂ) * u (t,D.X (t,y))) :
    ∃ u v, OneD u v := by
  obtain ⟨Y, hY, hr, hl⟩ := D.forward_inverse hN
  let Z := fun p : ℝ × ℝ => (p.1,Y p)
  let u := D.wave f ∘ Z
  let v := D.potential f ∘ Z
  have hZ : ContDiff ℝ ∞ Z := contDiff_fst.prodMk hY
  have hu : ContDiff ℝ ∞ u := (D.smooth_wave hf).comp hZ
  have urel (t y : ℝ) : u (t,D.X (t,y)) = D.wave f (t,y) := by
    simp only [u, Function.comp_apply, Z, hl]
  have vrel (t y : ℝ) : v (t,D.X (t,y)) = D.potential f (t,y) := by
    simp only [v, Function.comp_apply, Z, hl]
  have hpos (t x : ℝ) (hx : 0 < x) : 0 < Y (t,x) := by
    apply (D.forward_pos hN t (Y (t,x))).mp
    rwa [hr]
  have hper (t x : ℝ) : Y (t+2*π,x) = Y (t,x) := by
    apply (D.inc t).injective
    change D.X (t,Y (t+2*π,x)) = D.X (t,Y (t,x))
    rw [← (D.per t (Y (t+2*π,x))).1, hr, hr]
  have hfar (t x : ℝ) (hx : 3*N ≤ |x-4*N|) : Y (t,x) = x := by
    simpa only [(D.far t x hx).1] using hl t x
  refine ⟨u, v, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    exact (D.potential_smooth hf t (Y (t,x)) (hpos t x hx)).comp (t,x) hZ.contDiffAt
  · intro t x
    simp only [u, Function.comp_apply, Z, hper, D.wave_periodic]
  · intro t x
    simp only [v, Function.comp_apply, Z, hper, D.potential_periodic]
  · intro t x hx
    exact D.potential_nonneg hN hf t (Y (t,x)) (hpos t x hx)
  · intro t x hx hx1
    have h : 3*N ≤ |x-4*N| := by linarith [neg_le_abs (x-4*N)]
    change D.wave f (t,Y (t,x)) = _
    rw [hfar t x h, D.wave_far f t x h, hf.origin x hx1.le, Complex.ofReal_mul]
  · intro t x hx hx1
    change D.potential f (t,Y (t,x)) = _
    rw [hfar t x (by linarith [neg_le_abs (x-4*N)])]
    exact D.potential_origin hN hf t x hx hx1
  · obtain ⟨c, _, hc⟩ := hf.tail
    refine ⟨8*N, (c : ℂ), by linarith, ?_, ?_⟩
    · intro t x hx
      have h : 3*N ≤ |x-4*N| := by linarith [le_abs_self (x-4*N)]
      change D.wave f (t,Y (t,x)) = _
      rw [hfar t x h, D.wave_far f t x h, hc x hx.le, Complex.ofReal_mul,
        Complex.ofReal_exp, Complex.ofReal_neg, sub_eq_add_neg, Complex.exp_add]
      ring
    · intro t x hx
      change D.potential f (t,Y (t,x)) = _
      rw [hfar t x (by linarith [le_abs_self (x-4*N)])]
      exact D.potential_tail hN hf t x hx
  · intro t x hx
    have h := hpde hu urel t (Y (t,x)) (hpos t x hx)
    rw [← vrel t (Y (t,x)), hr t x] at h
    exact h

end PC623
end

-- Radial

noncomputable section
open Filter InnerProductSpace
open scoped ContDiff Topology Laplacian RealInnerProductSpace

namespace PC623

def radialU (u : ℝ × ℝ → ℂ) (h : ℝ → ℂ) (z : ℝ × Space3) : ℂ :=
  if z.2 = 0 then h z.1 else u (z.1, ‖z.2‖) / (‖z.2‖ : ℂ)

def radialV (v : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (z : ℝ × Space3) : ℝ :=
  if z.2 = 0 then 6 + k z.1 else v (z.1, ‖z.2‖)

variable {u : ℝ × ℝ → ℂ} {v : ℝ × ℝ → ℝ} {h : ℝ → ℂ} {k : ℝ → ℝ} {ε : ℝ}

theorem radialU_ne_zero (hh : h 0 ≠ 0) : radialU u h (0, 0) ≠ 0 := by
  simpa [radialU] using hh

private theorem space_near {z : ℝ × Space3} (hx : z.2 ≠ 0) :
    ∀ᶠ y : ℝ × Space3 in 𝓝 z, y.2 ≠ 0 :=
  continuousAt_snd.eventually (isOpen_ne.mem_nhds hx)

private theorem space_small {z : ℝ × Space3} (hx : z.2 = 0) (hε : 0 < ε) :
    ∀ᶠ y : ℝ × Space3 in 𝓝 z, ‖y.2‖ < ε :=
  continuousAt_snd.norm.eventually (gt_mem_nhds (by simpa [hx] using hε))

theorem radialU_smooth
    (hu : ∀ t r : ℝ, 0 < r → ContDiffAt ℝ ∞ u (t, r))
    (hh : ContDiff ℝ ∞ h) (hε : 0 < ε)
    (hlocal : ∀ t r : ℝ, 0 < r → r < ε →
      u (t, r) = (r : ℂ) * (Real.exp (r^2) : ℂ) * h t) :
    ContDiff ℝ ∞ (radialU u h) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hx : z.2 = 0
  · have hs : ContDiffAt ℝ ∞
        (fun y : ℝ × Space3 ↦ (Real.exp (‖y.2‖ ^ 2) : ℂ) * h y.1) z :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (contDiffAt_snd.norm_sq ℝ).exp).mul (hh.contDiffAt.comp z contDiffAt_fst)
    apply hs.congr_of_eventuallyEq
    filter_upwards [space_small hx hε] with y hy
    by_cases h0 : y.2 = 0
    · simp [radialU, h0]
    · rw [radialU, ite_eq_right h0, hlocal _ _ (norm_pos_iff.mpr h0) hy]
      have hne : (‖y.2‖ : ℂ) ≠ 0 := by simp [h0]
      field_simp
  · have hnorm : ContDiffAt ℝ ∞ (fun y : ℝ × Space3 ↦ ‖y.2‖) z :=
      contDiffAt_snd.norm ℝ hx
    have hs : ContDiffAt ℝ ∞
        (fun y : ℝ × Space3 ↦ u (y.1, ‖y.2‖) * (‖y.2‖ : ℂ)⁻¹) z :=
      ((hu z.1 _ (norm_pos_iff.mpr hx)).comp z (contDiffAt_fst.prodMk hnorm)).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hnorm).inv (by simpa using hx))
    apply hs.congr_of_eventuallyEq
    filter_upwards [space_near hx] with y hy
    simp [radialU, hy, div_eq_mul_inv]

theorem radialV_smooth
    (hv : ∀ t r : ℝ, 0 < r → ContDiffAt ℝ ∞ v (t, r))
    (hk : ContDiff ℝ ∞ k) (hε : 0 < ε)
    (hlocal : ∀ t r : ℝ, 0 < r → r < ε → v (t, r) = 6 + 4 * r^2 + k t) :
    ContDiff ℝ ∞ (radialV v k) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hx : z.2 = 0
  · have hs : ContDiffAt ℝ ∞
        (fun y : ℝ × Space3 ↦ 6 + 4 * ‖y.2‖ ^ 2 + k y.1) z :=
      (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ))).add
        (hk.contDiffAt.comp z contDiffAt_fst)
    apply hs.congr_of_eventuallyEq
    filter_upwards [space_small hx hε] with y hy
    by_cases h0 : y.2 = 0
    · simp [radialV, h0]
    · rw [radialV, ite_eq_right h0, hlocal _ _ (norm_pos_iff.mpr h0) hy]
  · have hnorm : ContDiffAt ℝ ∞ (fun y : ℝ × Space3 ↦ ‖y.2‖) z :=
      contDiffAt_snd.norm ℝ hx
    have hs := (hv z.1 _ (norm_pos_iff.mpr hx)).comp z (contDiffAt_fst.prodMk hnorm)
    apply hs.congr_of_eventuallyEq
    filter_upwards [space_near hx] with y hy
    simp [radialV, hy]

/-! The Laplacian is computed in the squared radial coordinate. -/

private theorem line_hasDeriv (x d : Space3) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)

private theorem sq_line_hasDeriv (x d : Space3) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • d‖ ^ 2) (2 * ⟪x, d⟫) 0 := by
  simpa [real_inner_self_eq_norm_sq, real_inner_comm d x, two_mul] using
    (line_hasDeriv x d).inner ℝ (line_hasDeriv x d)

private theorem sq_dir (x d : Space3) (w : ℝ → ℂ)
    (hw : DifferentiableAt ℝ w (‖x‖ ^ 2)) :
    fderiv ℝ (fun y : Space3 ↦ w (‖y‖ ^ 2)) x d =
      (2 * (⟪x, d⟫ : ℂ)) * deriv w (‖x‖ ^ 2) := by
  have hs : DifferentiableAt ℝ (fun y : Space3 ↦ ‖y‖ ^ 2) x :=
    (contDiffAt_id.norm_sq ℝ (n := 1)).differentiableAt (by simp)
  have h₁ := (hw.comp x hs).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (line_hasDeriv x d) (by simp)
  have h₂ := hw.hasDerivAt.scomp_of_eq (0 : ℝ) (sq_line_hasDeriv x d) (by simp)
  simpa [Complex.real_smul, Function.comp_def] using h₁.unique h₂

private theorem sq_hessian (x d : Space3) (w : ℝ → ℂ)
    (hw : ContDiffAt ℝ 2 w (‖x‖ ^ 2)) :
    iteratedFDeriv ℝ 2 (fun y : Space3 ↦ w (‖y‖ ^ 2)) x ![d, d] =
      2 * (‖d‖ : ℂ)^2 * deriv w (‖x‖ ^ 2) +
      4 * (⟪x, d⟫ : ℂ)^2 * deriv (deriv w) (‖x‖ ^ 2) := by
  let f : Space3 → ℂ := fun y ↦ w (‖y‖ ^ 2)
  have hf : ContDiffAt ℝ 2 f x :=
    hw.comp x (contDiffAt_id.norm_sq ℝ)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ := (hDf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (line_hasDeriv x d) (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) d)
  have hip := ((line_hasDeriv x d).inner ℝ (hasDerivAt_const (0 : ℝ) d)).ofReal_comp
  have hdw : DifferentiableAt ℝ (deriv w) (‖x‖ ^ 2) :=
    (hw.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := (hip.const_mul (2 : ℂ)).mul
    (hdw.hasDerivAt.scomp_of_eq (0 : ℝ) (sq_line_hasDeriv x d) (by simp))
  have hline : Tendsto (fun s : ℝ ↦ ‖x + s • d‖^2) (𝓝 0) (𝓝 (‖x‖^2)) := by
    simpa using (sq_line_hasDeriv x d).continuousAt.tendsto
  have he : (fun s : ℝ ↦ fderiv ℝ f (x + s • d) d) =ᶠ[𝓝 0]
       (fun s ↦ (2 * (⟪x + s • d, d⟫ : ℂ)) * deriv w (‖x + s • d‖ ^ 2)) := by
    filter_upwards [hline.eventually (hw.eventually (by simp))] with s hs
    exact sq_dir _ _ _ (hs.differentiableAt (by norm_num))
  have heq := h₁.unique (h₂.congr_of_eventuallyEq he)
  rw [iteratedFDeriv_two_apply]
  simp [Complex.real_smul] at heq
  change fderiv ℝ (fderiv ℝ f) x d d = _
  rw [heq]
  ring

/-- The trace of the Hessian uses dimension three in the first term. -/
private theorem sq_laplacian (x : Space3) (w : ℝ → ℂ)
    (hw : ContDiffAt ℝ 2 w (‖x‖ ^ 2)) :
    (Δ (fun y : Space3 ↦ w (‖y‖ ^ 2))) x =
      6 * deriv w (‖x‖ ^ 2) +
      4 * (‖x‖ : ℂ)^2 * deriv (deriv w) (‖x‖ ^ 2) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hs : ∑ i, (⟪x, e i⟫ : ℂ)^2 = (‖x‖ : ℂ)^2 := by
    have hr : ∑ i, ⟪x, e i⟫^2 = ‖x‖^2 := by
      simpa only [real_inner_comm (e _) x, ← sq, real_inner_self_eq_norm_sq] using
        e.sum_inner_mul_inner x x
    exact_mod_cast hr
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [sq_hessian x _ w hw, e.orthonormal.norm_eq_one, Complex.ofReal_one, one_pow,
    mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hs]
  ring

private theorem deriv_radius_mul (r : ℝ) (w : ℝ → ℂ) (hw : DifferentiableAt ℝ w (r^2)) :
    deriv (fun s : ℝ ↦ (s : ℂ) * w (s^2)) r =
      w (r^2) + 2 * (r : ℂ)^2 * deriv w (r^2) := by
  have hd := (hasDerivAt_id' r).ofReal_comp.mul
    (hw.hasDerivAt.scomp_of_eq r ((hasDerivAt_id' r).pow 2) rfl)
  refine hd.deriv.trans ?_
  simp [Complex.real_smul]
  ring

private theorem deriv2_radius_mul (r : ℝ) (w : ℝ → ℂ)
    (hw : ContDiffAt ℝ 2 w (r^2)) :
    deriv (deriv (fun s : ℝ ↦ (s : ℂ) * w (s^2))) r =
      (r : ℂ) * (6 * deriv w (r^2) +
        4 * (r : ℂ)^2 * deriv (deriv w) (r^2)) := by
  have he : deriv (fun s : ℝ ↦ (s : ℂ) * w (s^2)) =ᶠ[𝓝 r]
       (fun s ↦ w (s^2) + 2 * (s : ℂ)^2 * deriv w (s^2)) := by
    filter_upwards [(continuousAt_id.pow 2).eventually (hw.eventually (by simp))] with s hs
    exact deriv_radius_mul _ _ (hs.differentiableAt (by norm_num))
  have hdw : DifferentiableAt ℝ (deriv w) (r^2) :=
    (hw.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hr := (hasDerivAt_id' r).pow 2
  have h₁ := (hw.differentiableAt (by norm_num)).hasDerivAt.scomp_of_eq r hr rfl
  have h₂ := (((hasDerivAt_id' r).ofReal_comp.pow 2).const_mul (2 : ℂ)).mul
    (hdw.hasDerivAt.scomp_of_eq r hr rfl)
  have heq := ((h₁.add h₂).congr_of_eventuallyEq he).deriv
  rw [heq]
  simp [Complex.real_smul]
  ring

/-- The radial cancellation holds at every nonzero point, without an assumption
    on the extension at zero. -/
theorem radial_laplacian (u : ℝ × ℝ → ℂ) (h : ℝ → ℂ)
    (hu : ∀ t r : ℝ, 0 < r → ContDiffAt ℝ ∞ u (t, r))
    (t : ℝ) (x : Space3) (hx : x ≠ 0) :
    (Δ (fun y : Space3 ↦ radialU u h (t, y))) x =
        deriv (deriv (fun r ↦ u (t, r))) ‖x‖ / (‖x‖ : ℂ) := by
  let w : ℝ → ℂ := fun q ↦ u (t, Real.sqrt q) / (Real.sqrt q : ℂ)
  have hs : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) :=
    contDiffAt_id.sqrt (by simp [hx])
  have hu' : ContDiffAt ℝ 2 u (t, Real.sqrt (‖x‖ ^ 2)) := by
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact (hu t _ (norm_pos_iff.mpr hx)).of_le (by simp)
  have hw : ContDiffAt ℝ 2 w (‖x‖ ^ 2) := by
    have hn : (Real.sqrt (‖x‖ ^ 2) : ℂ) ≠ 0 := by
      simp [Real.sqrt_sq (norm_nonneg _), hx]
    have hz : ContDiffAt ℝ 2 (fun z ↦ (t, Real.sqrt z)) (‖x‖ ^ 2) :=
      contDiffAt_const.prodMk hs
    have hz' : ContDiffAt ℝ 2 (fun z ↦ (Real.sqrt z : ℂ)) (‖x‖ ^ 2) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ hs
    simp only [w, div_eq_mul_inv]
    exact (hu'.comp (‖x‖ ^ 2) hz).mul (hz'.inv hn)
  have he : (fun y ↦ radialU u h (t, y)) =ᶠ[𝓝 x] (fun y ↦ w (‖y‖ ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [w, radialU, hy, Real.sqrt_sq (norm_nonneg _)]
  have he₂ : (fun r ↦ u (t, r)) =ᶠ[𝓝 ‖x‖] (fun r : ℝ ↦ (r : ℂ) * w (r^2)) := by
    filter_upwards [lt_mem_nhds (norm_pos_iff.mpr hx)] with r hr
    have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [w, Real.sqrt_sq hr.le]
    field_simp
  have hl : (Δ (fun y ↦ radialU u h (t, y))) x =
      (Δ (fun y : Space3 ↦ w (‖y‖ ^ 2))) x := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [(he.iteratedFDeriv ℝ 2).eq_of_nhds]
  rw [hl, sq_laplacian x w hw, he₂.deriv.deriv_eq, deriv2_radius_mul _ w hw]
  have hne : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
  field_simp

private theorem time_deriv_continuous (U : ℝ × Space3 → ℂ)
    (hU : ContDiff ℝ ∞ U) (t : ℝ) :
    Continuous (fun x : Space3 ↦ deriv (fun s ↦ U (s, x)) t) := by
  have he : (fun x : Space3 ↦ deriv (fun s ↦ U (s, x)) t) =
      (fun x : Space3 ↦ fderiv ℝ U (t,x) (1,0)) := by
    funext x
    exact ((hU.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv
  rw [he]
  exact ((hU.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private theorem laplacian_continuous (f : Space3 → ℂ) (hf : ContDiff ℝ ∞ f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  simp only [iteratedFDeriv_two_apply]
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact ((hD.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const

/-- The radial lift satisfies the pointwise Schrödinger equation on all of
    three-space. Continuity extends the identity across the space origin. -/
theorem radial_pde
    (hu : ∀ t r : ℝ, 0 < r → ContDiffAt ℝ ∞ u (t, r))
    (hU : ContDiff ℝ ∞ (radialU u h)) (hV : ContDiff ℝ ∞ (radialV v k))
    (heq : ∀ t r : ℝ, 0 < r →
      Complex.I * deriv (fun s ↦ u (s, r)) t =
        -deriv (deriv (fun y ↦ u (t, y))) r + (v (t, r) : ℂ) * u (t, r))
    (t : ℝ) (x : Space3) :
    Complex.I * deriv (fun s ↦ radialU u h (s, x)) t =
      -(Δ (fun y ↦ radialU u h (t, y))) x + (radialV v k (t,x) : ℂ) * radialU u h (t,x) := by
  have hUt : ContDiff ℝ ∞ (fun y : Space3 ↦ radialU u h (t, y)) :=
    hU.comp (contDiff_const.prodMk contDiff_id)
  have hVt : Continuous (fun y : Space3 ↦ (radialV v k (t,y) : ℂ)) :=
    Complex.continuous_ofReal.comp (hV.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hleft : Continuous (fun y : Space3 ↦
      Complex.I * deriv (fun s ↦ radialU u h (s, y)) t) :=
    continuous_const.mul (time_deriv_continuous _ hU t)
  have hright : Continuous (fun y : Space3 ↦
      -(Δ (fun z ↦ radialU u h (t, z))) y + (radialV v k (t,y) : ℂ) * radialU u h (t,y)) :=
    (laplacian_continuous _ hUt).neg.add (hVt.mul hUt.continuous)
  suffices hEq : (fun y : Space3 ↦
      Complex.I * deriv (fun s ↦ radialU u h (s, y)) t) =
      (fun y : Space3 ↦ -(Δ (fun z ↦ radialU u h (t, z))) y +
        (radialV v k (t,y) : ℂ) * radialU u h (t,y)) from congrFun hEq x
  apply Continuous.ext_on (dense_compl_singleton (0 : Space3)) hleft hright
  intro y hy
  change y ≠ 0 at hy
  dsimp only
  rw [radial_laplacian u h hu t y hy]
  simp only [radialU, radialV, hy, ite_false, deriv_div_const]
  rw [← mul_div_assoc, heq t _ (norm_pos_iff.mpr hy)]
  ring

end PC623
end

-- Weak

/-!
# From the classical periodic solution to the normalized weak orbit

The polynomial envelope dominates the classical solution at all times.
On the exterior we bound the two directional derivatives needed for moving
the Laplacian to a Schwartz test. The proof never assumes the whole solution
is a Schwartz function. The last step normalizes using the initial L² norm.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology SchwartzMap Laplacian InnerProductSpace

namespace PC623
namespace WeakOrbit

/-! ## Uniform derivative bounds from periodicity and compact spatial support -/

theorem bound_on_cylinder {E : Type} [NormedAddCommGroup E]
    {f : ℝ × Space3 → E} (hf : Continuous f)
    (hp : ∀ t : ℝ, ∀ x : Space3, f (t + 2 * Real.pi, x) = f (t, x)) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (x : Space3), ‖x‖ ≤ R → ‖f (t,x)‖ ≤ B := by
  have hp0 : 0 < 2 * Real.pi := by positivity
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi) |>.prod
    (isCompact_closedBall (0 : Space3) R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t x hx => ?_⟩
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico hp0 t 0
  rw [zero_add] at hm
  have hper : Function.Periodic (fun a : ℝ => f (a,x)) (2 * Real.pi) := fun t => hp t x
  have he := hper.zsmul m (t - m • (2 * Real.pi))
  simp only [sub_add_cancel] at he
  rw [he]
  apply le_trans _ (le_max_left _ _)
  exact hb _ ⟨⟨hm.1, hm.2.le⟩, by simpa using hx⟩

set_option maxHeartbeats 300000 in
theorem admissible {V : ℝ × Space3 → ℝ} {R : ℝ} (hR : 0 < R)
    (hV : ContDiff ℝ ∞ V)
    (hperV : ∀ t : ℝ, ∀ x : Space3, V (t + 2 * Real.pi, x) = V (t,x))
    (hpos : ∀ t : ℝ, ∀ x : Space3, 0 ≤ V (t,x))
    (hVout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ → V (t,x) = 0) :
    IsAdmissiblePotential V := by
  have hs : UniqueDiffOn ℝ SpaceTimeHalf := by
    have h : SpaceTimeHalf = Ici (0 : ℝ) ×ˢ (univ : Set Space3) := by ext p; simp [SpaceTimeHalf]
    rw [h]
    exact (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have hcl : tsupport V ⊆ {p : ℝ × Space3 | ‖p.2‖ ≤ R} := by
    apply closure_minimal _ (isClosed_le continuous_snd.norm continuous_const)
    intro p hp
    exact le_of_not_gt fun h => hp (hVout p.1 p.2 h)
  refine ⟨hV.contDiffOn, fun t _ x => hpos t x, ?_, ?_⟩
  · intro k
    have he : (fun p => V (p + (2 * Real.pi, (0 : Space3)))) = V := by
      ext ⟨t,x⟩
      simpa using hperV t x
    have hper : ∀ t : ℝ, ∀ x : Space3,
        iteratedFDeriv ℝ k V (t + 2 * Real.pi, x) = iteratedFDeriv ℝ k V (t, x) := by
      intro t x
      have ha := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := V) k
        (2 * Real.pi, (0 : Space3)) (t,x)
      rw [he] at ha
      simpa using ha.symm
    obtain ⟨B, hB, hb⟩ := bound_on_cylinder (hV.continuous_iteratedFDeriv
      (m := k) (by simp)) hper R
    refine ⟨B, fun t ht x => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hV.of_le (by simp)).contDiffAt ht]
    by_cases hx : ‖x‖ ≤ R
    · exact hb t x hx
    · have hz : iteratedFDeriv ℝ k V (t,x) = 0 := by
        by_contra h
        have hh : (t,x) ∈ Function.support (iteratedFDeriv ℝ k V) := h
        have hg : Function.support (iteratedFDeriv ℝ k V) ⊆ tsupport V :=
          support_iteratedFDeriv_subset (𝕜 := ℝ) (f := V) k
        have htx : (t,x) ∈ tsupport V := hg hh
        have hdx : (t,x) ∈ {p : ℝ × Space3 | ‖p.2‖ ≤ R} := hcl htx
        exact hx hdx
      rw [hz, norm_zero]
      exact hB
  · refine ⟨R+1, by positivity, fun t _ => ?_⟩
    apply Set.Subset.trans _ (Metric.closedBall_subset_ball (by linarith : R < R+1))
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (hVout t x h)

/-! ## A time-uniform integrable envelope -/

def wt (x : Space3) : ℝ := ((1 + ‖x‖)^4)⁻¹

lemma wt_pos (x : Space3) : 0 < wt x := by unfold wt; positivity

lemma wt_le (x : Space3) : wt x ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp : 1 ≤ 1 + ‖x‖))

lemma wt_int : Integrable wt := by
  have h := integrable_one_add_norm (E := Space3) (μ := volume)
    (show (Module.finrank ℝ Space3 : ℝ) < (4 : ℕ) by norm_num [Space3])
  have hh : ∀ x : Space3, 0 ≤ 1 + ‖x‖ := fun x => by positivity
  unfold wt
  simpa only [Real.rpow_neg (hh _), Real.rpow_natCast] using h

lemma timeDeriv_cont {u : ℝ × Space3 → ℂ} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : ℝ × Space3 => deriv (fun r => u (r,p.2)) p.1) := by
  have hd : ∀ (t : ℝ) (x : Space3), deriv (fun r => u (r,x)) t =
      fderiv ℝ u (t,x) ((1 : ℝ), (0 : Space3)) := by
    intro t x
    have hz := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz).deriv
  simp_rw [hd]
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const

lemma timeDeriv_per {u : ℝ × Space3 → ℂ}
    (hp : ∀ t : ℝ, ∀ x : Space3, u (t + 2 * Real.pi, x) = u (t,x)) :
    ∀ t : ℝ, ∀ x : Space3, deriv (fun s => u (s,x)) (t + 2 * Real.pi) =
        deriv (fun s => u (s,x)) t := by
  intro t x
  rw [← deriv_comp_add_const (fun s => u (s,x)) (2 * Real.pi) t]
  simp only [hp]

lemma exterior_time (C : ℂ) (t : ℝ) (x : Space3) :
    HasDerivAt (fun s : ℝ => C * Complex.exp (Complex.I * s - ‖x‖) / ‖x‖)
      (Complex.I * (C * Complex.exp (Complex.I * t - ‖x‖) / ‖x‖)) t := by
  have hd := (((((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).sub_const
    (‖x‖ : ℂ)).cexp.const_mul C).div_const (‖x‖ : ℂ))
  convert hd using 1
  simp only [Complex.ofReal_one, mul_one]
  ring

lemma exterior_norm (C : ℂ) (t : ℝ) (x : Space3) :
    ‖C * Complex.exp (Complex.I * t - ‖x‖) / ‖x‖‖ = ‖C‖ * Real.exp (-‖x‖) / ‖x‖ := by
  simp [Complex.norm_exp]

lemma wt_bound {f : ℝ × Space3 → ℂ} {R : ℝ} {C : ℂ}
    (hf : Continuous f)
    (hp : ∀ t : ℝ, ∀ x : Space3, f (t + 2 * Real.pi, x) = f (t,x))
    (hout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ →
       ‖f (t,x)‖ = ‖C‖ * Real.exp (-‖x‖) / ‖x‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (x : Space3), ‖f (t,x)‖ ≤ B * wt x := by
  let g : ℝ × Space3 → ℝ := fun p => ‖f p‖ * (1 + ‖p.2‖)^4
  have hg : Continuous g := by unfold g; fun_prop
  have hgper : ∀ t : ℝ, ∀ x : Space3, g (t + 2 * Real.pi,x) = g (t,x) := by
    intro t x; simp [g, hp]
  obtain ⟨B,hB,hb⟩ := bound_on_cylinder hg hgper (max R 1)
  refine ⟨max B (‖C‖ * (24 * Real.exp 1)), le_trans hB (le_max_left _ _), fun t x => ?_⟩
  rw [wt, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hx : ‖x‖ ≤ max R 1
  · exact (le_trans (le_abs_self (g (t,x))) (hb t x hx)).trans (le_max_left _ _)
  · have hx1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hx)
    have hxR : R < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hx)
    have h4 := Real.pow_div_factorial_le_exp (1+‖x‖) (by positivity) 4
    rw [Real.exp_add] at h4
    norm_num at h4
    have hc : Real.exp (-‖x‖) * (1 + ‖x‖)^4 ≤ 24 * Real.exp 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [hout t x hxR]
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ (‖C‖ * Real.exp (-‖x‖)) * (1+‖x‖)^4 := by
        gcongr
        exact div_le_self (by positivity) hx1.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

/-! ## First and second directional derivatives on the exterior -/

def dirD (v : Space3) (f : Space3 → ℂ) : Space3 → ℂ :=
  fun x => fderiv ℝ f x v

lemma dirD_smooth {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (v : Space3) :
    ContDiff ℝ ∞ (dirD v f) := by
  exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

def cosine (v x : Space3) := ⟪x,v⟫_ℝ / ‖x‖

lemma norm_line (x v : Space3) (hx : 0 < ‖x‖) :
    HasDerivAt (fun s : ℝ => ‖x + s • v‖) (cosine v x) 0 := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hn := hd.norm_sq.sqrt (by simp [hx.ne'])
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hn
  convert hn using 1
  unfold cosine
  field_simp

lemma cosine_le (v x : Space3) (hx : 0 < ‖x‖) : ‖cosine v x‖ ≤ ‖v‖ := by
  rw [cosine,norm_div,Real.norm_of_nonneg hx.le,div_le_iff₀ hx,mul_comm]
  exact norm_inner_le_norm _ _

lemma cos_line (x v : Space3) (hx : 0 < ‖x‖) :
    HasDerivAt (fun s : ℝ => cosine v (x + s • v))
      ((‖v‖^2 - (cosine v x)^2) / ‖x‖) 0 := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hn := (hd.inner ℝ (hasDerivAt_const (0:ℝ) v)).div (norm_line x v hx) (by simp [hx.ne'])
  simp only [zero_smul, add_zero, inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at hn
  change HasDerivAt ((fun s : ℝ => ⟪x+s • v,v⟫_ℝ) / fun s : ℝ => ‖x+s • v‖) _ _
  convert hn using 1
  unfold cosine
  field_simp


lemma deriv_of_line {x v : Space3} {f : Space3 → ℂ} {z : ℂ} (hf : ContDiff ℝ ∞ f)
    (hd : HasDerivAt (fun s : ℝ => f (x + s • v)) z 0) : dirD v f x = z := by
  have hh : HasLineDerivAt ℝ f z x v := hd
  exact ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).unique hh

lemma radial_first {R : ℝ} {A : ℂ} {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hout : ∀ x : Space3, R < ‖x‖ → f x = A * Complex.exp (-(‖x‖ : ℂ)) / ‖x‖)
    (v x : Space3) (hx : 0 < ‖x‖) (hR : R < ‖x‖) :
    dirD v f x = -f x * (cosine v x : ℂ) * (1 + (‖x‖ : ℂ)⁻¹) := by
  have hd := (norm_line x v hx).ofReal_comp
  have hn := (hd.neg.cexp.const_mul A).div hd (by simp [hx.ne'])
  apply deriv_of_line hf
  have he : ∀ᶠ t : ℝ in 𝓝 0, R < ‖x + t • v‖ := by
    exact (isOpen_lt continuous_const (show Continuous (fun t : ℝ => ‖x + t • v‖) by
      fun_prop)).eventually_mem (by simpa using hR : (0 : ℝ) ∈ {t : ℝ | R < ‖x + t • v‖})
  have hdn := hn.congr_of_eventuallyEq (f₁ := fun s : ℝ => f (x+s • v))
    (he.mono fun t ht => hout _ ht)
  rw [hout x hR]
  convert hdn using 1
  simp only [Pi.neg_apply, zero_smul, add_zero]
  have hne : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  ring

lemma radial_second {R : ℝ} {A : ℂ} {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hout : ∀ x : Space3, R < ‖x‖ → f x = A * Complex.exp (-(‖x‖ : ℂ)) / ‖x‖)
    (v x : Space3) (hx : 0 < ‖x‖) (hR : R < ‖x‖) :
    dirD v (dirD v f) x =
      ((-(dirD v f x) * (cosine v x : ℂ) +
       -f x * (((‖v‖^2 - (cosine v x)^2) / ‖x‖ : ℝ) : ℂ)) * (1 + (‖x‖ : ℂ)⁻¹)
       + (-f x * (cosine v x : ℂ)) * (-(cosine v x : ℂ) / (‖x‖ : ℂ)^2)) := by
  apply deriv_of_line (dirD_smooth hf v)
  have he : ∀ᶠ t : ℝ in 𝓝 0, max 0 R < ‖x + t • v‖ := by
    exact (isOpen_lt continuous_const (show Continuous (fun t : ℝ => ‖x + t • v‖) by
      fun_prop)).eventually_mem (by simpa using max_lt hx hR :
        (0 : ℝ) ∈ {t : ℝ | max 0 R < ‖x + t • v‖})
  have hdf : HasDerivAt (fun s : ℝ => f (x+s • v)) (dirD v f x) 0 :=
    ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  have hn := (hdf.neg.mul (cos_line x v hx).ofReal_comp).mul
    (((norm_line x v hx).ofReal_comp.inv (by simp [hx.ne'])).const_add 1)
  have hdn := hn.congr_of_eventuallyEq (f₁ := fun s : ℝ => dirD v f (x+s • v))
    (he.mono fun t ht => radial_first hf hout v _ (max_lt_iff.mp ht).1 (max_lt_iff.mp ht).2)
  simpa only [Pi.neg_apply, Pi.mul_apply, Pi.inv_apply, zero_smul, add_zero] using hdn


lemma enlarge_bound {g : Space3 → ℂ} (hg : Continuous g) (R b : ℝ)
    (hout : ∀ x : Space3, R < ‖x‖ → ‖g x‖ ≤ b) : ∃ b, ∀ x, ‖g x‖ ≤ b := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max b B, fun x => ?_⟩
  rcases lt_or_ge R ‖x‖ with h | h
  · exact (hout x h).trans (le_max_left _ _)
  · exact (hB x (by simpa using h)).trans (le_max_right _ _)

lemma radial_bounded {R : ℝ} {A : ℂ} {f : Space3 → ℂ} {B : ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hout : ∀ x : Space3, R < ‖x‖ → f x = A * Complex.exp (-(‖x‖ : ℂ)) / ‖x‖)
    (hB : ∀ x, ‖f x‖ ≤ B) (v : Space3) (hv : ‖v‖ = 1) :
    (∃ b, ∀ x, ‖dirD v f x‖ ≤ b) ∧ (∃ b, ∀ x, ‖dirD v (dirD v f) x‖ ≤ b) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have both : ∀ x : Space3, max R 1 < ‖x‖ →
      ‖dirD v f x‖ ≤ B * 1 * 2 ∧ ‖dirD v (dirD v f) x‖ ≤ (B * 1 * 2 * 1 + B * 2) * 2 + B * 1 * 1 := by
    intro x hx
    obtain ⟨hR,h1⟩ := max_lt_iff.mp hx
    have hx0 : 0 < ‖x‖ := by linarith
    have hc : ‖cosine v x‖ ≤ 1 := (cosine_le v x hx0).trans hv.le
    have hcc : ‖(cosine v x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hc
    have hi : ‖1 + (‖x‖ : ℂ)⁻¹‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      linarith [inv_le_one_of_one_le₀ h1.le]
    have hfirst : ‖dirD v f x‖ ≤ B * 1 * 2 := by
      rw [radial_first hf hout _ _ hx0 hR, norm_mul, norm_mul, norm_neg]
      gcongr
      exact hB x
    refine ⟨hfirst, ?_⟩
    have hj : ‖(((‖v‖^2 - (cosine v x)^2) / ‖x‖ : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (norm_nonneg _)]
      refine (div_le_self (norm_nonneg _) h1.le).trans ((norm_sub_le _ _).trans ?_)
      rw [hv, one_pow, norm_one, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg _) hc (n := 2)]
    have hk : ‖-(cosine v x : ℂ) / (‖x‖ : ℂ)^2‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ h1.le)).trans hc
    rw [radial_second hf hout _ _ hx0 hR]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_neg]
    refine add_le_add (mul_le_mul (le_trans (norm_add_le _ _) ?_) hi
      (norm_nonneg _) (by positivity)) ?_
    · rw [norm_mul, norm_neg, norm_mul, norm_neg]
      gcongr
      exact hB x
    · gcongr
      exact hB x
  exact ⟨enlarge_bound (dirD_smooth hf v).continuous _ _ (fun x h => (both x h).1),
    enlarge_bound (dirD_smooth (dirD_smooth hf v) v).continuous _ _ (fun x h => (both x h).2)⟩

/-! ## Integration by parts against an arbitrary Schwartz function -/

open scoped LineDeriv

lemma int_pair (φ : 𝓢(Space3, ℂ)) {f : Space3 → ℂ}
    (hf : Continuous f) (hb : ∃ b, ∀ x, ‖f x‖ ≤ b) :
    Integrable (fun x => starRingEnd ℂ (φ x) * f x) := by
  obtain ⟨b,hb⟩ := hb
  have hi : Integrable (fun x => starRingEnd ℂ (φ x)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (φ.integrable (μ := volume))
  exact hi.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)

lemma int_dir (φ : 𝓢(Space3, ℂ)) {f : Space3 → ℂ} (v : Space3)
    (hf : ContDiff ℝ ∞ f) (hb : ∃ b, ∀ x, ‖f x‖ ≤ b)
    (hd : ∃ b, ∀ x, ‖dirD v f x‖ ≤ b) :
    (∫ x, starRingEnd ℂ (φ x) * dirD v f x) =
      -(∫ x, starRingEnd ℂ ((∂_{v} φ) x) * f x) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) (μ := volume) (f := (φ : Space3 → ℂ)) (g := f) (v := v)
    (int_pair (∂_{v} φ) hf.continuous hb)
    (int_pair φ (dirD_smooth hf v).continuous hd)
    (int_pair φ hf.continuous hb)
    (fun x _ => (φ.hasFDerivAt x).differentiableAt)
    (fun x _ => hf.differentiable (by simp) x)

lemma lap_dir {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (x v : Space3) :
    iteratedFDeriv ℝ 2 f x ![v,v] = dirD v (dirD v f) x := by
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  unfold dirD
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

set_option maxHeartbeats 500000 in
lemma int_lap (φ : 𝓢(Space3, ℂ)) {f : Space3 → ℂ} {R : ℝ} {A : ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hout : ∀ x : Space3, R < ‖x‖ → f x = A * Complex.exp (-(‖x‖ : ℂ)) / ‖x‖)
    (hb : ∃ b, ∀ x, ‖f x‖ ≤ b) :
    Integrable (fun x => starRingEnd ℂ (φ x) * (Δ f) x) ∧
    (∫ x, starRingEnd ℂ (φ x) * (Δ f) x) =
      ∫ x, starRingEnd ℂ ((Δ φ) x) * f x := by
  let e := stdOrthonormalBasis ℝ Space3
  obtain ⟨b,hb⟩ := hb
  have hb' : ∃ b, ∀ x, ‖f x‖ ≤ b := ⟨b,hb⟩
  have hd := fun i => radial_bounded hf hout hb (e i) (e.norm_eq_one i)
  let P := fun i (x : Space3) => starRingEnd ℂ (φ x) * dirD (e i) (dirD (e i) f) x
  let Q := fun i (x : Space3) => starRingEnd ℂ ((∂_{e i} (∂_{e i} φ)) x) * f x
  have hiP : ∀ i, Integrable (P i) := fun i =>
    int_pair φ (dirD_smooth (dirD_smooth hf _) _).continuous (hd i).2
  have hiQ : ∀ i, Integrable (Q i) := fun i =>
    int_pair _ hf.continuous hb'
  have hPQ : ∀ i, (∫ x, P i x) = ∫ x, Q i x := by
    intro i
    unfold P Q
    rw [int_dir φ _ (dirD_smooth hf (e i)) (hd i).1 (hd i).2,
      int_dir _ _ hf hb' (hd i).1, neg_neg]
  have he : (fun x => starRingEnd ℂ (φ x) * (Δ f) x) = fun x => ∑ i, P i x := by
    ext x
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e,
      Finset.mul_sum, lap_dir hf, P]
  have he' : (fun x => starRingEnd ℂ ((Δ φ) x) * f x) = fun x => ∑ i, Q i x := by
    ext x
    simp only [SchwartzMap.laplacian_eq_sum e, sum_apply, map_sum,
      Finset.sum_mul, Q]
  rw [he, he']
  refine ⟨integrable_finsetSum _ fun i _ => hiP i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hiP i, integral_finsetSum _ fun i _ => hiQ i]
  simp_rw [hPQ]

/-! ## Continuity and uniform spatial tightness in L² -/

lemma sq_dom {b : ℝ} {z : ℂ} {x : Space3} (hz : ‖z‖ ≤ b * wt x) :
    ‖z‖ ^ 2 ≤ b ^ 2 * wt x := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg z) hz 2) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [wt_le x, wt_pos x]) (sq_nonneg _)

lemma mem_sq {f : Space3 → ℂ} {b : ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ b * wt x) :
    Integrable (fun x => ‖f x‖ ^ 2) := by
  refine (wt_int.const_mul (b^2)).mono' (hf.norm.pow 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_dom (hb x)

lemma norm_sq_rep (ψ : WaveSpace3) :
    ‖ψ‖ ^ 2 = ∫ x : Space3, ‖ψ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  have hi := L2.inner_def (𝕜 := ℂ) ψ ψ
  simp only [inner_self_eq_norm_sq_to_K] at hi
  simpa only [Complex.ofReal_pow, Complex.coe_algebraMap] using hi

lemma continuous_rep {u : ℝ × Space3 → ℂ} {b : ℝ} (hu : Continuous u)
    (hb : ∀ t x, ‖u (t,x)‖ ≤ b * wt x) {ψ : ℝ → WaveSpace3}
    (hψ : ∀ t : ℝ, (ψ t : Space3 → ℂ) =ᵐ[volume] fun x => u (t,x)) :
    Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro t
  have h : Continuous (fun s : ℝ => ∫ x : Space3, ‖u (s,x) - u (t,x)‖ ^ 2) := by
    refine continuous_of_dominated (F := fun s x => ‖u (s,x) - u (t,x)‖ ^ 2)
      (bound := fun x => (b + b)^2 * wt x)
      (fun s => Continuous.aestronglyMeasurable (by fun_prop)) ?_
      (wt_int.const_mul _) (ae_of_all _ fun x => by fun_prop)
    intro s
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply sq_dom
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb s x) (hb t x))
  have hr : (fun s : ℝ => ‖ψ s - ψ t‖ ^ 2) =
      (fun s : ℝ => ∫ x : Space3, ‖u (s,x) - u (t,x)‖ ^ 2) := by
    funext s
    rw [norm_sq_rep]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ψ s) (ψ t), hψ s, hψ t] with x hx h1 h2
    simp only [hx, Pi.sub_apply, h1, h2]
  rw [← hr] at h
  have hc : Continuous (fun s => ‖ψ s - ψ t‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hc.tendsto t

lemma tight_rep {u : ℝ × Space3 → ℂ} {b : ℝ} (hu : Continuous u)
    (hb : ∀ t x, ‖u (t,x)‖ ≤ b * wt x) {ψ : ℝ → WaveSpace3}
    (hψ : ∀ t : ℝ, (ψ t : Space3 → ℂ) =ᵐ[volume] fun x => u (t,x)) :
    IsUniformlyTight ψ := by
  intro ε hε
  let g := fun x : Space3 => b^2 * wt x
  have hg : Integrable g := wt_int.const_mul _
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (sq_nonneg _) (wt_pos x).le
  let S := fun r : ℝ => {x : Space3 | r < ‖x‖}
  have hs : ∀ r, MeasurableSet (S r) := fun r =>
    measurableSet_lt measurable_const continuous_norm.measurable
  have ht : Tendsto (fun r => ∫ x : Space3, (S r).indicator g x) atTop (𝓝 0) := by
    rw [← integral_zero (α := Space3) (G := ℝ) (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun r => (S r).indicator g) g
      (Eventually.of_forall fun r => (hg.indicator (hs r)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun x => ?_) hg (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ S r
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hg0 x)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact hg0 _
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ‖x‖] with r hr
      exact (Set.indicator_of_notMem (show x ∉ S r from not_lt_of_ge hr) g).symm
  obtain ⟨L,hL,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  rw [integral_indicator (hs L)] at he
  refine ⟨L,hL, fun t _ => ?_⟩
  have hm : Integrable (fun x => ‖u (t,x)‖ ^ 2) := mem_sq (by fun_prop) (hb t)
  have heq : (∫ x in S L, ‖ψ t x‖ ^ 2) = ∫ x in S L, ‖u (t,x)‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hψ t)] with x hx
    rw [hx]
  exact heq.trans_lt ((setIntegral_mono_on hm.integrableOn hg.integrableOn (hs L)
    fun x _ => sq_dom (hb t x)).trans_lt he)

/-! ## Time differentiation and the weak Schrödinger equation -/

lemma inner_rep {f : Space3 → ℂ} {w : WaveSpace3}
    (hw : (w : Space3 → ℂ) =ᵐ[volume] f) (φ : 𝓢(Space3,ℂ)) :
    ⟪φ.toLp 2, w⟫_ℂ = ∫ x, starRingEnd ℂ (φ x) * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume, hw] with x hφ hx
  simp only [RCLike.inner_apply, hφ, hx, mul_comm]

lemma uniform_bounds {u : ℝ × Space3 → ℂ} {R : ℝ} {C : ℂ}
    (hu : ContDiff ℝ ∞ u)
    (hp : ∀ t : ℝ, ∀ x : Space3, u (t + 2 * Real.pi, x) = u (t,x))
    (hout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ →
       u (t,x) = C * Complex.exp (Complex.I * t - ‖x‖) / ‖x‖) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t x, ‖u (t,x)‖ ≤ B * wt x) ∧
      ∀ t x, ‖deriv (fun s => u (s,x)) t‖ ≤ B := by
  obtain ⟨b,hb,hb'⟩ := wt_bound (R := R) (C := C) hu.continuous hp
    (fun t x h => by rw [hout t x h, exterior_norm])
  obtain ⟨d,hd,hd'⟩ := wt_bound (R := R) (C := C) (timeDeriv_cont hu) (timeDeriv_per hp)
    (fun t x h => by
      have he := (exterior_time C t x).congr_of_eventuallyEq
        (f₁ := fun s => u (s,x)) (Eventually.of_forall fun s => hout s x h)
      rw [he.deriv, norm_mul, Complex.norm_I, one_mul, exterior_norm])
  exact ⟨max b d, le_trans hb (le_max_left _ _),
    fun t x => (hb' t x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_pos x).le),
    fun t x => (hd' t x).trans ((mul_le_of_le_one_right hd (wt_le x)).trans (le_max_right _ _))⟩

def dt (u : ℝ × Space3 → ℂ) (s : ℝ) (x : Space3) : ℂ :=
  deriv (fun r => u (r,x)) s

lemma pair_time {u : ℝ × Space3 → ℂ} {B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ∀ t x, ‖u (t,x)‖ ≤ B)
    (hd : ∀ t x, ‖dt u t x‖ ≤ B)
    (φ : 𝓢(Space3,ℂ)) (t : ℝ) :
    (∫ s in (0:ℝ)..t, ∫ x, starRingEnd ℂ (φ x) * dt u s x) =
      (∫ x, starRingEnd ℂ (φ x) * u (t,x)) -
      (∫ x, starRingEnd ℂ (φ x) * u (0,x)) := by
  let F := fun s x => starRingEnd ℂ (φ x) * u (s,x)
  let G := fun s x => starRingEnd ℂ (φ x) * dt u s x
  have hGc : Continuous (fun p : ℝ × Space3 => G p.1 p.2) := by
    exact ((Complex.conjCLE.continuous.comp (φ.continuous.comp continuous_snd))).mul
      (timeDeriv_cont hu)
  have hmeas : ∀ s, AEStronglyMeasurable (G s) volume := fun s =>
    (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbG : ∀ s x, ‖G s x‖ ≤ ‖φ x‖ * B := by
    intro s x
    unfold G
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hd s x) (norm_nonneg _)
  have hint : Integrable (fun x => ‖φ x‖ * B) := (φ.integrable.norm.mul_const B)
  have hGc' : Continuous (fun s => ∫ x, G s x) :=
    continuous_of_dominated hmeas (fun s => ae_of_all _ (hbG s)) hint
      (ae_of_all _ fun x => hGc.comp (continuous_id.prodMk continuous_const))
  have hFi : ∀ s, Integrable (F s) := fun s =>
    int_pair φ (hu.continuous.comp (continuous_const.prodMk continuous_id)) ⟨B,hb s⟩
  have hf : ∀ s, HasDerivAt (fun r => ∫ x, F r x) (∫ x, G s x) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      univ_mem (Eventually.of_forall fun r => (hFi r).aestronglyMeasurable) (hFi s)
      (hmeas s) (ae_of_all _ fun x r _ => hbG r x) hint ?_).2
    refine ae_of_all _ fun x r _ => ?_
    have hdx : Differentiable ℝ (fun a : ℝ => u (a,x)) :=
      (hu.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
    exact (hdx r).hasDerivAt.const_mul _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    (hGc'.intervalIntegrable _ _)


set_option maxHeartbeats 500000 in
lemma pair_space {u : ℝ × Space3 → ℂ} {V : ℝ × Space3 → ℝ}
    {R B : ℝ} {C : ℂ}
    (hu : ContDiff ℝ ∞ u) (hb : ∀ t x, ‖u (t,x)‖ ≤ B)
    (hd : ∀ t x, ‖dt u t x‖ ≤ B)
    (hout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ →
       u (t,x) = C * Complex.exp (Complex.I * t - ‖x‖) / ‖x‖)
    (hpde : ∀ t : ℝ, ∀ x : Space3, Complex.I * dt u t x =
      -(Δ (fun y : Space3 => u (t,y)) x) + (V (t,x) : ℂ) * u (t,x))
    (φ : 𝓢(Space3,ℂ)) (t : ℝ) :
    Complex.I * (∫ x, starRingEnd ℂ (φ x) * dt u t x) =
      (∫ x, starRingEnd ℂ ((-(Δ φ)) x) * u (t,x)) +
      ∫ x, (V (t,x) : ℂ) * starRingEnd ℂ (φ x) * u (t,x) := by
  let f := fun x : Space3 => u (t,x)
  have hf : ContDiff ℝ ∞ f := hu.comp (contDiff_const.prodMk contDiff_id)
  have hout' : ∀ x : Space3, R < ‖x‖ →
      f x = (C * Complex.exp (Complex.I * t)) * Complex.exp (-(‖x‖ : ℂ)) / ‖x‖ := by
    intro x hx
    unfold f
    rw [hout t x hx, sub_eq_add_neg, Complex.exp_add, mul_assoc]
  obtain ⟨hi,he⟩ := int_lap φ hf hout' ⟨B,hb t⟩
  have hc : Continuous (dt u t) :=
    (timeDeriv_cont hu).comp (continuous_const.prodMk continuous_id)
  have hdt := int_pair φ hc ⟨B,hd t⟩
  have hlin : (fun x => (V (t,x) : ℂ) * starRingEnd ℂ (φ x) * u (t,x)) =
      fun x => Complex.I * (starRingEnd ℂ (φ x) * dt u t x) +
        starRingEnd ℂ (φ x) * ((Δ f) x) := by
    funext x
    have h := hpde t x
    change Complex.I * dt u t x = -((Δ f) x) + _ at h
    rw [mul_left_comm Complex.I, h]
    ring
  have hneg : (fun x => starRingEnd ℂ ((-(Δ φ)) x) * u (t,x)) =
      fun x => -(starRingEnd ℂ ((Δ φ) x) * f x) := by
    funext x
    simp [f]
  rw [hlin, hneg, integral_add (hdt.const_mul Complex.I) hi,
    integral_neg, integral_const_mul, he]
  ring


lemma scaled_inner {u : ℝ × Space3 → ℂ} {c : ℂ} {ψ : ℝ → WaveSpace3}
    (hψ : ∀ t, (ψ t : Space3 → ℂ) =ᵐ[volume] fun x => c * u (t,x))
    (φ : 𝓢(Space3,ℂ)) (t : ℝ) :
    ⟪φ.toLp 2, ψ t⟫_ℂ = c * ∫ x, starRingEnd ℂ (φ x) * u (t,x) := by
  rw [inner_rep (hψ t) φ, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

set_option maxHeartbeats 500000 in
lemma evolution {u : ℝ × Space3 → ℂ} {V : ℝ × Space3 → ℝ}
    {R B : ℝ} {C c : ℂ} {ψ : ℝ → WaveSpace3}
    (hu : ContDiff ℝ ∞ u) (hb : ∀ t x, ‖u (t,x)‖ ≤ B)
    (hd : ∀ t x, ‖dt u t x‖ ≤ B)
    (hout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ →
       u (t,x) = C * Complex.exp (Complex.I * t - ‖x‖) / ‖x‖)
    (hpde : ∀ t : ℝ, ∀ x : Space3, Complex.I * dt u t x =
      -(Δ (fun y : Space3 => u (t,y)) x) + (V (t,x) : ℂ) * u (t,x))
    (hψ : ∀ t, (ψ t : Space3 → ℂ) =ᵐ[volume] fun x => c * u (t,x))
    (hcont : Continuous ψ) :
    IsSchrodingerEvolution V (ψ 0) ψ := by
  refine ⟨hcont.continuousOn, rfl, fun φ t _ => ?_⟩
  rw [scaled_inner hψ φ t, scaled_inner hψ φ 0, ← mul_sub,
      ← pair_time hu hb hd φ t, mul_left_comm,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [pair_space hu hb hd hout hpde φ s, mul_add, scaled_inner hψ]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hψ s] with x hx
  rw [hx]
  ring

end WeakOrbit

open WeakOrbit

set_option maxHeartbeats 600000 in
/-- A smooth, periodic, nonzero solution with an exponentially decaying exterior
gives an admissible potential and a normalized, uniformly tight weak orbit. -/
theorem orbit_of_periodic_solution (V : ℝ × Space3 → ℝ) (u : ℝ × Space3 → ℂ)
    (R : ℝ) (C : ℂ) (hR : 0 < R) (hV : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u)
    (hperV : ∀ t : ℝ, ∀ x : Space3, V (t + 2 * Real.pi, x) = V (t,x))
    (hperu : ∀ t : ℝ, ∀ x : Space3, u (t + 2 * Real.pi, x) = u (t,x))
    (hpos : ∀ t : ℝ, ∀ x : Space3, 0 ≤ V (t,x))
    (hVout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ → V (t,x) = 0)
    (huout : ∀ t : ℝ, ∀ x : Space3, R < ‖x‖ →
      u (t,x) = C * Complex.exp (Complex.I * t - ‖x‖) / ‖x‖)
    (hu0 : u (0,0) ≠ 0)
    (hpde : ∀ t : ℝ, ∀ x : Space3, Complex.I * deriv (fun s : ℝ => u (s,x)) t =
      -(Δ (fun y : Space3 => u (t,y)) x) + (V (t,x) : ℂ) * u (t,x)) :
    ExistsUniformlyTightOrbit := by
  obtain ⟨B,hB,hwt,hdt⟩ := uniform_bounds hu hperu huout
  have hbc : ∀ t x, ‖u (t,x)‖ ≤ B := fun t x =>
    (hwt t x).trans (mul_le_of_le_one_right hB (wt_le x))
  have huc : ∀ t : ℝ, Continuous (fun x : Space3 => u (t,x)) := by
    intro t
    exact hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hm : ∀ t : ℝ, MemLp (fun x => u (t,x)) 2 volume := fun t =>
    (memLp_two_iff_integrable_sq_norm (huc t).aestronglyMeasurable).mpr
      (mem_sq (huc t) (hwt t))
  let w : ℝ → WaveSpace3 := fun t => (hm t).toLp _
  have hw : ∀ t, (w t : Space3 → ℂ) =ᵐ[volume] fun x => u (t,x) :=
    fun t => (hm t).coeFn_toLp
  have hn : w 0 ≠ 0 := by
    intro h0
    have ha : (fun x : Space3 => u (0,x)) =ᵐ[volume] fun _ => (0 : ℂ) := by
      refine (hw 0).symm.trans ?_
      rw [h0]
      exact Lp.coeFn_zero _ _ _
    have he := ((huc 0).ae_eq_iff_eq volume continuous_const).mp ha
    exact hu0 (congrFun he 0)
  let c : ℂ := (‖w 0‖ : ℂ)⁻¹
  let ψ := fun t => c • w t
  have hψ : ∀ t, (ψ t : Space3 → ℂ) =ᵐ[volume] fun x => c * u (t,x) := by
    intro t
    filter_upwards [Lp.coeFn_smul c (w t), hw t] with x hx hu'
    simp only [ψ, hx, Pi.smul_apply, hu', smul_eq_mul]
  have hψn : ‖ψ 0‖ = 1 := by
    simp only [ψ, c, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  have hcc : Continuous (fun p => c * u p) := continuous_const.mul hu.continuous
  have hcb : ∀ t x, ‖c * u (t,x)‖ ≤ (‖c‖ * B) * wt x := by
    intro t x
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwt t x) (norm_nonneg _)
  have hcont := continuous_rep hcc hcb hψ
  exact ⟨V, ψ 0, ψ, admissible hR hV hperV hpos hVout, hψn,
    evolution hu hbc hdt huout hpde hψ hcont, tight_rep hcc hcb hψ⟩

end PC623
end

-- Lift

noncomputable section
open scoped ContDiff Real

namespace PC623

/-- The regular radial extension of a reduced wave has an admissible,
normalized and uniformly tight orbit in the sense of the challenge. -/
theorem orbit_of_oneD {u : ℝ × ℝ → ℂ} {v : ℝ × ℝ → ℝ}
    (h : OneD u v) : ExistsUniformlyTightOrbit := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * t)
  let g : ℝ → ℝ := fun _ => -1
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hfper (t : ℝ) : f (t + 2*π) = f t := by
    simp only [f, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_add, Complex.exp_add, mul_comm Complex.I (2*(π : ℂ)), Complex.exp_two_pi_mul_I,
      mul_one]
  have hu : ∀ t r : ℝ, 0 < r → ContDiffAt ℝ ∞ u (t,r) :=
    fun _ _ _ => h.smoothU.contDiffAt
  have hU := radialU_smooth hu hf zero_lt_one h.originU
  have hV : ContDiff ℝ ∞ (radialV v g) :=
    radialV_smooth h.smoothV contDiff_const zero_lt_one h.originV
  obtain ⟨R,C,hR,hut,hvt⟩ := h.tail
  have hR' : 0 < R := zero_lt_one.trans_le hR
  refine orbit_of_periodic_solution (radialV v g) (radialU u f) R C hR' hV hU
    ?_ ?_ ?_ ?_ ?_ ?_ (radial_pde hu hU hV h.pde)
  · intro t x
    simp only [radialV, g, h.perV]
  · intro t x
    simp only [radialU, hfper, h.perU]
  · intro t x
    by_cases hx : x = 0
    · norm_num [radialV, hx, g]
    · simpa [radialV, hx] using h.nonneg t _ (norm_pos_iff.mpr hx)
  · intro t x hx
    have hn := norm_pos_iff.mp (hR'.trans hx)
    simpa [radialV, hn] using hvt t _ hx
  · intro t x hx
    have hn := norm_pos_iff.mp (hR'.trans hx)
    simp only [radialU, hn, ite_false, hut t _ hx]
  · apply radialU_ne_zero
    exact Complex.exp_ne_zero _

end PC623
end

-- Resolution

noncomputable section
open scoped ContDiff Real

namespace PC623

def Shape.drive {C : ℝ} (A : Shape C) (N : ℝ) (hC : 1 ≤ C)
    (hN : 1000000*C ≤ N) : Drive N where
  X := A.X N
  J := A.J N
  K := A.K N
  L := A.L N
  w := A.w N
  E := A.E N
  S := A.S N
  Z := A.Z N
  smX := A.smX N
  smJ := A.smJ N
  smK := A.smK N
  smL := A.smL N
  smw := A.smw N
  smE := A.smE N
  smS := A.smS N
  Xy := A.Xy N (by linarith)
  Xt := A.Xt N
  Jy := A.Jy N (by linarith)
  Jt := A.Jt N
  Ky := A.Ky N (by linarith)
  wy := A.wy N (by linarith)
  Sy := A.Sy N (by linarith)
  St := A.St N
  jac := A.jac N hC hN
  curv := A.curv N hC hN
  rate := A.rate N hC hN
  core := A.core N (by linarith)
  far := A.far N (by linarith)
  per := A.per N

end PC623

theorem exists_uniformly_tight_orbit : ExistsUniformlyTightOrbit := by
  obtain ⟨C,hC,⟨A⟩⟩ := PC623.exists_shape
  let N := 1000000*C
  have hN : 1000 ≤ N := by dsimp [N]; linarith
  let D := A.drive N hC le_rfl
  obtain ⟨f,hf⟩ := PC623.exists_referenceProfile N (by linarith)
  obtain ⟨u,v,h⟩ := PC623.make_oneD D hf hN (D.pde hf)
  exact PC623.orbit_of_oneD h

end
