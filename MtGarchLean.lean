import Mathlib

open MeasureTheory Set Filter Topology Real ProbabilityTheory

namespace MtGarchLean

/-- Standard normal density, mathlib's `gaussianPDFReal 0 1`. -/
noncomputable def phi : ℝ → ℝ := gaussianPDFReal 0 1

/-- Standard normal cdf, `Φ a = ∫ t in Iic a, φ t`. -/
noncomputable def Phi (a : ℝ) : ℝ := ∫ t in Iic a, phi t

/-- Closed form `φ x = (√(2π))⁻¹ * exp (-(1/2) * x^2)`. -/
lemma phi_eq (x : ℝ) : phi x = (√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2) := by
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

/-- Step 1 of the plan: `φ' x = -x * φ x`. -/
lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h : phi = fun x => (√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2) := funext phi_eq
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ 2) (-(1 / 2) * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ)))
  have h2 := (h1.exp).const_mul ((√(2 * π))⁻¹)
  convert h2 using 1
  beta_reduce
  ring

/-- `φ` is integrable on ℝ. -/
lemma integrable_phi : Integrable phi := integrable_gaussianPDFReal 0 1

/-- `x * φ x` is integrable on ℝ. -/
lemma integrable_x_mul_phi : Integrable (fun x => x * phi x) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [phi_eq]
  ring

/-- `x^2 * φ x` is integrable on ℝ. -/
lemma integrable_x_sq_mul_phi : Integrable (fun x => x ^ 2 * phi x) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2)
    (by norm_num)).const_mul (√(2 * π))⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [phi_eq, Real.rpow_two]
  ring

/-- `x * φ x → 0` as `x → ∞`. -/
lemma tendsto_x_mul_phi : Tendsto (fun x => x * phi x) atTop (𝓝 0) := by
  have hlo := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num) 1
  have h0 : Tendsto (fun x : ℝ => rexp (-(1 / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h := (hlo.trans_tendsto h0).const_mul (√(2 * π))⁻¹
  refine (by simpa using h : Tendsto (fun x : ℝ => (√(2 * π))⁻¹ * (x ^ (1 : ℝ) *
    rexp (-(1 / 2) * x ^ 2))) atTop (𝓝 0)).congr fun x => ?_
  simp only [phi_eq, Real.rpow_one]
  ring

/-- Tail integral: `∫ x in Ioi a, φ x = 1 - Φ a`. -/
lemma integral_Ioi_phi (a : ℝ) : ∫ x in Ioi a, phi x = 1 - Phi a := by
  have h := integral_add_compl (measurableSet_Iic (a := a)) integrable_phi
  rw [compl_Iic] at h
  have h1 : ∫ x, phi x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [h1] at h
  unfold Phi
  linarith

/-- Main theorem: `∫ x in Ioi a, x^2 * φ x = a * φ a + (1 - Φ a)`. -/
theorem integral_Ioi_sq_mul_phi (a : ℝ) :
    ∫ x in Ioi a, x ^ 2 * phi x = a * phi a + (1 - Phi a) := by
  have hu : ∀ x ∈ Ioi a, HasDerivAt (fun x : ℝ => x) 1 x := fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ Ioi a, HasDerivAt (-phi) (x * phi x) x := fun x _ => by
    simpa using (hasDerivAt_phi x).neg
  have huv' : IntegrableOn ((fun x : ℝ => x) * fun x => x * phi x) (Ioi a) := by
    refine integrable_x_sq_mul_phi.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hu'v : IntegrableOn ((fun _ : ℝ => (1 : ℝ)) * -phi) (Ioi a) := by
    refine integrable_phi.neg.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp
  have h0 : Tendsto ((fun x : ℝ => x) * -phi) (𝓝[>] a) (𝓝 (-(a * phi a))) := by
    have hc : Continuous fun x : ℝ => -(x * phi x) :=
      (continuous_id.mul (continuous_iff_continuousAt.2 fun x => (hasDerivAt_phi x).continuousAt)).neg
    have he : ((fun x : ℝ => x) * -phi) = fun x => -(x * phi x) := by ext x; simp
    rw [he]
    exact (hc.tendsto a).mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun x : ℝ => x) * -phi) atTop (𝓝 0) := by
    have he : ((fun x : ℝ => x) * -phi) = fun x => -(x * phi x) := by ext x; simp
    rw [he]
    simpa using tendsto_x_mul_phi.neg
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 hinf
  simp only [one_mul] at this
  have e : ∫ x in Ioi a, x ^ 2 * phi x = ∫ x in Ioi a, x * (x * phi x) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [Pi.neg_apply, integral_neg] at this
  rw [e, this, integral_Ioi_phi]
  ring

end MtGarchLean
