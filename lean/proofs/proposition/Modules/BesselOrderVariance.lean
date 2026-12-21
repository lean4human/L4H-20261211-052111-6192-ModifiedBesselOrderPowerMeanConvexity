import BesselOrder

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

theorem integral_pos_of_pos_on_Ioi {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Ioi 0)) (hp : ∀ t : ℝ, 0 < t → 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hp t ht).le
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hfi]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f := fun t ht => (hp t ht).ne'
  have hmeasure := measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) hsub
  rw [Measure.restrict_apply measurableSet_Ioi, inter_self] at hmeasure
  have hinter : volume (Ioo (0 : ℝ) 1) ≤ volume (Ioi (0 : ℝ)) :=
    measure_mono Ioo_subset_Ioi_self
  exact (lt_of_lt_of_le (by simp) hinter).trans_le hmeasure

theorem moment_one_pos {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    0 < moment 1 u ν := by
  apply integral_pos_of_pos_on_Ioi (integrable_kernel 1 hu ν)
  intro t ht
  simpa [kernel] using mul_pos (mul_pos ht (exp_pos (-u * cosh t)))
    (sinh_pos_iff.mpr (mul_pos hν ht))

theorem moment_one_at_zero (u : ℝ) : moment 1 u 0 = 0 := by
  simp [moment, kernel]

noncomputable def logSlope (u ν : ℝ) : ℝ := moment 1 u ν / moment 0 u ν

noncomputable def logCurvature (u ν : ℝ) : ℝ := moment 2 u ν / moment 0 u ν - logSlope u ν ^ 2

theorem hasDerivAt_log (u : ℝ) (hu : 0 < u) (ν : ℝ) :
    HasDerivAt (fun v => log (moment 0 u v)) (logSlope u ν) ν := by
  exact (hasDerivAt_moment 0 hu ν).log (moment_zero_pos hu ν).ne'

theorem logSlope_pos {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) : 0 < logSlope u ν :=
  div_pos (moment_one_pos hu hν) (moment_zero_pos hu ν)

theorem hasDerivAt_logSlope (u : ℝ) (hu : 0 < u) (ν : ℝ) :
    HasDerivAt (logSlope u) (logCurvature u ν) ν := by
  have hp := (moment_zero_pos hu ν).ne'
  convert (hasDerivAt_moment 1 hu ν).div (hasDerivAt_moment 0 hu ν) hp using 1
  · rfl
  · unfold logCurvature logSlope
    field_simp

theorem logCurvature_pos {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    0 < logCurvature u ν := by
  let m := logSlope u ν
  let f : ℝ → ℝ := fun t =>
    kernel 2 u ν t - 2 * m * kernel 1 u ν t + m ^ 2 * kernel 0 u ν t
  have h2 := integrable_kernel 2 hu ν
  have h1 := (integrable_kernel 1 hu ν).const_mul (2 * m)
  have h0 := (integrable_kernel 0 hu ν).const_mul (m ^ 2)
  have hfi : IntegrableOn f (Ioi 0) := (h2.sub h1).add h0
  have hf : ∀ t : ℝ, 0 < t → 0 < f t := by
    intro t ht
    have heq : f t = exp (-u * cosh t) *
        ((t - m)^2 * exp (ν*t) + (t + m)^2 * exp (-(ν*t))) / 2 := by
      simp [f, kernel, cosh_eq, sinh_eq]
      ring
    rw [heq]
    have hn : ¬ (t - m = 0 ∧ t + m = 0) := by rintro ⟨h, h'⟩; linarith
    by_cases hm : t - m = 0
    · rw [hm, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, zero_add]
      have hp : t + m ≠ 0 := fun h => hn ⟨hm, h⟩
      exact div_pos (mul_pos (exp_pos _) (mul_pos (sq_pos_of_ne_zero hp) (exp_pos _)))
        (by norm_num)
    · exact div_pos (mul_pos (exp_pos _) (add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_ne_zero hm) (exp_pos _)) (by positivity))) (by norm_num)
  have hpositive := integral_pos_of_pos_on_Ioi hfi hf
  have hsplit := integral_add (h2.sub h1) h0
  simp only [Pi.sub_apply] at hsplit
  rw [integral_sub h2 h1, integral_const_mul, integral_const_mul] at hsplit
  change (∫ t in Ioi (0 : ℝ), f t) =
    moment 2 u ν - 2*m*moment 1 u ν + m^2*moment 0 u ν at hsplit
  rw [hsplit] at hpositive
  have hK := moment_zero_pos hu ν
  have hscale : m * moment 0 u ν = moment 1 u ν := div_mul_cancel₀ _ hK.ne'
  have heq : moment 2 u ν - 2*m*moment 1 u ν + m^2*moment 0 u ν =
      logCurvature u ν * moment 0 u ν := by
    unfold logCurvature
    change _ = (moment 2 u ν / moment 0 u ν - m^2) * moment 0 u ν
    rw [sub_mul, div_mul_cancel₀ _ hK.ne', ← hscale]
    ring
  rw [heq] at hpositive
  exact pos_of_mul_pos_left hpositive hK.le

theorem strictMono_logSlope {u : ℝ} (hu : 0 < u) : StrictMono (logSlope u) := by
  apply strictMono_of_deriv_pos
  intro ν
  rw [(hasDerivAt_logSlope u hu ν).deriv]
  exact logCurvature_pos hu ν

end BesselOrder
