import BesselOrderTailMoments

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

noncomputable def hyperbolicRatio (t : ℝ) : ℝ := sinh t / cosh t

theorem hyperbolicRatio_pos {t : ℝ} (ht : 0 < t) : 0 < hyperbolicRatio t :=
  div_pos (sinh_pos_iff.mpr ht) (cosh_pos t)

theorem hasDerivAt_hyperbolicRatio (t : ℝ) :
    HasDerivAt hyperbolicRatio (1 / cosh t ^ 2) t := by
  convert (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne' using 1
  · rfl
  · rw [← pow_two (cosh t), ← pow_two (sinh t), cosh_sq_sub_sinh_sq]

theorem strictMono_hyperbolicRatio : StrictMono hyperbolicRatio := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_hyperbolicRatio t).deriv]
  positivity

noncomputable def tilt (ν t : ℝ) : ℝ := t * hyperbolicRatio (ν * t)

theorem tilt_mono {ν : ℝ} (hν : 0 < ν) : MonotoneOn (tilt ν) (Ioi 0) := by
  intro x hx y hy hxy
  apply mul_le_mul hxy
    (strictMono_hyperbolicRatio.monotone (mul_le_mul_of_nonneg_left hxy hν.le))
    (hyperbolicRatio_pos (mul_pos hν hx)).le (mem_Ioi.mp hy).le

theorem exists_tilt_eq {ν m : ℝ} (hν : 0 < ν) (hm : 0 < m) :
    ∃ c > 0, tilt ν c = m := by
  let c := max 1 ((m + 1) / hyperbolicRatio ν)
  have hτ := hyperbolicRatio_pos hν
  have hc : 1 ≤ c := le_max_left _ _
  have hbig : m < c * hyperbolicRatio ν := by
    have hh := (div_le_iff₀ hτ).mp (le_max_right (1 : ℝ) ((m + 1) / hyperbolicRatio ν))
    linarith
  have hm' : m ≤ tilt ν c := hbig.le.trans (mul_le_mul_of_nonneg_left
    (strictMono_hyperbolicRatio.monotone (by nlinarith [mul_nonneg hν.le (sub_nonneg.mpr hc)]))
    (zero_le_one.trans hc))
  have hzero : tilt ν 0 = 0 := by simp [tilt]
  have hcont : Continuous (tilt ν) := by
    unfold tilt hyperbolicRatio
    exact continuous_id.mul (((continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (continuous_cosh.comp (continuous_const.mul continuous_id))) (fun t => (cosh_pos _).ne'))
  have hmem : m ∈ Icc (tilt ν 0) (tilt ν c) := ⟨by rw [hzero]; exact hm.le, hm'⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one.trans hc) hcont.continuousOn hmem
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  intro h
  rw [← h, hzero] at he
  exact hm.ne' he.symm

theorem kernel_one_factor (u ν t : ℝ) : kernel 1 u ν t = tilt ν t * kernel 0 u ν t := by
  simp [kernel, tilt, hyperbolicRatio]
  field_simp [(cosh_pos (ν * t)).ne']

theorem tailOrderMoment_covariance_nonpos {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    tailOrderMoment 1 u ν ≤ logSlope u ν * tailOrderMoment 0 u ν := by
  let m := logSlope u ν
  obtain ⟨c, hc, hc'⟩ := exists_tilt_eq hν (logSlope_pos hu hν)
  let C := tailRatio u c
  change tilt ν c = m at hc'
  let f : ℝ → ℝ := fun t =>
    tailKernel 1 u ν t - m * tailKernel 0 u ν t - C * kernel 1 u ν t +
      (C * m) * kernel 0 u ν t
  have pointwise (t : ℝ) (ht : 0 < t) : f t ≤ 0 := by
    have heq : f t = (tailRatio u t - C) * (tilt ν t - m) * kernel 0 u ν t := by
      simp only [f, tailKernel, kernel_one_factor]
      ring
    have hk : 0 ≤ kernel 0 u ν t := by
      simp [kernel, (mul_pos (exp_pos _) (cosh_pos _)).le]
    rw [heq]
    apply mul_nonpos_of_nonpos_of_nonneg _ hk
    by_cases htc : t ≤ c
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (antitoneOn_tailRatio hu ht hc htc))
        (sub_nonpos.mpr ((tilt_mono hν ht hc htc).trans_eq hc'))
    · have hct := le_of_not_ge htc
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (antitoneOn_tailRatio hu hc ht hct))
        (sub_nonneg.mpr (hc'.ge.trans (tilt_mono hν hc ht hct)))
  have hi : (∫ t in Ioi (0 : ℝ), f t) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact pointwise t ht
  have hT1 := integrable_tailKernel 1 hu ν
  have hT0 := (integrable_tailKernel 0 hu ν).const_mul m
  have hK1 := (integrable_kernel 1 hu ν).const_mul C
  have hK0 := (integrable_kernel 0 hu ν).const_mul (C * m)
  have hsplit := integral_add ((hT1.sub hT0).sub hK1) hK0
  have hsub := integral_sub (hT1.sub hT0) hK1
  simp only [Pi.sub_apply] at hsplit hsub
  rw [hsub, integral_sub hT1 hT0,
    integral_const_mul, integral_const_mul, integral_const_mul] at hsplit
  change (∫ t in Ioi (0 : ℝ), f t) =
    tailOrderMoment 1 u ν - m * tailOrderMoment 0 u ν -
      C * moment 1 u ν + (C * m) * moment 0 u ν at hsplit
  rw [hsplit] at hi
  have hscale : m * moment 0 u ν = moment 1 u ν :=
    div_mul_cancel₀ _ (moment_zero_pos hu ν).ne'
  linarith only [hi, congrArg (fun x : ℝ => C * x) hscale]

theorem order_mul_logCurvature_le_logSlope {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    ν * logCurvature u ν ≤ logSlope u ν := by
  have hK := moment_zero_pos hu ν
  have h1 := moment_one_eq_tailOrderMoment hu ν
  have h2 := moment_two_eq_tailOrderMoment hu ν
  have hscale : logSlope u ν * moment 0 u ν = moment 1 u ν :=
    div_mul_cancel₀ _ hK.ne'
  have heq : (ν * logCurvature u ν - logSlope u ν) * moment 0 u ν =
      ν ^ 2 * (tailOrderMoment 1 u ν - logSlope u ν * tailOrderMoment 0 u ν) := by
    unfold logCurvature
    rw [sub_mul, mul_assoc ν, sub_mul, div_mul_cancel₀ _ hK.ne', pow_two,
      mul_assoc (logSlope u ν), hscale, h1, h2]
    ring
  have hnonpos : (ν * logCurvature u ν - logSlope u ν) * moment 0 u ν ≤ 0 := by
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ν)
      (sub_nonpos.mpr (tailOrderMoment_covariance_nonpos hu hν))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hnonpos hK)

end BesselOrder
