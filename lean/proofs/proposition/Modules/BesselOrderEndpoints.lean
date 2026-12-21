import BesselOrderVariance

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

noncomputable def criterion (u q ν : ℝ) : ℝ :=
  1 + ν * (logCurvature u ν / logSlope u ν + q * logSlope u ν)

theorem continuous_logCurvature {u : ℝ} (hu : 0 < u) : Continuous (logCurvature u) := by
  rw [continuous_iff_continuousAt]
  intro ν
  have h0 := (hasDerivAt_moment 0 hu ν).continuousAt
  have h2 := (hasDerivAt_moment 2 hu ν).continuousAt
  exact (h2.div h0 (moment_zero_pos hu ν).ne').sub
    ((hasDerivAt_logSlope u hu ν).continuousAt.pow 2)

theorem tendsto_logSlope_div_order {u : ℝ} (hu : 0 < u) :
    Tendsto (fun ν => logSlope u ν / ν) (𝓝[>] 0) (𝓝 (logCurvature u 0)) := by
  have h := (hasDerivAt_logSlope u hu 0).tendsto_slope_zero_right
  have hz : logSlope u 0 = 0 := by simp [logSlope, moment_one_at_zero]
  simpa [hz, div_eq_mul_inv, mul_comm] using h

theorem tendsto_criterion_zero {u : ℝ} (hu : 0 < u) (q : ℝ) :
    Tendsto (criterion u q) (𝓝[>] 0) (𝓝 2) := by
  have hν : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := continuousAt_id.continuousWithinAt
  have hK : Tendsto (logCurvature u) (𝓝[>] 0) (𝓝 (logCurvature u 0)) :=
    (continuous_logCurvature hu).continuousAt.continuousWithinAt
  have hm : Tendsto (logSlope u) (𝓝[>] 0) (𝓝 (logSlope u 0)) :=
    (hasDerivAt_logSlope u hu 0).continuousAt.continuousWithinAt
  have hdiv := hK.div (tendsto_logSlope_div_order hu) (logCurvature_pos hu 0).ne'
  have hmain := (hdiv.add (hν.mul (hm.const_mul q))).const_add 1
  have hlimit : (1 : ℝ) + (logCurvature u 0 / logCurvature u 0 + 0 * (q * logSlope u 0)) = 2 := by
    rw [div_self (logCurvature_pos hu 0).ne', zero_mul, add_zero]
    norm_num
  rw [hlimit] at hmain
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hν0 := mem_Ioi.mp hν
  have hm0 := logSlope_pos hu hν0
  change 1 + (logCurvature u ν / (logSlope u ν / ν) +
    ν * (q * logSlope u ν)) = criterion u q ν
  simp only [criterion]
  field_simp

theorem tendsto_order_mul_logSlope {u : ℝ} (hu : 0 < u) :
    Tendsto (fun ν => ν * logSlope u ν) atTop atTop := by
  have hm := logSlope_pos hu zero_lt_one
  have hlin : Tendsto (fun ν : ℝ => ν * logSlope u 1) atTop atTop := by
    simpa [mul_comm] using tendsto_id.const_mul_atTop hm
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ν hν
  exact mul_le_mul_of_nonneg_left ((strictMono_logSlope hu).monotone hν)
    (zero_le_one.trans hν)

end BesselOrder
