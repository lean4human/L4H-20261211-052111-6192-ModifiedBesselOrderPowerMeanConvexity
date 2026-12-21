import BesselIntegral

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

theorem moment_zero_pos (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < moment 0 ν u := by
  have hpos (t : ℝ) : 0 < kernel 0 ν u t := by
    simpa [kernel] using mul_pos (exp_pos (-u * cosh t)) (cosh_pos (ν * t))
  rw [moment, integral_pos_iff_support_of_nonneg (fun t => (hpos t).le)
    (integrable_kernel 0 ν hu)]
  have hs : Function.support (kernel 0 ν u) = Set.univ := by
    ext t
    simp [(hpos t).ne']
  rw [hs, Measure.restrict_apply_univ]
  have hinterval : volume (Ioo (0 : ℝ) 1) ≤ volume (Ioi (0 : ℝ)) :=
    measure_mono (fun _ ht => ht.1)
  exact lt_of_lt_of_le (by simp) hinterval

theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_le, sinh_eq, cosh_eq]
  constructor <;> linarith [exp_pos x, exp_pos (-x)]

theorem tendsto_majorant_zero (k : ℕ) (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (majorant k ν u) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => (u / 8) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < u / 8)
  have ht : Tendsto (fun t : ℝ => (u / 8) * t ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h0 : 0 ≤ t := by linarith
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) h0])
      (by positivity)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
    (exp (2 * ((k : ℝ) + |ν|) ^ 2 / u))
  unfold majorant
  simpa [Function.comp_def, ← neg_mul] using he

end BesselIntegral
