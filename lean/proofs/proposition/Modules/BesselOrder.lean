import BesselWeightBounds

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

noncomputable def kernel (k : ℕ) (u ν t : ℝ) : ℝ :=
  t ^ k * exp (-u * cosh t) * (if Even k then cosh (ν * t) else sinh (ν * t))

noncomputable def moment (k : ℕ) (u ν : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel k u ν t

theorem continuous_kernel (k : ℕ) (u ν : ℝ) : Continuous (kernel k u ν) := by
  by_cases hk : Even k
  · unfold kernel
    simp only [ite_eq_left hk]
    fun_prop
  · unfold kernel
    simp only [ite_eq_right hk]
    fun_prop

theorem hasDerivAt_kernel (k : ℕ) (u ν t : ℝ) :
    HasDerivAt (fun ν => kernel k u ν t) (kernel (k + 1) u ν t) ν := by
  have hlinear : HasDerivAt (fun v => v * t) t ν := by
    simpa using (hasDerivAt_id ν).mul_const t
  by_cases hk : Even k
  · have hnext : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp only [kernel, ite_eq_left hk, ite_eq_right hnext]
    convert ((hasDerivAt_cosh (ν * t)).comp ν hlinear).const_mul (t ^ k * exp (-u * cosh t))
      using 1
    · rfl
    · rw [pow_succ]
      ring
  · have hnext : Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp only [kernel, ite_eq_right hk, ite_eq_left hnext]
    convert ((hasDerivAt_sinh (ν * t)).comp ν hlinear).const_mul (t ^ k * exp (-u * cosh t))
      using 1
    · rfl
    · rw [pow_succ]
      ring

theorem norm_kernel_le (k : ℕ) {u ν a t : ℝ} (hu : 0 < u) (hν : |ν| ≤ a) (ht : 0 ≤ t) :
    ‖kernel k u ν t‖ ≤ 2 ^ (k + 1) * BesselIntegral.majorant k a u t := by
  have htcosh : t ≤ 2 * cosh t := by
    nlinarith [one_le_cosh t, BesselIntegral.cosh_ge_sq_quarter ht, sq_nonneg (t-2)]
  have htbound := pow_le_pow_left₀ ht htcosh k
  have hc : cosh (ν * t) ≤ 2 * cosh (a * t) := by
    calc
      _ ≤ exp |ν * t| := BesselIntegral.cosh_le_exp_abs _
      _ ≤ exp (a * t) := exp_le_exp.mpr (by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right hν ht)
      _ ≤ _ := by rw [cosh_eq]; linarith [exp_pos (-(a*t))]
  have hs : |(if Even k then cosh (ν * t) else sinh (ν * t))| ≤ 2 * cosh (a * t) := by
    split_ifs with hk
    · simpa [abs_of_pos (cosh_pos _)] using hc
    · exact (BesselIntegral.abs_sinh_le_cosh _).trans hc
  have heq : (2 * cosh t)^k * exp (-u * cosh t) * (2 * cosh (a*t)) =
      2^(k+1) * ‖BesselIntegral.kernel k a u t‖ := by
    simp only [BesselIntegral.kernel, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      abs_of_pos (cosh_pos _), abs_of_pos (exp_pos _), mul_pow, pow_succ]
    ring
  have hbound := BesselIntegral.norm_kernel_le_majorant k a hu le_rfl ht
  calc
    _ ≤ ((2 * cosh t)^k * exp (-u * cosh t)) * (2 * cosh (a*t)) := by
      rw [kernel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg ht,
        abs_of_pos (exp_pos _)]
      gcongr
    _ = _ := heq
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

theorem integrable_kernel (k : ℕ) {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    IntegrableOn (kernel k u ν) (Ioi 0) := by
  have h := ((BesselIntegral.integrable_majorant k |ν| hu).const_mul
    (2 ^ (k + 1))).integrableOn (s := Ioi (0 : ℝ))
  apply h.mono' (continuous_kernel k u ν).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact norm_kernel_le k hu le_rfl (mem_Ioi.mp ht).le

theorem hasDerivAt_moment (k : ℕ) {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    HasDerivAt (moment k u) (moment (k + 1) u ν) ν := by
  let a := |ν| + 1
  have hν : ν ∈ Ioo (-a) a := by dsimp [a]; exact abs_lt.mp (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := kernel k u)
    (F' := kernel (k + 1) u) (bound := fun t => 2 ^ (k + 1 + 1) *
      BesselIntegral.majorant (k + 1) a u t) (s := Ioo (-a) a) (Ioo_mem_nhds hν.1 hν.2)
    (Eventually.of_forall fun v => (continuous_kernel k u v).aestronglyMeasurable)
    (integrable_kernel k hu ν)
    (continuous_kernel (k + 1) u ν).aestronglyMeasurable ?_
    ((BesselIntegral.integrable_majorant (k + 1) a hu).const_mul _).integrableOn
    (Eventually.of_forall fun t v _ => hasDerivAt_kernel k u v t)).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact fun v hv => norm_kernel_le (k + 1) hu (abs_lt.mpr hv).le (mem_Ioi.mp ht).le

theorem moment_zero_eq (u ν : ℝ) : moment 0 u ν = BesselIntegral.moment 0 ν u := by
  simp [moment, BesselIntegral.moment, kernel, BesselIntegral.kernel]

theorem moment_zero_pos {u : ℝ} (hu : 0 < u) (ν : ℝ) : 0 < moment 0 u ν :=
  (moment_zero_eq u ν).symm ▸ BesselIntegral.moment_zero_pos ν hu

end BesselOrder
