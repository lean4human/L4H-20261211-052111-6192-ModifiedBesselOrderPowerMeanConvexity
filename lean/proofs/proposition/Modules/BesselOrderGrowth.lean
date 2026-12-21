import PowerMeanCriterion

open Real MeasureTheory Set Filter
open scoped Topology Nat

namespace BesselOrder

theorem log_moment_upper {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n) :
    ∃ C > 0, ∀ ν : ℝ, 0 < ν →
      log (moment 0 u ν) ≤ log (moment 0 (u / 2) 0) + C * ν ^ (1 + (n : ℝ)⁻¹) := by
  let A : ℝ := 4 * ((n + 1)! : ℝ) / u
  have hA : 0 < A := by dsimp [A]; positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨A ^ (n : ℝ)⁻¹, rpow_pos_of_pos hA _, ?_⟩
  intro ν hν
  let T : ℝ := (A * ν) ^ (n : ℝ)⁻¹
  have hT : 0 < T := rpow_pos_of_pos (mul_pos hA hν) _
  have hTpow : T ^ n = A * ν := by
    rw [← rpow_natCast]
    exact rpow_inv_rpow (mul_pos hA hν).le hn'
  have hintegrand (t : ℝ) (ht : 0 ≤ t) :
      kernel 0 u ν t ≤ exp (ν * T) * kernel 0 (u / 2) 0 t := by
    have hc : cosh (ν * t) ≤ exp (ν * t) := by
      simpa only [abs_of_nonneg (mul_nonneg hν.le ht)] using
        BesselIntegral.cosh_le_exp_abs (ν * t)
    have hbound : -u * cosh t + ν * t ≤ ν * T + (-(u / 2) * cosh t) := by
      by_cases hsmall : t ≤ T
      · have hu' : 0 ≤ (u / 2) * cosh t := by positivity
        linarith [mul_le_mul_of_nonneg_left hsmall hν.le]
      · have hTp := pow_le_pow_left₀ hT.le (le_of_not_ge hsmall) n
        rw [hTpow] at hTp
        have hp := mul_le_mul_of_nonneg_right hTp ht
        rw [← pow_succ] at hp
        have hf : 0 < ((n + 1)! : ℝ) := by positivity
        have hExp : exp t ≤ 2 * cosh t := by rw [cosh_eq]; linarith [exp_pos (-t)]
        have hpower := (div_le_iff₀ hf).mp ((Real.pow_div_factorial_le_exp t ht (n + 1)).trans hExp)
        have h : A * ν * t ≤ (2 * cosh t) * ((n + 1)! : ℝ) := hp.trans hpower
        dsimp [A] at h
        have hU := mul_le_mul_of_nonneg_right h hu.le
        have hcancel : 4 * ((n + 1)! : ℝ) / u * ν * t * u =
            4 * ((n + 1)! : ℝ) * (ν * t) := by field_simp
        rw [hcancel] at hU
        have hV : 4 * ((n + 1)! : ℝ) * (ν * t) ≤
            4 * ((n + 1)! : ℝ) * ((u / 2) * cosh t) := by linarith
        have hVs := le_of_mul_le_mul_left hV (show 0 < 4 * ((n + 1)! : ℝ) by positivity)
        have hνT := mul_pos hν hT
        linarith
    simp only [kernel, pow_zero, one_mul, ite_eq_left (by decide : Even (0 : ℕ)),
      zero_mul, cosh_zero, mul_one]
    calc
      _ ≤ exp (-u * cosh t) * exp (ν * t) := mul_le_mul_of_nonneg_left hc (exp_pos _).le
      _ = exp (-u * cosh t + ν * t) := (exp_add ..).symm
      _ ≤ exp (ν * T + (-(u / 2) * cosh t)) := exp_le_exp.mpr hbound
      _ = _ := exp_add ..
  have hu2 : 0 < u / 2 := by positivity
  have hi := integral_mono_ae (integrable_kernel 0 hu ν)
    ((integrable_kernel 0 hu2 0).const_mul (exp (ν * T))) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact hintegrand t (mem_Ioi.mp ht).le)
  rw [integral_const_mul] at hi
  change moment 0 u ν ≤ exp (ν * T) * moment 0 (u / 2) 0 at hi
  have hlog := log_le_log (moment_zero_pos hu ν) hi
  rw [log_mul (exp_pos _).ne' (moment_zero_pos hu2 0).ne', log_exp] at hlog
  have hEq : ν * T = A ^ (n : ℝ)⁻¹ * ν ^ (1 + (n : ℝ)⁻¹) := by
    unfold T
    rw [mul_rpow hA.le hν.le, rpow_add hν, rpow_one]
    ring
  linarith

theorem log_moment_lower_of_criterion {u d : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hcrit : ∀ ν > 0, 1 + d ≤ criterion u 0 ν) :
    ∃ C : ℝ, ∃ D > 0, ∀ ν ≥ 1, C + D * ν ^ (1 + d) ≤ log (moment 0 u ν) := by
  let m := logSlope u
  have hM1 : 0 < m 1 := logSlope_pos hu zero_lt_one
  have hdiff (ν : ℝ) (hν : 0 < ν) : d * m ν ≤ ν * logCurvature u ν := by
    have h := hcrit ν hν
    have hm := logSlope_pos hu hν
    simp only [criterion, zero_mul, add_zero] at h
    rw [← mul_div_assoc] at h
    have he : d ≤ ν * logCurvature u ν / m ν := by linarith
    exact (le_div_iff₀ hm).mp he
  let f : ℝ → ℝ := fun ν => m ν / ν ^ d
  have hF (ν : ℝ) (hν : 0 < ν) :
      HasDerivAt f ((ν * logCurvature u ν - d * m ν) / ν ^ (d + 1)) ν := by
    have hpow := hasDerivAt_rpow_const (p := d) (Or.inl hν.ne')
    have hf := (hasDerivAt_logSlope u hu ν).div hpow (rpow_pos_of_pos hν _).ne'
    convert hf using 1
    rw [rpow_add hν, rpow_one, rpow_sub_one hν.ne']
    field_simp
    ring
  have hmono : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun ν hν => (hF ν (zero_lt_one.trans_le hν)).continuousAt.continuousWithinAt
    · intro ν hν
      rw [interior_Ici] at hν
      exact (hF ν (zero_lt_one.trans hν)).differentiableAt.differentiableWithinAt
    · intro ν hν
      rw [interior_Ici] at hν
      have hp : 0 < ν := zero_lt_one.trans (mem_Ioi.mp hν)
      rw [(hF ν hp).deriv]
      exact div_nonneg (sub_nonneg.mpr (hdiff ν hp)) (rpow_pos_of_pos hp _).le
  have hml (ν : ℝ) (hν : 1 ≤ ν) : m 1 * ν ^ d ≤ m ν := by
    have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hν) hν
    unfold f at h
    rw [one_rpow, div_one] at h
    exact (le_div_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le hν) _)).mp h
  let D := m 1 / (1 + d)
  have hD : 0 < D := div_pos hM1 (by positivity)
  let g : ℝ → ℝ := fun ν => log (moment 0 u ν) - D * ν ^ (1 + d)
  have hG (ν : ℝ) (hν : 0 < ν) : HasDerivAt g (m ν - m 1 * ν ^ d) ν := by
    have hg := (hasDerivAt_log u hu ν).sub
      ((hasDerivAt_rpow_const (p := 1 + d) (Or.inl hν.ne')).const_mul D)
    convert hg using 1
    have he : 1 + d - 1 = d := by ring
    rw [he]
    unfold D
    field_simp
    rfl
  have hmonoG : MonotoneOn g (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun ν hν => (hG ν (zero_lt_one.trans_le hν)).continuousAt.continuousWithinAt
    · intro ν hν
      rw [interior_Ici] at hν
      exact (hG ν (zero_lt_one.trans hν)).differentiableAt.differentiableWithinAt
    · intro ν hν
      rw [interior_Ici] at hν
      rw [(hG ν (zero_lt_one.trans hν)).deriv]
      exact sub_nonneg.mpr (hml ν hν.le)
  refine ⟨g 1, D, hD, fun ν hν => ?_⟩
  have h := hmonoG (mem_Ici.mpr le_rfl) (mem_Ici.mpr hν) hν
  exact (le_sub_iff_add_le).mp h

end BesselOrder
