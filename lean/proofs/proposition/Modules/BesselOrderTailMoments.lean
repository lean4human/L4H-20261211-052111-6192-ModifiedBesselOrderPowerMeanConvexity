import BesselOrderConcavity

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

noncomputable def tailKernel (k : ℕ) (u ν t : ℝ) : ℝ := tailRatio u t * kernel k u ν t

noncomputable def tailOrderMoment (k : ℕ) (u ν : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), tailKernel k u ν t

theorem tailRatio_mul_weight (u t : ℝ) : tailRatio u t * weight u t = tailMoment u t := by
  exact div_mul_cancel₀ _ (weight_pos u t).ne'

theorem continuousOn_tailKernel (k : ℕ) {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    ContinuousOn (tailKernel k u ν) (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact (((hasDerivAt_tailMoment hu ht).continuousAt.div
    (hasDerivAt_weight u t).continuousAt (weight_pos u t).ne').mul
    (continuous_kernel k u ν).continuousAt)

theorem norm_tailKernel_le (k : ℕ) {u ν a t : ℝ} (hu : 0 < u) (ha : |ν| ≤ a) (ht : 0 ≤ t) :
    ‖tailKernel k u ν t‖ ≤ (u⁻¹ * 2 ^ (k + 1)) * BesselIntegral.majorant k a u t := by
  unfold tailKernel
  rw [norm_mul, Real.norm_eq_abs (tailRatio u t), abs_of_nonneg (tailRatio_nonneg ht), mul_assoc]
  exact mul_le_mul (tailRatio_le_inv hu ht) (norm_kernel_le k hu ha ht)
    (norm_nonneg _) (inv_nonneg.mpr hu.le)

theorem integrable_tailKernel (k : ℕ) {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    IntegrableOn (tailKernel k u ν) (Ioi 0) := by
  have hb := ((BesselIntegral.integrable_majorant k |ν| hu).const_mul
    (u⁻¹ * 2 ^ (k + 1))).integrableOn (s := Ioi (0 : ℝ))
  apply hb.mono'
  · exact (continuousOn_tailKernel k hu ν).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact norm_tailKernel_le k hu le_rfl (mem_Ioi.mp ht).le

theorem hasDerivAt_tailOrderMoment (k : ℕ) {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    HasDerivAt (tailOrderMoment k u) (tailOrderMoment (k + 1) u ν) ν := by
  let a := |ν| + 1
  have hν : ν ∈ Ioo (-a) a := by dsimp [a]; exact abs_lt.mp (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := tailKernel k u)
    (F' := tailKernel (k + 1) u) (bound := fun t => (u⁻¹ * 2 ^ (k + 1 + 1)) *
      BesselIntegral.majorant (k + 1) a u t) (s := Ioo (-a) a) (Ioo_mem_nhds hν.1 hν.2)
    (Eventually.of_forall fun v =>
      (continuousOn_tailKernel k hu v).aestronglyMeasurable measurableSet_Ioi)
    (integrable_tailKernel k hu ν)
    ((continuousOn_tailKernel (k + 1) hu ν).aestronglyMeasurable measurableSet_Ioi) ?_
    ((BesselIntegral.integrable_majorant (k + 1) a hu).const_mul _).integrableOn
    (Eventually.of_forall fun t v _ => (hasDerivAt_kernel k u v t).const_mul (tailRatio u t))).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact fun v hv => norm_tailKernel_le (k + 1) hu (abs_lt.mpr hv).le (mem_Ioi.mp ht).le

theorem tailKernel_zero (u ν t : ℝ) : tailKernel 0 u ν t = tailMoment u t * cosh (ν * t) := by
  rw [tailKernel, kernel]
  simp only [pow_zero, one_mul, ite_eq_left (by decide : Even (0 : ℕ))]
  change tailRatio u t * (weight u t * cosh (ν * t)) = _
  rw [← mul_assoc, tailRatio_mul_weight]

theorem moment_one_eq_tailOrderMoment {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    moment 1 u ν = ν * tailOrderMoment 0 u ν := by
  let g : ℝ → ℝ := fun t => sinh (ν * t)
  have hg (t : ℝ) : HasDerivAt g (cosh (ν * t) * ν) t := by
    simpa [g, Function.comp_def] using
      (hasDerivAt_sinh (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)
  have hi1 : IntegrableOn (tailMoment u * fun t => cosh (ν * t) * ν) (Ioi 0) := by
    change Integrable (fun t => tailMoment u t * (cosh (ν * t) * ν)) (volume.restrict (Ioi 0))
    simpa only [tailKernel_zero, mul_assoc] using (integrable_tailKernel 0 hu ν).mul_const ν
  have hi2 : IntegrableOn ((fun t => -t * weight u t) * g) (Ioi 0) := by
    convert (integrable_kernel 1 hu ν).neg using 1
    · funext t
      simp [Pi.mul_apply, Pi.neg_apply, kernel, g, weight]
  have hzero : Tendsto (tailMoment u * g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (continuousWithinAt_tailMoment_zero hu).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hh : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        (hg 0).continuousAt.continuousWithinAt
      simpa [g] using hh
    change Tendsto (fun t => tailMoment u t * g t) (𝓝[>] (0 : ℝ)) (𝓝 0)
    simpa using ht.mul hg0
  have hinf : Tendsto (tailMoment u * g) atTop (𝓝 0) := by
    have ht : Tendsto (fun t => u⁻¹ * BesselIntegral.majorant 0 ν u t) atTop (𝓝 0) := by
      simpa using (BesselIntegral.tendsto_majorant_zero 0 ν hu).const_mul u⁻¹
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (tailMoment_nonneg ht)]
    have hbound := BesselIntegral.norm_kernel_le_majorant 0 ν hu le_rfl ht
    have hnorm : weight u t * cosh (ν * t) ≤ BesselIntegral.majorant 0 ν u t := by
      simpa [weight, BesselIntegral.kernel, abs_of_pos (exp_pos _), abs_of_pos (cosh_pos _)] using hbound
    calc
      _ ≤ (weight u t / u) * cosh (ν * t) := mul_le_mul (tailMoment_le_weight hu ht)
        (BesselIntegral.abs_sinh_le_cosh _) (abs_nonneg _) (div_nonneg (weight_pos u t).le hu.le)
      _ = u⁻¹ * (weight u t * cosh (ν * t)) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (fun t ht => hasDerivAt_tailMoment hu ht) (fun t _ => hg t) hi1 hi2 hzero hinf
  simp only [sub_self, zero_sub, ← integral_neg] at h
  have hL : (fun t => tailMoment u t * (cosh (ν * t) * ν)) =
      fun t => ν * tailKernel 0 u ν t := by
    funext t
    rw [tailKernel_zero]
    ring
  have hR : (fun t => -(-t * weight u t * g t)) = kernel 1 u ν := by
    funext t
    simp [kernel, g, weight]
  change (∫ t in Ioi (0 : ℝ), tailMoment u t * (cosh (ν * t) * ν)) =
    ∫ t in Ioi (0 : ℝ), -(-t * weight u t * g t) at h
  rw [hL, hR, integral_const_mul] at h
  exact h.symm

theorem moment_two_eq_tailOrderMoment {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    moment 2 u ν = tailOrderMoment 0 u ν + ν * tailOrderMoment 1 u ν := by
  have hEq : moment 1 u = fun v => v * tailOrderMoment 0 u v :=
    funext (moment_one_eq_tailOrderMoment hu)
  have hd := hasDerivAt_moment 1 hu ν
  rw [hEq] at hd
  have h := hd.unique ((hasDerivAt_id ν).mul (hasDerivAt_tailOrderMoment 0 hu ν))
  simpa [id] using h

end BesselOrder
