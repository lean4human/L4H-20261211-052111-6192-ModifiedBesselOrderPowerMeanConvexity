import BesselOrderEndpoints

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

noncomputable def weight (u t : ℝ) : ℝ := exp (-u * cosh t)

theorem weight_pos (u t : ℝ) : 0 < weight u t := exp_pos _

theorem hasDerivAt_weight (u t : ℝ) :
    HasDerivAt (weight u) (-u * sinh t * weight u t) t := by
  convert ((hasDerivAt_cosh t).const_mul (-u)).exp using 1
  · rfl
  · unfold weight
    ring

theorem tendsto_weight_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (weight u) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (BesselIntegral.tendsto_majorant_zero 0 0 hu)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [weight, BesselIntegral.kernel] using
    BesselIntegral.norm_kernel_le_majorant 0 0 hu le_rfl ht

theorem integral_sinh_weight_tail {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    (∫ s in Ioi t, u * sinh s * weight u s) = weight u t := by
  have hd (s : ℝ) : HasDerivAt (fun v => -weight u v) (u * sinh s * weight u s) s := by
    convert (hasDerivAt_weight u s).neg using 1
    ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := t)
    (fun s _ => hd s) (fun s hs => by
      have hs0 : 0 < s := ht.trans_lt hs
      exact (mul_pos (mul_pos hu (sinh_pos_iff.2 hs0)) (weight_pos u s)).le)
    (by simpa using (tendsto_weight_zero hu).neg)
  simpa using h

noncomputable def tailMoment (u t : ℝ) : ℝ := ∫ s in Ioi t, s * weight u s

theorem integrable_t_weight {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => s * weight u s) (Ioi 0) := by
  have hb := ((BesselIntegral.integrable_majorant 1 0 hu).const_mul (2 : ℝ)).integrableOn
    (s := Ioi (0 : ℝ))
  apply hb.mono'
  · have hc : Continuous (fun s : ℝ => s * weight u s) := by unfold weight; fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    have hsbound : s ≤ 2 * cosh s := by
      nlinarith [one_le_cosh s, BesselIntegral.cosh_ge_sq_quarter hs0, sq_nonneg (s-2)]
    calc
      _ = s * weight u s := norm_of_nonneg (mul_nonneg hs0 (weight_pos u s).le)
      _ ≤ (2 * cosh s) * weight u s := mul_le_mul_of_nonneg_right hsbound (weight_pos u s).le
      _ = 2 * ‖BesselIntegral.kernel 1 0 u s‖ := by
        simp [weight, BesselIntegral.kernel, abs_of_pos (cosh_pos _), abs_of_pos (exp_pos _)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (BesselIntegral.norm_kernel_le_majorant 1 0 hu le_rfl hs0) (by norm_num)

theorem tailMoment_eq_sub {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    tailMoment u t = tailMoment u 0 - ∫ s in (0 : ℝ)..t, s * weight u s := by
  have h := integrable_t_weight hu
  have hi := setIntegral_union (show Disjoint (Ioc (0 : ℝ) t) (Ioi t) from
    disjoint_left.2 fun _ hy hy' => not_lt_of_ge hy.2 hy')
    measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self)
    (h.mono_set (fun _ hs => ht.trans_lt hs))
  rw [Ioc_union_Ioi_eq_Ioi ht] at hi
  rw [tailMoment, tailMoment, intervalIntegral.integral_of_le ht, hi]
  ring

theorem hasDerivAt_tailMoment {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    HasDerivAt (tailMoment u) (-t * weight u t) t := by
  have hc : Continuous (fun s : ℝ => s * weight u s) := by unfold weight; fun_prop
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt).const_sub (tailMoment u 0)
  convert hd.congr_of_eventuallyEq ?_ using 1
  · ring
  · filter_upwards [Ioi_mem_nhds ht] with v hv
    exact tailMoment_eq_sub hu (mem_Ioi.mp hv).le

theorem continuousWithinAt_tailMoment_zero {u : ℝ} (hu : 0 < u) :
    ContinuousWithinAt (tailMoment u) (Ici 0) 0 := by
  have hc : Continuous (fun s : ℝ => s * weight u s) := by unfold weight; fun_prop
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter volume (𝓝 0))
    hc.continuousAt).const_sub (tailMoment u 0)
  apply hd.continuousAt.continuousWithinAt.congr
  · exact fun v hv => tailMoment_eq_sub hu hv
  · exact tailMoment_eq_sub hu le_rfl

theorem self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ sinh t := by
  have hm : MonotoneOn (fun s : ℝ => sinh s - s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_sinh.sub continuous_id).continuousOn
    · exact fun x _ => ((hasDerivAt_sinh x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun s : ℝ => sinh s - s) (cosh x - 1) x :=
        (hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [one_le_cosh x]
  have h := hm (mem_Ici.mpr le_rfl) ht ht
  simpa using h

theorem tailMoment_nonneg {u t : ℝ} (ht : 0 ≤ t) : 0 ≤ tailMoment u t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact mul_nonneg (ht.trans (mem_Ioi.mp hs).le) (weight_pos u s).le

theorem tailMoment_le_weight {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    tailMoment u t ≤ weight u t / u := by
  have hder (s : ℝ) : HasDerivAt (fun v => -weight u v) (u * sinh s * weight u s) s := by
    convert (hasDerivAt_weight u s).neg using 1
    ring
  have hnonneg (s : ℝ) (hs : s ∈ Ioi t) : 0 ≤ u * sinh s * weight u s :=
    (mul_pos (mul_pos hu (sinh_pos_iff.2 (ht.trans_lt hs))) (weight_pos u s)).le
  have hfi := integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hder s) hnonneg
    (by simpa using (tendsto_weight_zero hu).neg)
  have hm := setIntegral_mono_on ((integrable_t_weight hu).mono_set
      (show Ioi t ⊆ Ioi 0 from fun _ hs => ht.trans_lt hs) |>.const_mul u)
      hfi measurableSet_Ioi (fun s hs =>
        by
          rw [mul_assoc u]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (self_le_sinh (ht.trans hs.le)) (weight_pos u s).le) hu.le)
  rw [integral_const_mul, integral_sinh_weight_tail hu ht] at hm
  rw [le_div_iff₀ hu]
  simpa [tailMoment, mul_comm] using hm

end BesselOrder
