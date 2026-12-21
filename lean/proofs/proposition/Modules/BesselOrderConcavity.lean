import BesselOrderTail

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselOrder

theorem mul_cosh_sub_sinh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * cosh t - sinh t := by
  let f : ℝ → ℝ := fun x => x * cosh x - sinh x
  have hd (x : ℝ) : HasDerivAt f (x * sinh x) x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
    · rfl
    · simp [id]
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact (mul_pos hx (sinh_pos_iff.mpr hx)).le
  have hh := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa [f] using hh

theorem antitoneOn_div_sinh : AntitoneOn (fun t : ℝ => t / sinh t) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => t / sinh t) ((sinh x - x * cosh x) / sinh x ^ 2) x := by
    change HasDerivAt (id / sinh) _ x
    simpa [id] using (hasDerivAt_id x).div (hasDerivAt_sinh x) (sinh_pos_iff.mpr hx).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [mul_cosh_sub_sinh_nonneg hx.le])
      (sq_nonneg _)

theorem tailMoment_le_weight_mul {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    tailMoment u t ≤ t / (u * sinh t) * weight u t := by
  have hder (s : ℝ) : HasDerivAt (fun v => -weight u v) (u * sinh s * weight u s) s := by
    convert (hasDerivAt_weight u s).neg using 1
    ring
  have hfi := integrableOn_Ioi_deriv_of_nonneg' (a := t) (fun s _ => hder s)
    (fun s hs => (mul_pos (mul_pos hu (sinh_pos_iff.2 (ht.trans hs))) (weight_pos u s)).le)
    (by simpa using (tendsto_weight_zero hu).neg)
  have h := setIntegral_mono_on ((integrable_t_weight hu).mono_set
     (show Ioi t ⊆ Ioi 0 from fun _ hs => ht.trans hs))
      (hfi.const_mul (t / (u * sinh t))) measurableSet_Ioi (fun s hs => by
    have hs0 : 0 < s := ht.trans hs
    have htS := sinh_pos_iff.mpr ht
    have hsS := sinh_pos_iff.mpr hs0
    have hcompare := antitoneOn_div_sinh ht hs0 hs.le
    have hcross := (div_le_div_iff₀ hsS htS).mp hcompare
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (weight_pos u s).le
    have hp := mul_pos hu htS
    apply (le_of_mul_le_mul_right ?_ hp)
    field_simp
    exact hcross)
  rw [integral_const_mul, integral_sinh_weight_tail hu ht.le] at h
  exact h

noncomputable def tailRatio (u t : ℝ) : ℝ := tailMoment u t / weight u t

theorem tailRatio_nonneg {u t : ℝ} (ht : 0 ≤ t) : 0 ≤ tailRatio u t :=
  div_nonneg (tailMoment_nonneg ht) (weight_pos u t).le

theorem tailRatio_le_inv {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) : tailRatio u t ≤ u⁻¹ := by
  rw [tailRatio, div_le_iff₀ (weight_pos u t), ← div_eq_inv_mul]
  exact tailMoment_le_weight hu ht

theorem antitoneOn_tailRatio {u : ℝ} (hu : 0 < u) : AntitoneOn (tailRatio u) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (tailRatio u) ((u * sinh t * tailMoment u t - t * weight u t) / weight u t) t := by
    convert (hasDerivAt_tailMoment hu ht).div (hasDerivAt_weight u t) (weight_pos u t).ne' using 1
    · rfl
    · field_simp [(weight_pos u t).ne']
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (weight_pos u t).le
    apply sub_nonpos.mpr
    have hpos := mul_pos hu (sinh_pos_iff.mpr ht)
    have hm := mul_le_mul_of_nonneg_left (tailMoment_le_weight_mul hu ht) hpos.le
    have hEq : u * sinh t * (t / (u * sinh t) * weight u t) = t * weight u t := by
      field_simp [(sinh_pos_iff.mpr ht).ne']
    rwa [hEq] at hm

end BesselOrder
