import PowerMeanTransform

open Real Set Filter

namespace BesselOrder

theorem generatorInv_monotoneOn (p : ℝ) : MonotoneOn (generatorInv p) (generatorRange p) := by
  intro x hx y hy hxy
  apply ((strictMonoOn_generator p).le_iff_le (generatorInv_pos hx) (generatorInv_pos hy)).mp
  simpa only [generator_generatorInv hx, generator_generatorInv hy] using hxy

theorem derivative_transformed_at_generator {u p q ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    deriv (transformed u p q) (generator p ν) = transformedSlope u p q ν := by
  rw [(hasDerivAt_transformed hu (generator_mem_range hν)).deriv, generatorInv_generator hν]

theorem convexOn_transformed_iff_threshold {u p q : ℝ} (hu : 0 < u) :
    ConvexOn ℝ (generatorRange p) (transformed u p q) ↔ ∀ ν > 0, p ≤ criterion u q ν := by
  have hd (x : ℝ) (hx : x ∈ generatorRange p) := hasDerivAt_transformed (q := q) hu hx
  have hs (ν : ℝ) (hν : 0 < ν) := hasDerivAt_transformedSlope (p := p) (q := q) hu hν
  constructor
  · intro hc ν hν
    have hmon := hc.monotoneOn_deriv (fun x hx => (hd x hx).differentiableAt)
    have hmon' : MonotoneOn (transformedSlope u p q) (Ioi 0) := by
      intro a ha b hb hab
      rw [← derivative_transformed_at_generator hu ha, ← derivative_transformed_at_generator hu hb]
      exact hmon (generator_mem_range ha) (generator_mem_range hb)
        ((strictMonoOn_generator p).monotoneOn ha hb hab)
    have h := hmon'.derivWithin_nonneg (x := ν)
    rw [derivWithin_of_isOpen isOpen_Ioi hν, (hs ν hν).deriv] at h
    have hdiv := nonneg_of_mul_nonneg_right h (transformedSlope_pos hu hν)
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ hν).mp hdiv)
  · intro hsign
    have hmon' : MonotoneOn (transformedSlope u p q) (Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · exact fun ν hν => (hs ν hν).continuousAt.continuousWithinAt
      · intro ν hν
        rw [interior_Ioi] at hν
        exact (hs ν hν).differentiableAt.differentiableWithinAt
      · intro ν hν
        rw [interior_Ioi] at hν
        rw [(hs ν hν).deriv]
        exact mul_nonneg (transformedSlope_pos hu hν).le (div_nonneg (sub_nonneg.mpr (hsign ν hν)) hν.le)
    have hmon : MonotoneOn (deriv (transformed u p q)) (generatorRange p) := by
      intro a ha b hb hab
      rw [(hd a ha).deriv, (hd b hb).deriv]
      exact hmon' (generatorInv_pos ha) (generatorInv_pos hb) (generatorInv_monotoneOn p ha hb hab)
    apply MonotoneOn.convexOn_of_deriv (convex_generatorRange p)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · intro x hx
      rw [(isOpen_generatorRange p).interior_eq] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [(isOpen_generatorRange p).interior_eq]
      exact hmon

theorem concaveOn_transformed_iff_threshold {u p q : ℝ} (hu : 0 < u) :
    ConcaveOn ℝ (generatorRange p) (transformed u p q) ↔ ∀ ν > 0, criterion u q ν ≤ p := by
  have hd (x : ℝ) (hx : x ∈ generatorRange p) := hasDerivAt_transformed (q := q) hu hx
  have hs (ν : ℝ) (hν : 0 < ν) := hasDerivAt_transformedSlope (p := p) (q := q) hu hν
  constructor
  · intro hc ν hν
    have hmon := hc.antitoneOn_deriv (fun x hx => (hd x hx).differentiableAt)
    have hmon' : AntitoneOn (transformedSlope u p q) (Ioi 0) := by
      intro a ha b hb hab
      rw [← derivative_transformed_at_generator hu ha, ← derivative_transformed_at_generator hu hb]
      exact hmon (generator_mem_range ha) (generator_mem_range hb)
        ((strictMonoOn_generator p).monotoneOn ha hb hab)
    have h := hmon'.derivWithin_nonpos (x := ν)
    rw [derivWithin_of_isOpen isOpen_Ioi hν, (hs ν hν).deriv] at h
    have hdiv := nonpos_of_mul_nonpos_right h (transformedSlope_pos hu hν)
    exact sub_nonpos.mp (by simpa using (div_le_iff₀ hν).mp hdiv)
  · intro hsign
    have hmon' : AntitoneOn (transformedSlope u p q) (Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      · exact fun ν hν => (hs ν hν).continuousAt.continuousWithinAt
      · intro ν hν
        rw [interior_Ioi] at hν
        exact (hs ν hν).differentiableAt.differentiableWithinAt
      · intro ν hν
        rw [interior_Ioi] at hν
        rw [(hs ν hν).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (transformedSlope_pos hu hν).le
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsign ν hν)) hν.le)
    have hmon : AntitoneOn (deriv (transformed u p q)) (generatorRange p) := by
      intro a ha b hb hab
      rw [(hd a ha).deriv, (hd b hb).deriv]
      exact hmon' (generatorInv_pos ha) (generatorInv_pos hb) (generatorInv_monotoneOn p ha hb hab)
    apply AntitoneOn.concaveOn_of_deriv (convex_generatorRange p)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · intro x hx
      rw [(isOpen_generatorRange p).interior_eq] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [(isOpen_generatorRange p).interior_eq]
      exact hmon

end BesselOrder
