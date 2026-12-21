import Target
import BesselPowerMeanClassification

open BesselOrder

theorem wishpool_solution : wishpool_target_prop := by
  have h : ∀ u p q : ℝ, 0 < u →
    (MeanInequality (· ≤ ·) u p q ↔ (q = 0 ∧ p ≤ 1) ∨ (0 < q ∧ p ≤ cutoff u q)) ∧
    (MeanInequality (fun x y => y ≤ x) u p q ↔ q ≤ 0 ∧ 2 ≤ p) := by
    intro u p q hu
    exact ⟨(convexOn_transformed_iff hu).symm.trans
      ((convexOn_transformed_iff_threshold hu).trans (criterion_lower_iff hu)),
      (concaveOn_transformed_iff hu).symm.trans
      ((concaveOn_transformed_iff_threshold hu).trans (criterion_upper_iff hu))⟩
  simpa only [wishpool_target_prop, MeanInequality, cutoff, criterion, logCurvature,
    logSlope, powerMean, Real.rpow_eq_pow, moment, kernel, pow_zero, pow_one, one_mul,
    ite_eq_left (by decide : Even (0 : ℕ)), ite_eq_right (by decide : ¬ Even (1 : ℕ)),
    ite_eq_left (by decide : Even (2 : ℕ))] using h
