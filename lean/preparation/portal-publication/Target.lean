import Mathlib

def wishpool_target_prop : Prop :=
  let integratePositive : (ℝ → ℝ) → ℝ :=
    MeasureTheory.integral
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
  let besselK : ℝ → ℝ → ℝ := fun u order =>
    integratePositive fun t => Real.exp (-u * Real.cosh t) * Real.cosh (order * t)
  let firstMoment : ℝ → ℝ → ℝ := fun u order =>
    integratePositive fun t => t * Real.exp (-u * Real.cosh t) * Real.sinh (order * t)
  let secondMoment : ℝ → ℝ → ℝ := fun u order =>
    integratePositive fun t => t ^ 2 * Real.exp (-u * Real.cosh t) * Real.cosh (order * t)
  let powerMean : ℝ → ℝ → ℝ → ℝ → ℝ := fun r x y weight =>
    if r = 0 then
      Real.rpow x weight * Real.rpow y (1 - weight)
    else
      Real.rpow (weight * Real.rpow x r + (1 - weight) * Real.rpow y r) (1 / r)
  let cutoff : ℝ → ℝ → ℝ := fun u q =>
    sInf (Set.range (fun order : Set.Ioi (0 : ℝ) =>
      let ν : ℝ := order
      let k := besselK u ν
      let m := firstMoment u ν / k
      let v := secondMoment u ν / k - m ^ 2
      1 + ν * (v / m + q * m)))
  let meanInequality : (ℝ → ℝ → Prop) → ℝ → ℝ → ℝ → Prop := fun rel u p q =>
    ∀ x y weight : ℝ, 0 < x → 0 < y → 0 ≤ weight → weight ≤ 1 →
      rel (besselK u (powerMean p x y weight)) (powerMean q (besselK u x) (besselK u y) weight)
  ∀ u p q : ℝ, 0 < u →
    (meanInequality (fun left right => left ≤ right) u p q ↔
      (q = 0 ∧ p ≤ 1) ∨ (0 < q ∧ p ≤ cutoff u q)) ∧
    (meanInequality (fun left right => right ≤ left) u p q ↔ q ≤ 0 ∧ 2 ≤ p)
