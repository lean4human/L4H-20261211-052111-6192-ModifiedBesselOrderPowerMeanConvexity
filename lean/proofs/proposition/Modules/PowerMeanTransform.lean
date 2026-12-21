import PowerMeanGenerator

open Real Set Filter
open scoped Topology

namespace BesselOrder

noncomputable def transformed (u p q y : ℝ) : ℝ :=
  generator q (moment 0 u (generatorInv p y))

noncomputable def transformedSlope (u p q ν : ℝ) : ℝ :=
  moment 0 u ν ^ q * logSlope u ν * ν ^ (1 - p)

theorem transformed_generator {u p q x : ℝ} (hx : 0 < x) :
    transformed u p q (generator p x) = generator q (moment 0 u x) := by
  simp only [transformed, generatorInv_generator hx]

theorem transformed_pair {u p q x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    transformed u p q (a * generator p x + (1 - a) * generator p y) =
      generator q (moment 0 u (powerMean p x y a)) := by
  rw [← generator_powerMean hx hy ha ha1, transformed_generator (powerMean_pos hx hy ha ha1)]

theorem hasDerivAt_transformed {u p q y : ℝ} (hu : 0 < u) (hy : y ∈ generatorRange p) :
    HasDerivAt (transformed u p q) (transformedSlope u p q (generatorInv p y)) y := by
  let x := generatorInv p y
  have hx : 0 < x := generatorInv_pos hy
  have hK := moment_zero_pos hu x
  have hd := (hasDerivAt_generator q hK).comp y
    ((hasDerivAt_moment 0 hu x).comp y (hasDerivAt_generatorInv hy))
  convert hd using 1
  · rfl
  · unfold transformedSlope logSlope
    change moment 0 u x ^ q * (moment 1 u x / moment 0 u x) * x ^ (1 - p) =
      moment 0 u x ^ (q - 1) * (moment 1 u x * x ^ (1 - p))
    rw [rpow_sub_one hK.ne']
    ring

theorem transformedSlope_pos {u p q ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    0 < transformedSlope u p q ν :=
  mul_pos (mul_pos (rpow_pos_of_pos (moment_zero_pos hu ν) _) (logSlope_pos hu hν))
    (rpow_pos_of_pos hν _)

theorem hasDerivAt_transformedSlope {u p q ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    HasDerivAt (transformedSlope u p q)
      (transformedSlope u p q ν * ((criterion u q ν - p) / ν)) ν := by
  let F : ℝ → ℝ := fun x =>
    q * log (moment 0 u x) + log (logSlope u x) + (1 - p) * log x
  have hm := logSlope_pos hu hν
  have hd : HasDerivAt F ((criterion u q ν - p) / ν) ν := by
    convert (((hasDerivAt_log u hu ν).const_mul q).add
      ((hasDerivAt_logSlope u hu ν).log hm.ne')).add
      ((Real.hasDerivAt_log hν.ne').const_mul (1 - p)) using 1
    simp only [criterion]
    field_simp
    ring
  have hEq (v : ℝ) (hv : 0 < v) : exp (F v) = transformedSlope u p q v := by
    dsimp [F]
    unfold transformedSlope
    rw [exp_add, exp_add, exp_log (logSlope_pos hu hv),
      rpow_def_of_pos (moment_zero_pos hu v), rpow_def_of_pos hv,
      mul_comm q, mul_comm (1 - p)]
  rw [← hEq ν hν]
  apply hd.exp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hν] with v hv
  exact (hEq v hv).symm

def MeanInequality (rel : ℝ → ℝ → Prop) (u p q : ℝ) : Prop :=
  ∀ x y a : ℝ, 0 < x → 0 < y → 0 ≤ a → a ≤ 1 →
    rel (moment 0 u (powerMean p x y a)) (powerMean q (moment 0 u x) (moment 0 u y) a)

theorem transformed_pair_le_iff {u p q x y a : ℝ}
    (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (transformed u p q (a * generator p x + (1 - a) * generator p y) ≤
        a * transformed u p q (generator p x) + (1 - a) * transformed u p q (generator p y)) ↔
      moment 0 u (powerMean p x y a) ≤ powerMean q (moment 0 u x) (moment 0 u y) a := by
  rw [transformed_pair hx hy ha ha1, transformed_generator hx, transformed_generator hy,
    ← generator_powerMean (moment_zero_pos hu x) (moment_zero_pos hu y) ha ha1]
  exact (strictMonoOn_generator q).le_iff_le (moment_zero_pos hu _)
    (powerMean_pos (moment_zero_pos hu x) (moment_zero_pos hu y) ha ha1)

theorem transformed_pair_ge_iff {u p q x y a : ℝ}
    (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (a * transformed u p q (generator p x) + (1 - a) * transformed u p q (generator p y) ≤
      transformed u p q (a * generator p x + (1 - a) * generator p y)) ↔
      powerMean q (moment 0 u x) (moment 0 u y) a ≤ moment 0 u (powerMean p x y a) := by
  rw [transformed_pair hx hy ha ha1, transformed_generator hx, transformed_generator hy,
    ← generator_powerMean (moment_zero_pos hu x) (moment_zero_pos hu y) ha ha1]
  exact (strictMonoOn_generator q).le_iff_le
    (powerMean_pos (moment_zero_pos hu x) (moment_zero_pos hu y) ha ha1)
    (moment_zero_pos hu _)

theorem convexOn_transformed_iff {u p q : ℝ} (hu : 0 < u) :
    ConvexOn ℝ (generatorRange p) (transformed u p q) ↔ MeanInequality (· ≤ ·) u p q := by
  constructor
  · intro h x y a hx hy ha ha1
    apply (transformed_pair_le_iff hu hx hy ha ha1).mp
    exact h.2 (generator_mem_range hx) (generator_mem_range hy) ha
      (sub_nonneg.mpr ha1) (by ring)
  · intro h
    refine ⟨convex_generatorRange p, ?_⟩
    intro x hx y hy a c ha hc hsum
    have hc' : c = 1 - a := by linarith
    subst c
    have ha1 : a ≤ 1 := by linarith
    have hineq := (transformed_pair_le_iff hu (generatorInv_pos hx)
      (generatorInv_pos hy) ha ha1).mpr
      (h _ _ _ (generatorInv_pos hx) (generatorInv_pos hy) ha ha1)
    simpa only [generator_generatorInv hx, generator_generatorInv hy, smul_eq_mul] using hineq

theorem concaveOn_transformed_iff {u p q : ℝ} (hu : 0 < u) :
    ConcaveOn ℝ (generatorRange p) (transformed u p q) ↔
      MeanInequality (fun x y => y ≤ x) u p q := by
  constructor
  · intro h x y a hx hy ha ha1
    apply (transformed_pair_ge_iff hu hx hy ha ha1).mp
    exact h.2 (generator_mem_range hx) (generator_mem_range hy) ha
      (sub_nonneg.mpr ha1) (by ring)
  · intro h
    refine ⟨convex_generatorRange p, ?_⟩
    intro x hx y hy a c ha hc hsum
    have hc' : c = 1 - a := by linarith
    subst c
    have ha1 : a ≤ 1 := by linarith
    have hineq := (transformed_pair_ge_iff hu (generatorInv_pos hx)
      (generatorInv_pos hy) ha ha1).mpr
      (h _ _ _ (generatorInv_pos hx) (generatorInv_pos hy) ha ha1)
    simpa only [generator_generatorInv hx, generator_generatorInv hy, smul_eq_mul] using hineq

end BesselOrder
