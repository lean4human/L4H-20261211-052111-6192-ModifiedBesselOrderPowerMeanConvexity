import BesselOrderVarianceBound

open Real Set

namespace BesselOrder

noncomputable def powerMean (r x y a : ℝ) : ℝ :=
  if r = 0 then x ^ a * y ^ (1 - a)
  else (a * x ^ r + (1 - a) * y ^ r) ^ (1 / r)

noncomputable def generator (r x : ℝ) : ℝ :=
  if r = 0 then log x else (x ^ r - 1) / r

noncomputable def generatorInv (r y : ℝ) : ℝ :=
  if r = 0 then exp y else (1 + r * y) ^ (1 / r)

def generatorRange (r : ℝ) : Set ℝ := {y | 0 < 1 + r * y}

theorem hasDerivAt_generator (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (generator r) (x ^ (r - 1)) x := by
  by_cases hr : r = 0
  · subst r
    unfold generator
    simpa [rpow_neg_one] using Real.hasDerivAt_log hx.ne'
  · have hd := ((hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).sub_const 1).div_const r
    unfold generator
    simp only [ite_eq_right hr]
    convert hd using 1
    field_simp

theorem strictMonoOn_generator (r : ℝ) : StrictMonoOn (generator r) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun _ hx => (hasDerivAt_generator r hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_generator r hx).deriv]
    exact rpow_pos_of_pos hx _

theorem powerMean_pos {r x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 < powerMean r x y a := by
  unfold powerMean
  split
  · exact mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)
  · have hx' := rpow_pos_of_pos hx r
    have hy' := rpow_pos_of_pos hy r
    have hs : 0 < a * x ^ r + (1 - a) * y ^ r := by
      rcases ha.eq_or_lt with rfl | ha
      · simpa using hy'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hx')
          (mul_nonneg (sub_nonneg.mpr ha1) hy'.le)
    exact rpow_pos_of_pos hs _

theorem generator_powerMean {r x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    generator r (powerMean r x y a) = a * generator r x + (1 - a) * generator r y := by
  by_cases hr : r = 0
  · subst r
    simp only [generator, powerMean, ite_true]
    rw [log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',
      log_rpow hx, log_rpow hy]
  · have hx' := rpow_pos_of_pos hx r
    have hy' := rpow_pos_of_pos hy r
    have hs : 0 ≤ a * x ^ r + (1 - a) * y ^ r :=
      add_nonneg (mul_nonneg ha hx'.le) (mul_nonneg (sub_nonneg.mpr ha1) hy'.le)
    simp only [generator, powerMean, ite_eq_right hr, one_div, rpow_inv_rpow hs hr]
    field_simp
    ring

theorem convex_generatorRange (r : ℝ) : Convex ℝ (generatorRange r) := by
  intro x hx y hy a c ha hc hsum
  change 0 < 1 + r * x at hx
  change 0 < 1 + r * y at hy
  change 0 < 1 + r * (a * x + c * y)
  have heq : 1 + r * (a * x + c * y) = a * (1 + r * x) + c * (1 + r * y) := by
    linear_combination -hsum
  rw [heq]
  rcases ha.eq_or_lt with rfl | ha
  · have hc' : c = 1 := by linarith
    simpa [hc'] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hc hy.le)

theorem isOpen_generatorRange (r : ℝ) : IsOpen (generatorRange r) := by
  have hc : Continuous (fun y : ℝ => 1 + r * y) := by fun_prop
  exact isOpen_Ioi.preimage hc

theorem generator_mem_range {r x : ℝ} (hx : 0 < x) : generator r x ∈ generatorRange r := by
  change 0 < 1 + r * generator r x
  by_cases hr : r = 0
  · subst r
    norm_num
  · rw [generator, ite_eq_right hr]
    have heq : 1 + r * ((x ^ r - 1) / r) = x ^ r := by field_simp; ring
    rw [heq]
    exact rpow_pos_of_pos hx _

theorem generatorInv_pos {r y : ℝ} (hy : y ∈ generatorRange r) : 0 < generatorInv r y := by
  unfold generatorInv
  split
  · exact exp_pos _
  · exact rpow_pos_of_pos hy _

theorem generatorInv_generator {r x : ℝ} (hx : 0 < x) :
    generatorInv r (generator r x) = x := by
  by_cases hr : r = 0
  · subst r
    simpa [generator, generatorInv] using exp_log hx
  · simp only [generator, generatorInv, ite_eq_right hr]
    have heq : 1 + r * ((x ^ r - 1) / r) = x ^ r := by field_simp; ring
    rw [heq, one_div, rpow_rpow_inv hx.le hr]

theorem generator_generatorInv {r y : ℝ} (hy : y ∈ generatorRange r) :
    generator r (generatorInv r y) = y := by
  by_cases hr : r = 0
  · subst r
    simp [generator, generatorInv]
  · have hy' : 0 < 1 + r * y := hy
    simp only [generator, generatorInv, ite_eq_right hr, one_div, rpow_inv_rpow hy'.le hr]
    field_simp
    ring

theorem hasDerivAt_generatorInv {r y : ℝ} (hy : y ∈ generatorRange r) :
    HasDerivAt (generatorInv r) ((generatorInv r y) ^ (1 - r)) y := by
  by_cases hr : r = 0
  · subst r
    unfold generatorInv
    simpa using hasDerivAt_exp y
  · have hy' : 0 < 1 + r * y := hy
    have hi : HasDerivAt (fun x : ℝ => 1 + r * x) r y := by
      simpa using ((hasDerivAt_id y).const_mul r).const_add 1
    have hd := (hasDerivAt_rpow_const (p := 1 / r) (Or.inl hy'.ne')).comp y hi
    unfold generatorInv
    simp only [ite_eq_right hr]
    convert hd using 1
    · rfl
    · rw [← rpow_mul hy'.le]
      have heq : 1 / r * (1 - r) = 1 / r - 1 := by field_simp
      rw [heq]
      field_simp

end BesselOrder
