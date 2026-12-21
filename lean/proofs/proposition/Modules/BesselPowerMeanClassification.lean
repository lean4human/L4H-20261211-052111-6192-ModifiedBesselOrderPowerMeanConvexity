import BesselOrderGrowth

open Real Set Filter
open scoped Topology

namespace BesselOrder

theorem not_criterion_zero_lower_bound {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    ¬ ∀ ν > 0, 1 + d ≤ criterion u 0 ν := by
  intro h
  obtain ⟨C, D, hD, hlow⟩ := log_moment_lower_of_criterion hu hd h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  have hnR : 0 < (n : ℝ) := (by positivity : 0 < 1 / d).trans hn
  have hnN : 0 < n := by exact_mod_cast hnR
  let r := (n : ℝ)⁻¹
  have hr0 : 0 < r := inv_pos.mpr hnR
  have hrd : r < d := by
    rw [show r = 1 / (n : ℝ) by simp [r]]
    exact (div_lt_iff₀ hnR).mpr (by
      simpa only [mul_comm] using (div_lt_iff₀ hd).mp hn)
  obtain ⟨A, hA, hhigh⟩ := log_moment_upper hu hnN
  let B := log (moment 0 (u / 2) 0)
  let W := |B - C| + 1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlim := tendsto_rpow_atTop (sub_pos.mpr hrd)
  have hex : ∃ ν : ℝ, 1 ≤ ν ∧ (A + W) / D ≤ ν ^ (d - r) :=
    ((eventually_ge_atTop (1 : ℝ)).and (tendsto_atTop.1 hlim ((A + W) / D))).exists
  obtain ⟨ν, hν, hpow⟩ := hex
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hscale := (div_le_iff₀ hD).mp hpow
  have hνpow : 1 ≤ ν ^ (1 + r) := one_le_rpow hν (by positivity)
  have hprod : (A + W) * ν ^ (1 + r) ≤ D * ν ^ (1 + d) := by
    have hp := mul_le_mul_of_nonneg_right hscale (rpow_pos_of_pos hν0 (1 + r)).le
    rw [mul_comm _ D, mul_assoc D, ← rpow_add hν0,
      show d - r + (1 + r) = 1 + d by ring] at hp
    exact hp
  have hWgrowth := mul_le_mul_of_nonneg_left hνpow hW
  have hlow' := hlow ν hν
  have hhigh' : log (moment 0 u ν) ≤ B + A * ν ^ (1 + r) := hhigh ν hν0
  have hgap : B - C < W := by dsimp [W]; linarith [le_abs_self (B - C)]
  linarith only [hlow', hhigh', hgap, hWgrowth, hprod]

theorem criterion_bounds {u q ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    1 + q * (ν * logSlope u ν) ≤ criterion u q ν ∧
      criterion u q ν ≤ 2 + q * (ν * logSlope u ν) := by
  have hm := logSlope_pos hu hν
  have hv := logCurvature_pos hu ν
  have hupper : ν * logCurvature u ν / logSlope u ν ≤ 1 :=
    (div_le_iff₀ hm).mpr (by simpa using order_mul_logCurvature_le_logSlope hu hν)
  have hnonneg := mul_nonneg hν.le (div_nonneg hv.le hm.le)
  have hupper' : ν * (logCurvature u ν / logSlope u ν) ≤ 1 := by
    rw [← mul_div_assoc]
    exact hupper
  unfold criterion
  constructor <;> nlinarith only [hnonneg, hupper']

noncomputable def cutoff (u q : ℝ) : ℝ :=
  sInf (range (fun ν : Ioi (0 : ℝ) => criterion u q ν))

theorem criterion_lower_iff {u p q : ℝ} (hu : 0 < u) :
    (∀ ν > 0, p ≤ criterion u q ν) ↔ (q = 0 ∧ p ≤ 1) ∨ (0 < q ∧ p ≤ cutoff u q) := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hfalse : ¬ ∀ ν > 0, p ≤ criterion u q ν := by
      intro h
      have hs : ∃ ν : ℝ, 1 ≤ ν ∧ (2 - p + 1) / (-q) ≤ ν * logSlope u ν := by
        exact ((eventually_ge_atTop (1 : ℝ)).and
          (tendsto_atTop.1 (tendsto_order_mul_logSlope hu) ((2 - p + 1) / (-q)))).exists
      obtain ⟨ν, hν, hs⟩ := hs
      have hv := zero_lt_one.trans_le hν
      have hscale := (div_le_iff₀ (neg_pos.mpr hq)).mp hs
      linarith only [(criterion_bounds hu hv (q := q)).2, h ν hv, hscale]
    simp [hfalse, hq.ne, not_lt_of_ge hq.le]
  · constructor
    · intro h
      refine Or.inl ⟨rfl, ?_⟩
      by_contra! hp
      apply not_criterion_zero_lower_bound hu (sub_pos.mpr hp)
      intro ν hν
      have hEq : 1 + (p - 1) = p := by ring
      rw [hEq]
      exact h ν hν
    · rintro (⟨_, hp⟩ | ⟨hq, _⟩)
      · intro ν hν
        have h := (criterion_bounds hu hν (q := 0)).1
        simp only [zero_mul, add_zero] at h
        exact hp.trans h
      · exact (lt_irrefl _) hq |>.elim
  · have hnonempty : (range (fun ν : Ioi (0 : ℝ) => criterion u q ν)).Nonempty :=
      ⟨criterion u q 1, ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩, rfl⟩⟩
    have hbdd : BddBelow (range (fun ν : Ioi (0 : ℝ) => criterion u q ν)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨⟨ν, hν⟩, rfl⟩
      have h := (criterion_bounds hu hν (q := q)).1
      have hs := mul_nonneg hq.le (mul_nonneg (mem_Ioi.mp hν).le (logSlope_pos hu hν).le)
      linarith
    simp only [hq, true_and, hq.ne', false_and, false_or]
    constructor
    · intro h
      apply le_csInf hnonempty
      rintro _ ⟨⟨ν, hν⟩, rfl⟩
      exact h ν hν
    · intro h ν hν
      exact h.trans (csInf_le hbdd ⟨⟨ν, hν⟩, rfl⟩)

theorem criterion_upper_iff {u p q : ℝ} (hu : 0 < u) :
    (∀ ν > 0, criterion u q ν ≤ p) ↔ q ≤ 0 ∧ 2 ≤ p := by
  constructor
  · intro h
    have hq : q ≤ 0 := by
      by_contra! hq
      have hs : ∃ ν : ℝ, 1 ≤ ν ∧ (p + 1) / q ≤ ν * logSlope u ν := by
        exact ((eventually_ge_atTop (1 : ℝ)).and
          (tendsto_atTop.1 (tendsto_order_mul_logSlope hu) ((p + 1) / q))).exists
      obtain ⟨ν, hν, hs⟩ := hs
      have hv := zero_lt_one.trans_le hν
      have hscale := (div_le_iff₀ hq).mp hs
      linarith only [(criterion_bounds hu hv (q := q)).1, h ν hv, hscale]
    refine ⟨hq, le_of_tendsto (tendsto_criterion_zero hu q) ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact h ν hν
  · rintro ⟨hq, hp⟩ ν hν
    have hm := logSlope_pos hu hν
    exact ((criterion_bounds hu hν (q := q)).2.trans
      (by linarith only [mul_nonpos_of_nonpos_of_nonneg hq (mul_nonneg hν.le hm.le)])).trans hp

end BesselOrder
