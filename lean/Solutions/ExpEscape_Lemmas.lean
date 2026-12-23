import Solutions.ExpEscape_Height
import Solutions.ExpEscape_Orbit
import Solutions.ExpEscape_Conclusions
import Solutions.ExpEscape_Nonsingular

open MeasureTheory Filter Topology Set

namespace ExpEscape

/-- Lemma 2.2. -/
theorem lemma_2_2 (g : ℝ) (hg : 0 < g) :
    ∀ᶠ h : ℝ in atTop, tower (h - g) ≤ Real.exp (Real.log (tower h) ^ (1 / 2 : ℝ)) ∧
      Real.exp (Real.log (tower h) ^ (1 / 2 : ℝ)) ≤ tower h ^ (1 / 2 : ℝ) := by
  have hL : Tendsto (fun h => Real.log (tower h)) atTop atTop :=
    Real.tendsto_log_atTop.comp tower_tendsto
  filter_upwards [tower_sub_le hg, hL.eventually_ge_atTop 4,
    tower_tendsto.eventually_gt_atTop 0] with h h1 h2 h3
  rw [← Real.sqrt_eq_rpow]
  refine ⟨h1, ?_⟩
  rw [Real.rpow_def_of_pos h3, Real.exp_le_exp]
  have h4 : 2 ≤ Real.sqrt (Real.log (tower h)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [h2])]
    linarith only [h2]
  have h5 := Real.mul_self_sqrt (by linarith only [h2] : 0 ≤ Real.log (tower h))
  nlinarith only [h2, h5, h4]

/-- The singular orbit of an escaping map is a closed set. -/
theorem isClosed_range_orb {lam : ℂ} (h : Escaping lam) : IsClosed (range (orb lam)) := by
  have h1 : Tendsto (orb lam) (cocompact ℕ) (cocompact ℂ) := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_norm_atTop_iff_cobounded.1 h.2 |>.mono_right (Metric.cobounded_eq_cocompact).le
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_of_discreteTopology, h1⟩).isClosedMap.isClosed_range

/-- Lemma 5.4(i). -/
theorem lemma_5_4_i (lam : ℂ) (h : Escaping lam)
    (hω : ∀ᵐ z : ℂ, omegaSet (expMap lam) z ⊆
      ((↑) : ℂ → OnePoint ℂ) '' postSing lam ∪ {OnePoint.infty}) :
    DynNonrecurrent (expMap lam) := by
  have hcl : postSing lam = range (orb lam) := (isClosed_range_orb h).closure_eq
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ∉ postSing lam := by
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Set ℂ).Countable := by
      rw [← eq_univ_of_forall hcon, hcl]
      exact countable_range _
    have h2 : volume (Metric.ball (0 : ℂ) 1) = 0 :=
      measure_mono_null (subset_univ _) (h1.measure_zero volume)
    exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne' h2
  have hopen : IsOpen (postSing lam)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hw)
  refine dynNonrecurrent_of_finitely_often (expMap_quasiMeasurePreserving h.1)
    (D := Metric.closedBall w r) Metric.isClosed_closedBall.measurableSet
    ((Metric.measure_ball_pos volume w hr).trans_le (measure_mono Metric.ball_subset_closedBall)) ?_
  filter_upwards [hω] with z hz hfreq
  obtain ⟨a, ha, hcluster⟩ := (isCompact_closedBall w r).exists_mapClusterPt_of_frequently hfreq
  have h2 : ((a : ℂ) : OnePoint ℂ) ∈ omegaSet (expMap lam) z :=
    hcluster.continuousAt_comp OnePoint.continuous_coe.continuousAt
  rcases hz h2 with ⟨b, hb, hba⟩ | h3
  · rw [OnePoint.coe_injective hba] at hb
    exact hball ha hb
  · exact OnePoint.coe_ne_infty a h3

/-- Lemma 11.1. -/
theorem lemma_11_1 (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (h10 : 10 ≤ k 1)
    (hmin : ∀ n : ℕ, 1 ≤ n → k 1 ≤ k n)
    (hlog : ∀ n : ℕ, 1 ≤ n → Real.log (k (n + 1)) ≤ k n) :
    ∃ lam : ℂ, Escaping lam ∧ ∀ n : ℕ, 1 ≤ n →
      ‖orb lam n - 2 * Real.pi * Complex.I * (k n : ℂ) -
        (Real.log (k (n + 1) / k 1) : ℝ)‖ ≤ 1 / 2 := by
  obtain ⟨lam, h0, h⟩ := exists_orbit_near_half (fun n => k (n + 1)) h10
    (fun n => hmin (n + 1) (by omega)) (fun n => hlog (n + 1) (by omega))
  have h' : ∀ n : ℕ, 1 ≤ n → ‖orb lam n - 2 * Real.pi * Complex.I * (k n : ℂ) -
      (Real.log (k (n + 1) / k 1) : ℝ)‖ ≤ 1 / 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using h m
  refine ⟨lam, ⟨h0, ?_⟩, h'⟩
  have hkr : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  refine tendsto_atTop_mono' _ ?_ hkr
  filter_upwards [eventually_ge_atTop 1] with n hn
  -- the imaginary part of the orbit is at least `2 π k n - 1/2`
  have h1 := (Complex.abs_im_le_norm _).trans (h' n hn)
  have h2 : (orb lam n - 2 * Real.pi * Complex.I * (k n : ℂ) -
      (Real.log (k (n + 1) / k 1) : ℝ)).im = (orb lam n).im - 2 * Real.pi * k n := by
    simp
  rw [h2] at h1
  have h3 := (abs_le.1 h1).1
  have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm (orb lam n))
  have h5 : (10 : ℝ) ≤ k n := by exact_mod_cast h10.trans (hmin n hn)
  nlinarith only [Real.pi_gt_three, h3, h4, h5]

end ExpEscape
