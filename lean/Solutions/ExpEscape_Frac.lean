import Solutions.ExpEscape_Below

/-! For a completely invariant set `E`, the fraction `frac E u` of a box at real part `u` that `exp`
maps into `E`. It depends only on `u`, it is `1`-Lipschitz, and it is the density of `E` in boxes. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ExpEscape

/-- The fraction of the unit box with left side `re = u` that `exp` maps into `E`. -/
noncomputable def frac (E : Set ℂ) (u : ℝ) : ℝ :=
  (volume (pbox (⟨u, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ E})).toReal / (2 * Real.pi)

/-- The mass of `E` in an annulus, as a volume. -/
theorem volume_exp_preimage_eq {E : Set ℂ} (hE : MeasurableSet E) (a : ℂ) :
    volume (pbox a ∩ {ζ | Complex.exp ζ ∈ E}) =
      ∫⁻ w in {w : ℂ | Real.exp a.re ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ Real.exp 1 * Real.exp a.re} ∩ E, dens2 0 w := by
  refine le_antisymm ?_ (lintegral_le_volume_exp_preimage hE a)
  have := volume_exp_preimage_le hE 0 a
  simpa only [zero_add] using this

theorem volume_eq_frac {E : Set ℂ} (hE : MeasurableSet E) (a : ℂ) :
    volume (pbox a ∩ {ζ | Complex.exp ζ ∈ E}) = ENNReal.ofReal (2 * Real.pi * frac E a.re) := by
  have hpi := Real.pi_pos
  have h1 : volume (pbox a ∩ {ζ | Complex.exp ζ ∈ E})
      = volume (pbox (⟨a.re, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ E}) := by
    rw [volume_exp_preimage_eq hE, volume_exp_preimage_eq hE]
  have h2 : volume (pbox (⟨a.re, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ E}) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_pbox_inter_le _ _)
  rw [h1, frac, mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_toReal h2]

theorem frac_nonneg (E : Set ℂ) (u : ℝ) : 0 ≤ frac E u :=
  div_nonneg ENNReal.toReal_nonneg (by positivity)

theorem frac_le_one (E : Set ℂ) (u : ℝ) : frac E u ≤ 1 := by
  have hpi := Real.pi_pos
  rw [frac, div_le_one (by positivity)]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (volume_pbox_inter_le (⟨u, 0⟩ : ℂ) {ζ | Complex.exp ζ ∈ E})
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- `frac` as an upper bound for a volume. -/
theorem frac_le_of_volume_le {E : Set ℂ} (hE : MeasurableSet E) {u q : ℝ} (hq : 0 ≤ q)
    (h : volume (pbox (⟨u, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ E}) ≤ ENNReal.ofReal (2 * Real.pi * q)) :
    frac E u ≤ q := by
  have hpi := Real.pi_pos
  rw [volume_eq_frac hE] at h
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  exact le_of_mul_le_mul_left h1 (by positivity)

theorem frac_compl {E : Set ℂ} (hE : MeasurableSet E) (u : ℝ) : frac Eᶜ u = 1 - frac E u := by
  have hpi := Real.pi_pos
  have h1 := measure_inter_add_sdiff₀ (μ := volume) (pbox (⟨u, 0⟩ : ℂ))
    (t := {ζ | Complex.exp ζ ∈ E}) (Complex.continuous_exp.measurable hE).nullMeasurableSet
  have h2 : pbox (⟨u, 0⟩ : ℂ) \ {ζ | Complex.exp ζ ∈ E} = pbox (⟨u, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ Eᶜ} := rfl
  rw [h2, volume_eq_frac hE, volume_eq_frac hE.compl, volume_pbox,
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (frac_nonneg _ _))
      (mul_nonneg (by positivity) (frac_nonneg _ _)), ← mul_add] at h1
  have h3 : 2 * Real.pi * (frac E u + frac Eᶜ u) = 2 * Real.pi := by
    have := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (add_nonneg (frac_nonneg _ _) (frac_nonneg _ _))), ENNReal.toReal_ofReal ((mul_pos Nat.ofNat_pos hpi).le)] at this
  have h4 : frac E u + frac Eᶜ u = 1 := by
    have h5 : 2 * Real.pi * (frac E u + frac Eᶜ u) = 2 * Real.pi * 1 := by rw [h3, mul_one]
    exact mul_left_cancel₀ ((mul_pos Nat.ofNat_pos hpi).ne') h5
  linarith only [h4]

/-- `frac E` is `1`-Lipschitz. -/
theorem frac_sub_le {E : Set ℂ} (hE : MeasurableSet E) (u v : ℝ) : frac E u ≤ frac E v + |u - v| := by
  have hpi := Real.pi_pos
  refine frac_le_of_volume_le hE (add_nonneg (frac_nonneg _ _) (abs_nonneg _)) ?_
  obtain ⟨α, hα⟩ : ∃ α : ℝ, ∀ x ∈ Icc u (u + 1), x ∉ Icc v (v + 1) → x ∈ Icc α (α + |u - v|) := by
    rcases le_total u v with h | h
    · refine ⟨u, fun x hx hx2 => ⟨hx.1, ?_⟩⟩
      rw [abs_of_nonpos (sub_nonpos.2 h)]
      by_contra hcon
      exact hx2 ⟨by linarith only [hcon], by linarith only [hx.2, h]⟩
    · refine ⟨v + 1, fun x hx hx2 => ⟨?_, ?_⟩⟩
      · by_contra hcon
        exact hx2 ⟨by exact h.trans hx.1, by linarith only [hcon]⟩
      · rw [abs_of_nonneg (by linarith only [h])]
        linarith only [hx.2]
  have hsub : pbox (⟨u, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ E} ⊆
      (pbox (⟨v, 0⟩ : ℂ) ∩ {ζ | Complex.exp ζ ∈ E}) ∪
        {z : ℂ | z.re ∈ Icc α (α + |u - v|) ∧ z.im ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi)} := by
    rintro z ⟨hz, hzE⟩
    rw [pbox_eq] at hz
    by_cases h : z.re ∈ Icc v (v + 1)
    · left
      rw [pbox_eq]
      exact ⟨⟨h, hz.2⟩, hzE⟩
    · exact Or.inr ⟨hα _ hz.1 h, hz.2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [volume_eq_frac hE, volume_rect, Real.volume_Icc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (frac_nonneg _ _))
      (mul_nonneg (by simp) (by linarith only [hpi]))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

theorem continuous_frac {E : Set ℂ} (hE : MeasurableSet E) : Continuous (frac E) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun u v => ?_)
  rw [Real.dist_eq]
  exact frac_sub_le hE u v

/-- The density of a completely invariant set in a box. -/
theorem volume_pbox_inter_eq {lam : ℂ} (hlam : lam ≠ 0) {E : Set ℂ} (hE : MeasurableSet E)
    (hinv : ∀ z, expMap lam z ∈ E ↔ z ∈ E) (a : ℂ) :
    volume (pbox a ∩ E) = ENNReal.ofReal (2 * Real.pi * frac E (a.re + Real.log ‖lam‖)) := by
  have h1 : volume (pbox (a + Complex.log lam) ∩ {ζ | Complex.exp ζ ∈ E})
      = ENNReal.ofReal (2 * Real.pi * frac E (a.re + Real.log ‖lam‖)) := by
    rw [volume_eq_frac hE, Complex.add_re, Complex.log_re]
  refine le_antisymm (h1 ▸ right_unit hlam (fun z hz => (hinv z).2 hz) a) ?_
  rw [← h1]
  -- the opposite inequality, for the complement
  have h2 := right_unit hlam (Z := Eᶜ) (fun z hz h => hz ((hinv z).1 h)) a
  have h3 := measure_inter_add_sdiff₀ (μ := volume) (pbox a) (t := E) hE.nullMeasurableSet
  have h4 := measure_inter_add_sdiff₀ (μ := volume) (pbox (a + Complex.log lam))
    (t := {ζ | Complex.exp ζ ∈ E}) (Complex.continuous_exp.measurable hE).nullMeasurableSet
  rw [volume_pbox] at h3 h4
  have h5 : volume (pbox a \ E) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_pbox]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have h6 : volume (pbox (a + Complex.log lam) ∩ {ζ | Complex.exp ζ ∈ E})
      + volume (pbox a \ E) ≤ volume (pbox a ∩ E) + volume (pbox a \ E) := by
    rw [h3, ← h4]
    exact add_le_add le_rfl h2
  exact (ENNReal.add_le_add_iff_right h5).1 h6

end ExpEscape
