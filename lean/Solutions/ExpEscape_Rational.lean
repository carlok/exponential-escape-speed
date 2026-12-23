import Solutions.ExpEscape_PhaseStep

/-! Theorem B(i): under condition (G) with a rational shift `δ` between `-1` and `1` the map is not
ergodic. In one step the height changes by `+1` or `-δ`, up to a summable error, so its phase modulo
`1/N` is preserved, where `N` is the denominator of `δ`. -/

open Filter Topology Set

namespace ExpEscape

/-- **Theorem B(i).** Under condition (G) with a rational `δ` between `-1` and `1` the map is not
ergodic. -/
theorem theorem_B_i (lam : ℂ) (del : ℚ) (h : Escaping lam) (h1 : -1 < del) (h2 : del < 1)
    (hG : HeightRegular lam del) : ¬ IsErgodic (expMap lam) := by
  have h1' : (-1 : ℝ) < del := by exact_mod_cast h1
  have h2' : (del : ℝ) < 1 := by exact_mod_cast h2
  have hd : |(del : ℝ)| < 1 := abs_lt.2 ⟨h1', h2'⟩
  have hd0 : 0 < (1 - |(del : ℝ)|) / 8 := by linarith only [hd]
  obtain ⟨e, he, hGe⟩ := hG
  obtain ⟨g, κ, t, hg, hκ, -, ht, -, hrate⟩ := exists_rate h1' h2'
  have hτ : ∀ᶠ n : ℕ in atTop, |height ‖orb lam n‖ - height n + del| ≤ (1 - |(del : ℝ)|) / 8 := by
    obtain ⟨k, hk⟩ := (he.tendsto_atTop_zero.eventually_le_const hd0).exists
    filter_upwards [hGe, (height_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (k : ℝ)]
      with n hn1 hn2
    exact (hn1 k hn2).trans hk
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (((tendsto_orb_re h).eventually_ge_atTop 0).and
    ((h.2.eventually_ge_atTop 3).and (hτ.and (hGe.and
      (growth_of_regular h (by linarith only [abs_nonneg (del : ℝ)]) hτ)))))
  refine not_ergodic_of_good h h1'.le hg hκ ht hrate he (N₀ := N₀)
    (fun n hn => ⟨(hN n hn).1, (hN n hn).2.1, (hN n hn).2.2.2.2⟩) fun C C₀ τ hτ0 => ?_
  filter_upwards [eventually_fine lam hd he (C := C) C₀ hτ0] with v hv
  refine ⟨hv.right, fun n hn hP => ?_, fun m hm hP hmρ x _ _ _ _ => ?_, hv.small, hv.big, hv.fine, hv.three⟩
  · obtain ⟨-, h3, h4, -, -⟩ := hN n hn
    exact hv.long n _ h3 h4 hP
  · obtain ⟨-, h3, h4, h5, -⟩ := hN (m + 1) (by omega)
    exact hv.left (m + 1) _ h3 h4 h5 hP hmρ

end ExpEscape
