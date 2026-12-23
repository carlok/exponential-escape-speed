import Solutions.ExpEscape_Existence
import Solutions.ExpEscape_Slow
import Solutions.ExpEscape_LogDrift
import Solutions.ExpEscape_Lemmas
import Solutions.ExpEscape_Dichotomy
import Solutions.ExpEscape_Critical
import Solutions.ExpEscape_Recurrent
import Solutions.ExpEscape_Irrational
import Solutions.ExpEscape_Goal
import Solutions.ExpEscape_Rational
import Solutions.ExpEscape_TheoremB
import Solutions.ExpEscape_Polynomial
import Solutions.ExpEscape_GoldenMap
import Solutions.ExpEscape_OtherHeights

/-! Axioms of the main proved statements. Run `lake env lean Audit.lean`. Every line should list only
`propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms ExpEscape.exists_logRegular
#print axioms ExpEscape.exists_linear_speed
#print axioms ExpEscape.exists_slow_speed
#print axioms ExpEscape.exists_below_critical
#print axioms ExpEscape.exists_orbit_near_half
#print axioms ExpEscape.drift_recurrent_log
#print axioms ExpEscape.drift_transient_log
#print axioms ExpEscape.lemma_2_2
#print axioms ExpEscape.lemma_5_3
#print axioms ExpEscape.lemma_5_4_i
#print axioms ExpEscape.lemma_5_4_ii
#print axioms ExpEscape.dichotomy
#print axioms ExpEscape.lemma_11_1
#print axioms ExpEscape.theorem_A_i
#print axioms ExpEscape.theorem_A_ii
#print axioms ExpEscape.theorem_B_i
#print axioms ExpEscape.theorem_B_ii
#print axioms ExpEscape.theorem_B
#print axioms ExpEscape.exists_not_ergodic
#print axioms ExpEscape.theorem_C
#print axioms ExpEscape.nonrecurrent_of_fast
#print axioms ExpEscape.corollary_1_2
#print axioms ExpEscape.theorem_D
#print axioms ExpEscape.theorem_A_i_smooth
#print axioms ExpEscape.theorem_A_ii_smooth
#print axioms ExpEscape.corollary_periodic_below
#print axioms ExpEscape.corollary_periodic_above
#print axioms ExpEscape.question_2
