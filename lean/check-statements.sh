#!/bin/sh
# Check that each proof proves exactly the statement in Theorems/, with standard axioms only.
# Uses lean-gate from https://github.com/carlok/lean-proof-guard. Run from this directory after
# `lake build`:  sh check-statements.sh path/to/lean-proof-guard/src/lean_proof_guard/gate.py
set -u
gate=${1:?usage: sh check-statements.sh path/to/gate.py}
status=0

check() { # proof file, statement file, proof name, statement name
  python3 "$gate" --project . --no-stubs \
    --allow-import Mathlib --allow-import Definitions --allow-import Solutions \
    --lean-option autoImplicit=false \
    --proof "Solutions/$1.lean" --stmt "Theorems/$2.lean" \
    --decl "ExpEscape.$3" --stmt-decl "ExpEscape.$4" || status=1
}

check ExpEscape_Existence ExpEscape_Main   exists_logRegular exists_logRegular
check ExpEscape_Recurrent ExpEscape_Main   theorem_A_i       recurrent_below
check ExpEscape_Critical  ExpEscape_Main   theorem_A_ii      nonrecurrent_above
check ExpEscape_Rational   ExpEscape_Main  theorem_B_i       not_ergodic_of_rational
check ExpEscape_Irrational ExpEscape_Main  theorem_B_ii      ergodic_of_irrational
check ExpEscape_Fast       ExpEscape_Main   theorem_C         not_ergodic_of_fast
check ExpEscape_Polynomial ExpEscape_Main  corollary_1_2     not_ergodic_of_iterated_exp
check ExpEscape_GoldenMap  ExpEscape_Main   theorem_D         golden_example
check ExpEscape_Goal      ExpEscape_Main   question_2        ergodic_nonrecurrent_exists
check ExpEscape_Lemmas    ExpEscape_Lemmas lemma_2_2         tower_sub_le_exp_sqrt
check ExpEscape_Lemmas    ExpEscape_Lemmas lemma_5_4_i       nonrecurrent_of_omegaSet_subset
check ExpEscape_Visits    ExpEscape_Lemmas lemma_5_4_ii      ergodic_of_compact_visits
check ExpEscape_Omega     ExpEscape_Lemmas lemma_5_3         postSing_subset_omegaSet
check ExpEscape_Dichotomy ExpEscape_Lemmas dichotomy         ergodic_or_nonrecurrent
check ExpEscape_Lemmas    ExpEscape_Lemmas lemma_11_1        exists_orbit_prescribed
check ExpEscape_OtherHeights ExpEscape_Main theorem_A_i_smooth       recurrent_below_height
check ExpEscape_OtherHeights ExpEscape_Main theorem_A_ii_smooth      nonrecurrent_above_height
check ExpEscape_OtherHeights ExpEscape_Main corollary_periodic_below recurrent_below_periodic
check ExpEscape_OtherHeights ExpEscape_Main corollary_periodic_above nonrecurrent_above_periodic

exit $status
