/-
Copyright (c) 2026 Ben Keene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Keene
-/
module

public import Mathlib
public import DetermineA217990CorrectionDimension

/-!
# Determine A217990(20), with a correction at dimension 19: proofs of the statements of record

The statements of `Challenge.lean`, restated verbatim and proved. The definitions they use are
restated in `DetermineA217990CorrectionDimension/Basic.lean`, which this module imports through the
library; each proof is a bridge to the `*_dev` theorem of `Plan.lean`. This module does not import
`Challenge`; the comparator checks that the statements and the definitions they use agree with it.
-/

@[expose] public section

namespace DetermineA217990CorrectionDimension

/-- Upper bound a(19) ≤ 454: every 19 × 19 Boolean matrix A has at most 454 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 454. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 19. -/
theorem num_powers_le_454_of_dim_19 (A : Matrix (Fin 19) (Fin 19) Bool) : numPowers A ≤ 454 :=
  num_powers_le_454_of_dim_19_dev A

/-- The bound a(19) ≤ 454 is attained, by PROOF.md's explicit matrix D_19: the 19 × 19 Boolean matrix `D19` (disjoint directed cycles 0→1→2→0, 3→4→5→6→3, 7→8→9→10→11→7, 12→13→⋯→18→12, plus the single bridge arc 11→12 from the 5-cycle to the 7-cycle) has exactly 454 distinct positive OR-AND powers, |{D19^t : t ≥ 1}| = 454. No hypotheses. In particular some 19 × 19 Boolean matrix has 454 distinct positive powers, so together with num_powers_le_454_of_dim_19 this is a(19) = 454, with the maximum attained by D_19. Renders PROOF.md §8 Proposition 14 (a(19) ≥ 454, proved by exhibiting 454 distinct powers of D_19) with the §9 Theorem, which uses Proposition 13 for the matching upper bound. -/
theorem num_powers_d19_eq_454 : numPowers D19 = 454 :=
  num_powers_d19_eq_454_dev

/-- Upper bound a(20) ≤ 455: every 20 × 20 Boolean matrix A has at most 455 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 455. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 20. -/
theorem num_powers_le_455_of_dim_20 (A : Matrix (Fin 20) (Fin 20) Bool) : numPowers A ≤ 455 :=
  num_powers_le_455_of_dim_20_dev A

/-- The bound a(20) ≤ 455 is attained, by PROOF.md's explicit matrix D_20: the 20 × 20 Boolean matrix `D20` (D_19 on the vertices 0–18 plus one new vertex z = 19 and the single arc 19→7 into the 5-cycle) has exactly 455 distinct positive OR-AND powers, |{D20^t : t ≥ 1}| = 455. No hypotheses. In particular some 20 × 20 Boolean matrix has 455 distinct positive powers, so together with num_powers_le_455_of_dim_20 this is a(20) = 455, with the maximum attained by D_20. Renders PROOF.md §8 Proposition 14 (a(20) ≥ 455, proved by exhibiting 455 distinct powers of D_20) with the §9 Theorem, which uses Proposition 13 for the matching upper bound. -/
theorem num_powers_d20_eq_455 : numPowers D20 = 455 :=
  num_powers_d20_eq_455_dev

end DetermineA217990CorrectionDimension
