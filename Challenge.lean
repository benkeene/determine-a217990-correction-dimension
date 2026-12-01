/-
Copyright (c) 2026 Ben Keene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Keene

Statements of record for the Palomar submission. Imports are Mathlib-only; every statement of record
ends in a deliberate `sorry` (the Comparator convention). Proofs are in `Solution.lean`, which does not
import this file.
-/
module

public import Mathlib

/-!
# Determine A217990(20), with a correction at dimension 19

TODO (author): what the statements say, the conventions they use, and what they do not formalize.
The record section below is generated from `records.yaml` by `conductor package render`; its order is the
order of `comparator.json` and of `formalization.yaml` (`status.main_results`, `alignment.statements`).
-/

@[expose] public section

namespace DetermineA217990CorrectionDimension

-- Definitions used by the statements go here (hand-written; `conductor package render` does not touch them).

-- conductor:records:begin (generated from records.yaml by `conductor package render`; edit records.yaml, not this region)

/-- Upper bound a(19) ≤ 454: every 19 × 19 Boolean matrix A has at most 454 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 454. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 19. -/
theorem num_powers_le_454_of_dim_19 (A : Matrix (Fin 19) (Fin 19) Bool) : numPowers A ≤ 454 := by
  sorry

/-- The bound a(19) ≤ 454 is attained, by PROOF.md's explicit matrix D_19: the 19 × 19 Boolean matrix `D19` (disjoint directed cycles 0→1→2→0, 3→4→5→6→3, 7→8→9→10→11→7, 12→13→⋯→18→12, plus the single bridge arc 11→12 from the 5-cycle to the 7-cycle) has exactly 454 distinct positive OR-AND powers, |{D19^t : t ≥ 1}| = 454. No hypotheses. In particular some 19 × 19 Boolean matrix has 454 distinct positive powers, so together with num_powers_le_454_of_dim_19 this is a(19) = 454, with the maximum attained by D_19. Renders PROOF.md §8 Proposition 14 (a(19) ≥ 454, proved by computing N(D_19) = 454) with the §9 Theorem ("the maximum is attained by D_19"). -/
theorem num_powers_d19_eq_454 : numPowers D19 = 454 := by
  sorry

/-- Upper bound a(20) ≤ 455: every 20 × 20 Boolean matrix A has at most 455 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 455. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 20. -/
theorem num_powers_le_455_of_dim_20 (A : Matrix (Fin 20) (Fin 20) Bool) : numPowers A ≤ 455 := by
  sorry

/-- The bound a(20) ≤ 455 is attained, by PROOF.md's explicit matrix D_20: the 20 × 20 Boolean matrix `D20` (D_19 on the vertices 0–18 plus one new vertex z = 19 and the single arc 19→7 into the 5-cycle) has exactly 455 distinct positive OR-AND powers, |{D20^t : t ≥ 1}| = 455. No hypotheses. In particular some 20 × 20 Boolean matrix has 455 distinct positive powers, so together with num_powers_le_455_of_dim_20 this is a(20) = 455, with the maximum attained by D_20. Renders PROOF.md §8 Proposition 14 (a(20) ≥ 455, proved by computing N(D_20) = 455) with the §9 Theorem ("the maximum is attained by D_20"). -/
theorem num_powers_d20_eq_455 : numPowers D20 = 455 := by
  sorry

-- conductor:records:end

end DetermineA217990CorrectionDimension
