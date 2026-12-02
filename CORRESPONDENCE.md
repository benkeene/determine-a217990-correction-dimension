# Correspondence: informal statements ↔ formal statements

Status: the four statements of record of §2 (a(19) ≤ 454 and a(20) ≤ 455 as bounds over every matrix, N(D_19) = 454 and
N(D_20) = 455 for the explicit witnesses) are proved in `Solution.lean`. The verdict row of §8 gives the judged commit, the outcome and the axioms of
each record, and the other rows of §8 give the commands run at that commit with their outputs. §8 has no row for the comparator of `comparator.json`: it was NOT RUN.

## 1. Informal statements and status

Lab claim `claim_0005`, status at the start of run `2026-12-01_determine-a217990-correction-dimension`: VERIFIED.

- `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19` (record, PROOF.md §7 Proposition 13 (n = 19)): Upper bound a(19) ≤ 454: every 19 × 19 Boolean matrix A has at most 454 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 454. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 19.
- `DetermineA217990CorrectionDimension.num_powers_d19_eq_454` (record, PROOF.md §8 Proposition 14 and §9 Theorem (n = 19)): The bound a(19) ≤ 454 is attained, by PROOF.md's explicit matrix D_19: the 19 × 19 Boolean matrix `D19` (disjoint directed cycles 0→1→2→0, 3→4→5→6→3, 7→8→9→10→11→7, 12→13→⋯→18→12, plus the single bridge arc 11→12 from the 5-cycle to the 7-cycle) has exactly 454 distinct positive OR-AND powers, |{D19^t : t ≥ 1}| = 454. No hypotheses. In particular some 19 × 19 Boolean matrix has 454 distinct positive powers, so together with num_powers_le_454_of_dim_19 this is a(19) = 454, with the maximum attained by D_19. Renders PROOF.md §8 Proposition 14 (a(19) ≥ 454, proved by exhibiting 454 distinct powers of D_19) with the §9 Theorem, which uses Proposition 13 for the matching upper bound.
- `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20` (record, PROOF.md §7 Proposition 13 (n = 20)): Upper bound a(20) ≤ 455: every 20 × 20 Boolean matrix A has at most 455 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 455. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 20.
- `DetermineA217990CorrectionDimension.num_powers_d20_eq_455` (record, PROOF.md §8 Proposition 14 and §9 Theorem (n = 20)): The bound a(20) ≤ 455 is attained, by PROOF.md's explicit matrix D_20: the 20 × 20 Boolean matrix `D20` (D_19 on the vertices 0–18 plus one new vertex z = 19 and the single arc 19→7 into the 5-cycle) has exactly 455 distinct positive OR-AND powers, |{D20^t : t ≥ 1}| = 455. No hypotheses. In particular some 20 × 20 Boolean matrix has 455 distinct positive powers, so together with num_powers_le_455_of_dim_20 this is a(20) = 455, with the maximum attained by D_20. Renders PROOF.md §8 Proposition 14 (a(20) ≥ 455, proved by exhibiting 455 distinct powers of D_20) with the §9 Theorem, which uses Proposition 13 for the matching upper bound.

## 2. Statements of record

`records.yaml` lists the statements of record in order. `conductor package render` renders the record
section of `Challenge.lean`, the record names in `comparator.json`, and `status.main_results` and the
order of `alignment.statements` in `formalization.yaml`; it keeps existing alignment entries whose Lean
names match. `conductor package check` checks that the records agree across these files, including the
Challenge docstrings and the theorem signatures in `Challenge.lean` and `Solution.lean`, and fails when
they differ. It checks that these files agree with each other, nothing more.

### DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19 (record)

Informal (PROOF.md §7 Proposition 13 (n = 19)): Upper bound a(19) ≤ 454: every 19 × 19 Boolean matrix A has at most 454 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 454. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 19.

Lean statement (Challenge.lean):

```lean
theorem num_powers_le_454_of_dim_19 (A : Matrix (Fin 19) (Fin 19) Bool) : numPowers A ≤ 454
```

Proved in Solution.lean from: `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19_dev`

Informal ↔ formal argument: The informal carrier {0,1}^{19×19} is the type `Matrix (Fin 19) (Fin 19) Bool`, with `true` for 1 and `false` for 0, and the single explicit argument `A` ranges over all of it, so "no hypotheses on A" is rendered by the absence of any hypothesis. The quantity |{A^t : t ≥ 1}| is `numPowers A`, defined as `Set.ncard (powerSet A)`, where `powerSet A = {B | ∃ t, 1 ≤ t ∧ boolPow A t = B}` excludes the exponent 0 exactly as the informal set does, and `boolPow` iterates the hand-written OR-AND product `boolMul` (`(boolMul A B) i j = decide (∃ k, A i k = true ∧ B k j = true)`), not Mathlib's `*` on `Matrix _ _ Bool`, which would be the product over GF(2). The recursion `boolPow A (t + 1) = boolMul (boolPow A t) A` fixes one bracketing; the development proves `Plan.boolMul_assoc` and `Plan.boolPow_add`, so it is the power in the usual sense. Since `powerSet A` lies in a finite type, `ncard` is its true cardinality and never the value 0 that `ncard` takes on infinite sets. The informal a(19) ≤ 454 is a bound on a maximum over all A, which is equivalent to the bound for each A, and that per-matrix form is what `numPowers A ≤ 454` (in ℕ) states. Solution.lean proves the record by `num_powers_le_454_of_dim_19_dev A`, which is `Plan.upper_bound (Or.inl rfl)`, the Lean form of PROOF.md Proposition 13 for n ∈ {19, 20} stated as `numPowers A ≤ n + 435`; its proof splits on `cyclePeriod A = 420` (Lemma 7 as `Plan.structural_count` with Proposition 10 as `Plan.threshold_420`) and otherwise on the period ranges of Lemma 8(b) (`Plan.other_period_count` for Proposition 11, `Plan.small_period_count` for Proposition 12, the latter using the index bound (S) proved in the development as `Plan.general_index_bound`), so the dimension-specific value 19 + 435 = 454 is the informal one.

### DetermineA217990CorrectionDimension.num_powers_d19_eq_454 (record)

Informal (PROOF.md §8 Proposition 14 and §9 Theorem (n = 19)): The bound a(19) ≤ 454 is attained, by PROOF.md's explicit matrix D_19: the 19 × 19 Boolean matrix `D19` (disjoint directed cycles 0→1→2→0, 3→4→5→6→3, 7→8→9→10→11→7, 12→13→⋯→18→12, plus the single bridge arc 11→12 from the 5-cycle to the 7-cycle) has exactly 454 distinct positive OR-AND powers, |{D19^t : t ≥ 1}| = 454. No hypotheses. In particular some 19 × 19 Boolean matrix has 454 distinct positive powers, so together with num_powers_le_454_of_dim_19 this is a(19) = 454, with the maximum attained by D_19. Renders PROOF.md §8 Proposition 14 (a(19) ≥ 454, proved by exhibiting 454 distinct powers of D_19) with the §9 Theorem, which uses Proposition 13 for the matching upper bound.

Lean statement (Challenge.lean):

```lean
theorem num_powers_d19_eq_454 : numPowers D19 = 454
```

Proved in Solution.lean from: `DetermineA217990CorrectionDimension.num_powers_d19_eq_454_dev`

Informal ↔ formal argument: PROOF.md's D_19 is given up to isomorphism (cycles C_3, C_4, C_5 = (u_0 … u_4), C_7 = (v_0 … v_6) and the bridge u_4 → v_0); `D19 : Matrix (Fin 19) (Fin 19) Bool` fixes the labelling u_k = 7 + k, v_k = 12 + k, and its entry `(i, j)` is `decide ((i.val, j.val) ∈ d19Arcs)`, where `d19Arcs` lists exactly the 19 cycle arcs 0→1→2→0, 3→4→5→6→3, 7→8→9→10→11→7, 12→⋯→18→12 and the bridge 11→12, so the matrix has a 1 exactly on these 20 arcs and nowhere else (in particular no loops), matching the informal digraph with arc i→j meaning A_{ij} = 1 (PROOF.md §0). That the labelling does not matter (relabelling conjugates by a permutation matrix and preserves the number of powers) is argued in the docstrings of Challenge.lean and is not a Lean statement; the record is about this one labelled matrix, which is all PROOF.md's §9 Theorem needs. `numPowers D19 = 454` is the informal |{D_19^t : t ≥ 1}| = 454 under the same reading of `numPowers`, `powerSet`, `boolPow` and `boolMul` as in the record `num_powers_le_454_of_dim_19`, and it has no hypotheses because it is a closed statement about a fixed matrix. The existential "some 19 × 19 Boolean matrix has 454 distinct positive powers" and the conclusion a(19) = 454 are not separate Lean statements; they follow from this record with `D19` as the witness together with `num_powers_le_454_of_dim_19`. The development proves the equality as `le_antisymm` of two halves. The lower half is PROOF.md Proposition 14, `Plan.count_of_injective Plan.witness_injective19`, where `witness_injective19` says `boolPow D19` is injective on `Set.Icc 1 454` (the powers A^1, …, A^454 are pairwise distinct); it combines `Plan.witness_residues19` (equal powers have exponents congruent modulo 420) with `Plan.witness_separates19` (D_19^t ≠ D_19^{t+420} for 1 ≤ t ≤ 34), which is PROOF.md's case structure, but the two steps are argued differently: the residues come from the diagonal entries at vertices 0, 3, 7, 12 of all shifted powers D_19^{t+m} (via `Plan.boolPow_add`), not from PROOF.md's cycle-block argument, and the separation is a kernel `decide` over row 7 (vertex u_0) of the bit-row encoded powers, not PROOF.md's choice of offsets c; `Plan.witness_offsets19` (the offset sets c + ⟨5,7⟩ for c ∈ {1, …, 11}) is proved but is not used in this chain. The upper half does not go through Proposition 13 as PROOF.md's §9 does, but through `Plan.periodic_count` (Lemma 1(a)) applied to the private lemma `Plan.periodFrom19 : PeriodFrom D19 35 420`, i.e. D_19^t = D_19^{t+420} for all t ≥ 35, which the development obtains by evaluating the powers of `D19` through a bit-row encoding (`decide +kernel`), giving N(D_19) ≤ 35 + 420 − 1 = 454 directly.

### DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20 (record)

Informal (PROOF.md §7 Proposition 13 (n = 20)): Upper bound a(20) ≤ 455: every 20 × 20 Boolean matrix A has at most 455 distinct positive OR-AND powers, |{A^t : t ≥ 1}| ≤ 455. No hypotheses on A. Renders PROOF.md §7 Proposition 13 (from Propositions 10, 11, 12 and Lemma 8(b)) for n = 20.

Lean statement (Challenge.lean):

```lean
theorem num_powers_le_455_of_dim_20 (A : Matrix (Fin 20) (Fin 20) Bool) : numPowers A ≤ 455
```

Proved in Solution.lean from: `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20_dev`

Informal ↔ formal argument: This record is the n = 20 instance of the same rendering as `num_powers_le_454_of_dim_19`: the carrier {0,1}^{20×20} is `Matrix (Fin 20) (Fin 20) Bool` with `true` for 1, the argument `A` is unrestricted, matching "no hypotheses on A", |{A^t : t ≥ 1}| is `numPowers A = Set.ncard (powerSet A)` with powers taken in the explicit OR-AND product `boolMul` and the exponent 0 excluded, `ncard` is the true cardinality because the set lies in a finite type, and the bound a(20) ≤ 455 on the maximum over all A is stated in its equivalent per-matrix form `numPowers A ≤ 455` in ℕ. Solution.lean proves it by `num_powers_le_455_of_dim_20_dev A`, which is `Plan.upper_bound (Or.inr rfl)`, the same Lean form of PROOF.md Proposition 13 (`numPowers A ≤ n + 435` for n ∈ {19, 20}) instantiated at n = 20, so 20 + 435 = 455; in that proof the case `cyclePeriod A = 420` uses Proposition 10 (`Plan.threshold_420`, T*(D) ≤ n + 16) with Lemma 7, the case 95 ≤ p′ ≠ 420 uses Proposition 11 (`Plan.other_period_count`, N ≤ 443), and the case p′ ≤ 94 uses Proposition 12 (`Plan.small_period_count`) with the index bound (S) proved as `Plan.general_index_bound`, which are exactly the three cases into which PROOF.md's Lemma 8(b) splits n = 20.

### DetermineA217990CorrectionDimension.num_powers_d20_eq_455 (record)

Informal (PROOF.md §8 Proposition 14 and §9 Theorem (n = 20)): The bound a(20) ≤ 455 is attained, by PROOF.md's explicit matrix D_20: the 20 × 20 Boolean matrix `D20` (D_19 on the vertices 0–18 plus one new vertex z = 19 and the single arc 19→7 into the 5-cycle) has exactly 455 distinct positive OR-AND powers, |{D20^t : t ≥ 1}| = 455. No hypotheses. In particular some 20 × 20 Boolean matrix has 455 distinct positive powers, so together with num_powers_le_455_of_dim_20 this is a(20) = 455, with the maximum attained by D_20. Renders PROOF.md §8 Proposition 14 (a(20) ≥ 455, proved by exhibiting 455 distinct powers of D_20) with the §9 Theorem, which uses Proposition 13 for the matching upper bound.

Lean statement (Challenge.lean):

```lean
theorem num_powers_d20_eq_455 : numPowers D20 = 455
```

Proved in Solution.lean from: `DetermineA217990CorrectionDimension.num_powers_d20_eq_455_dev`

Informal ↔ formal argument: PROOF.md's D_20 is D_19 with a new vertex z and the arc z → u_0; `D20 : Matrix (Fin 20) (Fin 20) Bool` has entry `(i, j)` equal to `decide ((i.val, j.val) ∈ d19Arcs ∨ (i.val = 19 ∧ j.val = 7))`, so on the vertices 0–18 it has exactly the 20 arcs of `D19` (with u_0 = 7, u_4 = 11, v_0 = 12), vertex z is 19, and the only extra 1 is the entry (19, 7), the arc z → u_0; row 19 has no other 1 and column 19 has none, so z is a trivial component with a single out-arc into the 5-cycle as in PROOF.md §8. The labelling is a choice, as for `D19`, and its irrelevance is argued in the Challenge.lean docstrings, not stated in Lean. `numPowers D20 = 455` is the informal |{D_20^t : t ≥ 1}| = 455 under the same reading of `numPowers`, `powerSet`, `boolPow` and `boolMul` as in the other records, with no hypotheses because the matrix is fixed; the existential form and a(20) = 455 follow from this record with `D20` as witness together with `num_powers_le_455_of_dim_20`, and are not separate Lean statements. The development proves the equality as `le_antisymm` of `Plan.periodic_count` applied to the private lemma `Plan.periodFrom20 : PeriodFrom D20 36 420` (D_20^t = D_20^{t+420} for t ≥ 36, so N ≤ 36 + 420 − 1 = 455, obtained by evaluating the powers of `D20` in a bit-row encoding with `decide +kernel` rather than through Proposition 13) and `Plan.count_of_injective Plan.witness_injective20`, which gives `455 ≤ numPowers D20`. Its premise `Plan.witness_injective20` states that the first 455 positive powers are pairwise distinct, as shown in the proof of Proposition 14. The injectivity proof combines `Plan.witness_residues20` (equal powers have exponents congruent modulo 420, from the diagonal entries at vertices 0, 3, 7, 12 of all shifted powers, not from PROOF.md's cycle blocks) with `Plan.witness_separates20` (D_20^t ≠ D_20^{t+420} for 1 ≤ t ≤ 35, by a kernel `decide` over row 19, the row of z, of the encoded powers), so PROOF.md's separation by offsets c ∈ {1, …, 12} is not the route taken; `Plan.witness_offsets20` states those offset sets c + ⟨5,7⟩ and is proved, but this chain does not use it. The development also proves `Plan.tail_base : tailMatrix 0 = D19 ∧ tailMatrix 1 = D20`, which identifies `D20` with the l = 1 member of the family of PROOF.md Remark 5.

## 3. Definition audit

`Challenge.lean` imports only Mathlib and makes seven definitions in the namespace `DetermineA217990CorrectionDimension`; `DetermineA217990CorrectionDimension/Basic.lean` restates the same seven definitions with the same bodies, and that is the copy the development and `Solution.lean` use.

`boolMul A B` is the Boolean (OR-AND) product of two `n × n` Boolean matrices: `(boolMul A B) i j = decide (∃ k : Fin n, A i k = true ∧ B k j = true)`, i.e. ⋁ₖ (A_{ik} ∧ B_{kj}). This is the multiplication of the claim. It is written out by hand on purpose: Mathlib's `*` on `Matrix _ _ Bool` adds with Mathlib's additive structure on `Bool`, which is exclusive or, so it computes the product over GF(2) and would be the wrong notion (the docstring gives the example `!![true, true; true, false]` squared, which `*` sends to `!![false, true; true, true]`).

`boolPow A t` is A^t under `boolMul`: `boolPow A 0` is the identity Boolean matrix (`decide (i = j)`) and `boolPow A (t + 1) = boolMul (boolPow A t) A`, so `boolPow A 1 = A`. The identity at 0 is only the base of the recursion. The development proves `Plan.boolMul_assoc` and `Plan.boolPow_add` (A^{r+s} = A^r A^s), so the right-multiplying recursion gives the usual power, and `Plan.walk_univ` relates `boolPow A t x y = true` to the existence of a walk of length exactly t from x to y, which is PROOF.md §0's reading (A^t)_{uv} = 1 iff D has a walk of length t from u to v.

`powerSet A` is `{B | ∃ t : ℕ, 1 ≤ t ∧ boolPow A t = B}`, the set {A^t : t ≥ 1}, i.e. the monogenic semigroup generated by A. Only t ≥ 1 is admitted, as in the claim and in OEIS A217990's |{A^t : t ≥ 1}|; the identity belongs to the set only when it equals some positive power.

`numPowers A` is `(powerSet A).ncard`, the number of distinct positive powers, N(A) in PROOF.md §0. `Set.ncard` gives 0 on infinite sets, but `powerSet A` is a subset of the finite type `Matrix (Fin n) (Fin n) Bool`, so `numPowers A` is its actual cardinality for every `A`. The development proves `Plan.orbit_spec`, which includes `numPowers A = index A + period A - 1` with index and period at least 1, PROOF.md §0's N(A) = k + p − 1.

`d19Arcs : List (ℕ × ℕ)` lists the 20 arcs of PROOF.md's D_19 with one fixed labelling: the cycles 0→1→2→0 (C_3), 3→4→5→6→3 (C_4), 7→8→9→10→11→7 (C_5, u_k = 7 + k), 12→13→⋯→18→12 (C_7, v_k = 12 + k) and the bridge 11→12 (u_4 → v_0). It has no loops and no other arcs. The witness construction in PROOF.md §8 does not fix numerical labels, so the labelling is a choice.

`D19 : Matrix (Fin 19) (Fin 19) Bool` is `fun i j => decide ((i.val, j.val) ∈ d19Arcs)`, the adjacency matrix of D_19 under the convention arc i→j iff A_{ij} = 1 of PROOF.md §0. `D20 : Matrix (Fin 20) (Fin 20) Bool` is `fun i j => decide ((i.val, j.val) ∈ d19Arcs ∨ (i.val = 19 ∧ j.val = 7))`, D_19 on 0–18 with the new vertex z = 19 and the single arc z → u_0 = 19 → 7, PROOF.md §8's D_20. These are the intended notions because Proposition 14 proves the lower bounds by exhibiting distinct positive powers of exactly these digraphs. Proposition 13 supplies the matching upper bounds. The docstrings note that relabelling vertices conjugates by a permutation matrix and leaves the number of powers unchanged; that remark is informal and not a Lean statement.

The informal a(n) = max_{A ∈ {0,1}^{n×n}} |{A^t : t ≥ 1}| is not a Lean definition. Each value is stated as two records: a per-matrix upper bound for every `A`, and the exact value for the named witness, which together say that the maximum exists and equals the stated value.

## 4. Hypotheses and conventions

Natural subtraction. None of the four statements of record contains a subtraction: they are `numPowers A ≤ 454`, `numPowers D19 = 454`, `numPowers A ≤ 455` and `numPowers D20 = 455`, all in ℕ, and `numPowers` is a cardinality, so no truncation can occur in them. In the development truncated subtraction appears in `n - 1` (Wielandt's bound `(n - 1)^2 + 1` and the index bound `index A ≤ (n - 1)^2 + 1`, both under the hypothesis `1 ≤ n`), in `T + q - 1` (`Plan.periodic_count`, under `1 ≤ T` and `1 ≤ q`) and in `index A + period A - 1` (`Plan.orbit_spec`, with both at least 1), so the truncation never applies there either. Where PROOF.md's quantities can be negative the development uses ℤ: `Plan.beta` is `(alpha A K x y : ℤ) - ((K.card : ℤ) - 1)` (commented "Integer subtraction, not truncated subtraction") and `Plan.frobenius` is ℤ-valued, with value −g when no multiple of g is missing; `Plan.skelBound` adds only its `toNat`, PROOF.md's F⁺ = max(F, 0).

Indexing. Vertices of an `n × n` matrix are `Fin n`, i.e. 0, …, n − 1, and rows index the source of an arc: `A i j = true` is the arc i → j. `d19Arcs` names vertices by natural numbers, and `D19`, `D20` compare them with `i.val`, `j.val`. Powers are indexed by ℕ with `boolPow A 0` the identity, and `powerSet` admits only `1 ≤ t`, so exponent indexing starts at 1 as in the claim. The dimensions 19 and 20 are fixed by the types `Fin 19` and `Fin 20`, which also gives the n ≥ 1 that PROOF.md's Lemma 7 needs (it notes that for n = 0 the bound would fail, and the development's `Plan.structural_count` and `Plan.general_index_bound` carry the hypothesis `1 ≤ n`).

Coercions. Boolean entries are `Bool`, with `true` for 1 and `false` for 0, and propositions become entries through `decide`. Among the seven definitions in `Challenge.lean`, only `D19` and `D20` use `.val` to obtain a natural-number vertex label. `numPowers` takes values in ℕ; there are no coercions to ℤ or ℝ in the statements of record. The development coerces ℕ to ℤ in `beta` and `frobenius` as described above.

Universes. The four records and seven definitions introduce no universe parameters. Their data types lie in `Type`, including the product `ℕ × ℕ` used in `d19Arcs`. The theorem conclusions and predicates passed to `decide` lie in `Prop`.

Hypotheses of each statement. `num_powers_le_454_of_dim_19` has one explicit argument `A : Matrix (Fin 19) (Fin 19) Bool` and no hypothesis on it, matching "No hypotheses on A". `num_powers_d19_eq_454` has no arguments and no hypotheses. `num_powers_le_455_of_dim_20` has one explicit argument `A : Matrix (Fin 20) (Fin 20) Bool` and no hypothesis on it. `num_powers_d20_eq_455` has no arguments and no hypotheses. The implicit `{n : ℕ}` of `boolMul`, `boolPow`, `powerSet` and `numPowers` is determined by the matrix type in each statement. No `Fact`, typeclass or decidability assumption is added by the statements: `numPowers` is `noncomputable` and the definitions use `decide` only on propositions whose decidability Lean infers (`∃ k : Fin n`, equality of `Fin n`, list membership of `ℕ × ℕ`).

## 5. Formalized scope and gaps

Formalized as records. The four statements of §2: a(19) ≤ 454 and a(20) ≤ 455 as bounds over every `A`, and N(D_19) = 454 and N(D_20) = 455 for the explicit witnesses. Together they are PROOF.md's §9 Theorem (a(19) = 454, a(20) = 455, attained by D_19 and D_20).

Proved, not a record. `DetermineA217990CorrectionDimension/Plan.lean` proves the following, in the namespace `DetermineA217990CorrectionDimension.Plan`; none of them is a statement of record.

- The steps of PROOF.md's proof: Lemma 1 (`orbit_spec`, `periodic_count`, `count_of_injective`); Wielandt's theorem (W) (`wielandt`: a primitive matrix has all entries `true` from exponent (n − 1)² + 1 on); the index bound (S) stated by Zajac and Jókay (2012), Theorem 1, p. 1331 (citing Schwarz 1974, with the historical Schwarz and Heap–Lynn attributions unchecked at theorem level) (`general_index_bound`: `index A ≤ (n - 1)^2 + 1` for `1 ≤ n`); Lemma 2 (`cyclicity_spec`, `cyclic_classes`, `walk_class_residue`, `primitive_class_block`, `zero_defect_cycle`); Lemma 3 (`alpha_cycle`, `alpha_defect_one`, `alpha_general`); Lemmas 4 and 5 (`frobenius_bound`, `frobenius_product_bound`, `frobenius_table`, `frobenius_one`, `gaps_5_7`); Lemma 6 (`skeleton_decomposition`); Lemma 7 (`structural_periodicity`, `structural_count`: N(A) ≤ T*(D) + p′(D) − 1 and p | p′ for every Boolean matrix with n ≥ 1); the crude bound (7b) (`crude_threshold`); Lemma 8 (`defect_budget`, `possible_periods_20`, `possible_periods_19`); Lemma 9 and Proposition 10 (`profile_420`, `threshold_420`); Proposition 11 (`other_period_count`); Proposition 12 (`small_period_count`); Proposition 13 (`upper_bound`: `numPowers A ≤ n + 435` for n ∈ {19, 20}); Proposition 14 (`witness_injective19`, `witness_injective20`).
- Remark 3, p = p′ for every Boolean matrix of positive dimension: `exact_period : period A = cyclePeriod A` for `1 ≤ n`, with the related results `sharp_small_count` (N(A) ≤ 450 for n = 19, p′ ≤ 130, and N(A) ≤ 452 for n = 20, p′ ≤ 94) and `maximizing_period` (every A with N(A) = n + 435, n ∈ {19, 20}, has p = p′ = 420).
- Remark 4, the classification of the extremizers at n = 19: `extremal19_iff : numPowers A = 454 ↔ Extremal19 A`, where `Extremal19` says that the strong components are directed cycles of sizes 3, 4, 5, 7, that exactly one arc joins the 5-cycle and the 7-cycle (in one direction, none back), and that no walk from the source cycle to the target cycle passes through the 3- or 4-cycle. Its counterexample to dropping (ii) is `detour19_exact` (that matrix has 440 powers, index 21, period 420).
- Remark 2's other extremizer at n = 20: `enlarged20_exact` (`numPowers enlarged20 = 455`, index 36, period 420).
- Remark 4's partial statement at n = 20: `critical_skeleton20`, which says that an A with N(A) = 455 has a skeleton with cyclicities {5, 7}, 13 vertices in its components altogether and β equal to 0 for each active segment at its specified entry and exit vertices.
- Remark 5, the lower bound for every n ≥ 19: `tail_exact`, which says that for every l the matrix `tailMatrix l` of size 19 + l (D_19 plus a path of l new vertices into u_0) has exactly l + 454 powers, index l + 35 and period 420. With `tail_base` (`tailMatrix 0 = D19`, `tailMatrix 1 = D20`) this gives a(n) ≥ n + 435 for every n ≥ 19.

The "Not statements of record" paragraph of Challenge.lean's module docstring lists the same results: Wielandt's bound, the general index bound, p = p′ (Remark 3), the n = 19 classification (Remark 4), the other n = 20 extremizer (Remark 2) and a(n) ≥ n + 435 (Remark 5). It says that they are proved in `DetermineA217990CorrectionDimension/Plan.lean` as auxiliary theorems and are not records, which agrees with the list above. The module docstring of `Plan.lean` says the same of its lemmas.

Informal only. These are not stated in Lean:

- the definition of a(n) as a maximum. With that definition, the records imply the two attained maxima at n = 19 and n = 20, with `D19` and `D20` as witnesses (see §3);
- the invariance of the number of powers under relabelling the vertices, which the module docstring of `Challenge.lean` and the docstring of `D19` explain in prose;
- Remark 1's conditional statement about a published table that might list a different value for n = 19 (PROOF.md says the OEIS entry was not consulted);
- Remark 2's suggestion that the method extends to other n.

Exclusions. No value of a(n) for n other than 19 and 20 is stated or proved. In particular, PROOF.md leaves undecided whether a(n) = n + 435 for any n ≥ 21. Proposition 12's use of (S) fails there. `tail_exact` gives the exact count for the explicit family and hence a lower bound on the maximum at those orders. The classification of the extremizers at n = 20 is not completed in PROOF.md, and the development proves necessary conditions including `maximizing_period` and `critical_skeleton20`. The attainment records name D_19 and D_20 as extremizers and do not claim that they are the only ones.

A route to stronger records. Several proved results could become statements of record over the same definitions. `extremal19_iff` would make the record for n = 19 a classification, and not only an example of an extremizer. `exact_period` applies to every Boolean matrix of positive dimension. `tail_exact` would give a(n) ≥ n + 435 for all n ≥ 19, stated for instance as: for every n ≥ 19 some `Matrix (Fin n) (Fin n) Bool` has `numPowers = n + 435`. This would need only a cast along 19 + l = n. The proposed existential statement can be written with the present Challenge definitions. Its proof can use `tailMatrix` and `tail_exact` in the development. Promoting the period identity or the classification would also require exposing the definitions used in those statements, including `Extremal19` for the classification.

## 6. Toolchain

`lean-toolchain`: `leanprover/lean4:v4.35.0-rc3`; Mathlib `v4.35.0-rc3 (c55e6e786f49471c72fbddbec5415808896aec1e)`. Never commit `.lake`.

## 7. Provenance

The table names the job and commit that supplied the body of each development target closed in run `2026-12-01_determine-a217990-correction-dimension`,
with the model and round where there is one. Rows for statements of record name the jobs that materialized the `Solution.lean` bridges. `conductor formalize correspondence`
generates the table from the run record (`run.json`, `plan/plan_map.json`), which is not part of this repository; edit the run, not this table.

<!-- conductor:provenance:begin -->
| declaration | model | job id | round | commit |
|---|---|---|---|---|
| `DetermineA217990CorrectionDimension.Plan.WalkIn` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.components` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.Active` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.cyclicity` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.cyclePeriod` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.PeriodFrom` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.period` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.index` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.Primitive` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.boolMul_assoc` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.boolPow_add` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.walk_univ` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.walk_append` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.orbit_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.periodic_count` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.count_of_injective` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.wielandt` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.general_index_bound` | GPT-6 Astra (high) | determinea217990correctiondimens/20261202T000605_lean-prover-astra-general-index-bound-high-r1 | 1 | 0258ee4b6e4a |
| `DetermineA217990CorrectionDimension.Plan.components_partition` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.component_convex` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.trivial_component` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.cyclicity_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.ClassMap` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.cyclic_classes` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.walk_class_residue` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.primitive_class_block` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.IsCycle` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.zero_defect_cycle` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.alpha` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.beta` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.alpha_exists` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.alpha_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.alpha_cycle` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.alpha_defect_one` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.alpha_general` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.cyclePeriod_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.Generated` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.generated_iff_sum` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.residue_representatives` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius_bound` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius_singleton` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius_product_bound` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius_table` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.frobenius_one` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.gaps_5_7` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.Skeleton` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.Realizes` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skelGenerators` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skelBound` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.threshold` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skeleton_decomposition` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skeletons_finite` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skeleton_size` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skeleton_bound_identity` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.threshold_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.skeleton_eventual` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.structural_periodicity` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.structural_count` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.profile` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.defectCost` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.primeWeight` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.profile_spec` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.crude_threshold` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.weight_budget` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.defect_budget` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.possible_periods_20` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.possible_periods_19` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.profile_420` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.threshold_420` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.component_budget` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.other_period_arithmetic` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.other_period_count` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.small_period_count` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.upper_bound` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.witness_residues19` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_residues20` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_offsets19` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_offsets20` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_separates19` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_separates20` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_injective19` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.witness_injective20` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.finite_closed_gcd` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.closed_eventually` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.exact_period` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.tailMatrix` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.tail_base` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.tail_cycle_period` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.tail_threshold` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.tail_critical_gap` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.tail_exact` | Claude Opus 5.5 (high) | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.sharp_small_count` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.maximizing_period` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.Extremal19` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.extremal19_necessity` | GPT-6 Astra (high) [closed by sync@a5631e11abdc; the declaration has no sorry from this job's commit on] | determinea217990correctiondimens/20261201T233759_lean-prover-astra-extremal19-necessity-high-r1 | 1 | a5631e11abdc |
| `DetermineA217990CorrectionDimension.Plan.extremal19_sufficiency` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.extremal19_iff` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.Plan.enlarged20` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.enlarged20_language` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.enlarged20_period` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.enlarged20_exact` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.detour19` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.detour19_period` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.detour19_periodicity` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.detour19_gap` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.detour19_exact` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.Plan.critical_skeleton20` | GPT-6 Astra (xhigh) | determinea217990correctiondimens/20261201T231422_lean-prover-astra-critical-skeleton20-xhigh-r1 | 1 | 6a529e6ae79e |
| `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19_dev` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.num_powers_d19_eq_454_dev` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20_dev` | Claude Opus 5.5 (high) [closed by sync@6a529e6ae79e; the declaration has no sorry from this job's commit on] | opus-A-r1-s3 | 1 | f112eae3e390 |
| `DetermineA217990CorrectionDimension.num_powers_d20_eq_455_dev` | Claude Opus 5.5 (high) | opus-A-r1-s1 | 1 | cfb5916e0c99 |
| `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19` (statement of record; Solution.lean bridge) | plan materialization (see plan/plan_map.json) | determinea217990correctiondimens/20261201T141634_planner-planner-claim-0005, determinea217990correctiondimens/20261201T143016_planner-planner-claim-0005-2, plan-materialize-1 | — | ef14b34d87e3 |
| `DetermineA217990CorrectionDimension.num_powers_d19_eq_454` (statement of record; Solution.lean bridge) | plan materialization (see plan/plan_map.json) | determinea217990correctiondimens/20261201T141634_planner-planner-claim-0005, determinea217990correctiondimens/20261201T143016_planner-planner-claim-0005-2, plan-materialize-1 | — | ef14b34d87e3 |
| `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20` (statement of record; Solution.lean bridge) | plan materialization (see plan/plan_map.json) | determinea217990correctiondimens/20261201T141634_planner-planner-claim-0005, determinea217990correctiondimens/20261201T143016_planner-planner-claim-0005-2, plan-materialize-1 | — | ef14b34d87e3 |
| `DetermineA217990CorrectionDimension.num_powers_d20_eq_455` (statement of record; Solution.lean bridge) | plan materialization (see plan/plan_map.json) | determinea217990correctiondimens/20261201T141634_planner-planner-claim-0005, determinea217990correctiondimens/20261201T143016_planner-planner-claim-0005-2, plan-materialize-1 | — | ef14b34d87e3 |
<!-- conductor:provenance:end -->

## 8. Build and audit record

Every row except the verdict row names a command that was run, the commit it ran on, and what came back. The output cell of a
command that ran starts with its exit code. The rest of the cell is one of three things, and the cell shows which:

- the decisive text of the command's output (not the whole output; for Lean's JSON diagnostics, the message text),
  or `(no output)` for an empty stream, followed, where one was kept, by the quote file it was copied from;
- in square brackets, a description of an output too large to quote: its size, its sha256 and where it was kept;
- for a row whose command cell reads "(no command: the judge's verdict file)", a summary of fields of the
  verdict file that conductor's judge wrote for that round after it ran the commands of the rows at the same
  commit. That cell is a summary of a JSON file, not a quotation, and the row is not a command.

No row describes an outcome that is not in the output or file it names; a check that has no row here
was not run.

The table shows the latest judgment available when this file was generated and the source check on the commit
it was generated from; earlier versions of the table are in this file's git history.
The commit of a row is the commit the check ran on; a later commit that changes no Lean source, lakefile,
toolchain or manifest has the same Lean inputs. The rows record what was run on the machine that produced this
repository; they are a record, not a recipe. `<judge-dir>` stands for the judge's working directory on that
machine, and the quote files named with their sha256 were kept there; neither is part of this repository. To
check the repository yourself, run `lake build` and the comparator configuration `comparator.json` at the commit
you have.

| date | command | commit | output |
|---|---|---|---|
| 2026-12-02 | `lake build` (lake build) | 64868fc9beec | exit code 0: Build completed successfully (8966 jobs). (quote `003-lake-build.txt` sha256 8a06faae5376d0d1c6c76c5d6a271ea656293c0f28a7c9d3c85df6606c6f72e6) |
| 2026-12-02 | `lake build Challenge DetermineA217990CorrectionDimension DetermineA217990CorrectionDimension.Basic DetermineA217990CorrectionDimension.Plan Solution` (lake build) | 64868fc9beec | exit code 0: Build completed successfully (8966 jobs). (quote `004-lake-build-modules.txt` sha256 bec517a503937f404a3967c943bf20a89534d358b66b73de97ebdf7c9c7035a3) |
| 2026-12-02 | `lake env lean --json <judge-dir>/audit/job/sweep-solution.lean` (AxiomAudit (axiom sweep)) | 64868fc9beec | exit code 0: SWEEP 368 constants checked, 0 flagged (quote `005-sweep-solution.txt` sha256 9f8a09ff121b7b74849cef92c29bf406dbb2a05bcb929d1ae432580ee3dd97d8) |
| 2026-12-02 | `lake env lean --json <judge-dir>/audit/job/sweep-challenge.lean` (AxiomAudit (axiom sweep)) | 64868fc9beec | exit code 0: BAD_AXIOMS DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19 in Challenge : [sorryAx] ⏎ BAD_AXIOMS DetermineA217990CorrectionDimension.num_powers_d20_eq_455 in Challenge : [sorryAx] ⏎ BAD_AXIOMS DetermineA217990CorrectionDimension.num_powers_d19_eq_454 in Challenge : [sorryAx] ⏎ BAD_AXIOMS DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20 in Challenge : [sorryAx] ⏎ SWEEP 12 constants checked, 4 flagged (expected: the record bodies of Challenge.lean are deliberate `sorry`) (quote `006-sweep-challenge.txt` sha256 41fa2604454f3704b7247b076fc1162b34ffdd152f7063588e8c77764443e2df) |
| 2026-12-02 | `lake env leanchecker Solution` (leanchecker) | 64868fc9beec | exit code 0: (no output) (quote `009-leanchecker-Solution.txt` sha256 6a6aef2f86c5219bbdecd9f912ae618425ffefaa2809ccc686ed9afdb07803e7) |
| 2026-12-02 | `lake env leanchecker Challenge` (leanchecker) | 64868fc9beec | exit code 0: (no output) (quote `007-leanchecker-Challenge.txt` sha256 f32f317b566db9db67bfa3b6512b8fad607663e32ccc310622edaa88e917d9cc) |
| 2026-12-02 | `lake env leanchecker DetermineA217990CorrectionDimension.Basic` (leanchecker) | 64868fc9beec | exit code 0: (no output) (quote `008-leanchecker-DetermineA217990CorrectionDimension.Basic.txt` sha256 72ed35c3bdd2178e7b8b9b2ce029b0d120bdeb2421df275125174356bea7f71d) |
| 2026-12-02 | `lake env leanchecker DetermineA217990CorrectionDimension.Plan` (leanchecker) | 64868fc9beec | exit code 0: (no output) (quote `010-leanchecker-DetermineA217990CorrectionDimension.Plan.txt` sha256 2da95a26e9a0e9f2852b8bbaf80fd71a7b0a44a6667f23a11db67c071c461046) |
| 2026-12-02 | `lake build --no-build Challenge Solution` (statement fidelity (Challenge = Solution)) | 64868fc9beec | exit code 0: All targets up-to-date (8965 jobs). (quote `013-fidelity.txt` sha256 76b22b3f824c278ce187e443a498e1eef662ea722d89a5ab26c9ac4f4e712611) |
| 2026-12-02 | `lake env leanexport Challenge -- Quot Quot.mk Quot.lift Quot.ind DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19 DetermineA217990CorrectionDimension.num_powers_d19_eq_454 DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20 DetermineA217990CorrectionDimension.num_powers_d20_eq_455 propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam` (statement fidelity (Challenge = Solution)) | 64868fc9beec | exit code 0: [23638997 bytes, sha256 a075c44b9937a988f701af0de1ca8c5f3aa8c83345d0ab782528013938b42203, kept at <judge-dir>/audit/job/fidelity/challenge.ndjson] (quote `014-fidelity.txt` sha256 068ae9f50c301d6dc669ae34a0f431d9a8f94033d4fc698abbc73040515f60fd) |
| 2026-12-02 | `lake env leanexport Solution -- Quot Quot.mk Quot.lift Quot.ind DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19 DetermineA217990CorrectionDimension.num_powers_d19_eq_454 DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20 DetermineA217990CorrectionDimension.num_powers_d20_eq_455 propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam` (statement fidelity (Challenge = Solution)) | 64868fc9beec | exit code 0: [75586330 bytes, sha256 8e086f36c760ecef8d72c4971350d65f347be2320ecae55ccc7fb3c2c57d309b, kept at <judge-dir>/audit/job/fidelity/solution.ndjson] (quote `015-fidelity.txt` sha256 c2a651c9c6c74e6497c6b0d1addbbd280f1fd4997864b4ffd9f84ba6567ea0a0) |
| 2026-12-02 | `lake env lean --run <judge-dir>/audit/job/fidelity/Fidelity.lean <judge-dir>/audit/job/fidelity/fidelity-config.json` (statement fidelity (Challenge = Solution)) | 64868fc9beec | exit code 0: {"challenge_constants":6691,"detail":"","fidelity":"EQUAL","records":4,"solution_constants":14125,"stage":"done"} (quote `016-fidelity.txt` sha256 e22236005c4c87ce74fce64e08a47feb11218b4a7191b89e0be8aef654c78169) |
| 2026-12-02 | (no command: the judge's verdict file) (round-10 verdict, per-record axioms) | 64868fc9beec | overall RECORDS_PROVED: DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19: clean, axioms [propext, Classical.choice, Quot.sound] ⏎ DetermineA217990CorrectionDimension.num_powers_d19_eq_454: clean, axioms [propext, Classical.choice, Quot.sound] ⏎ DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20: clean, axioms [propext, Classical.choice, Quot.sound] ⏎ DetermineA217990CorrectionDimension.num_powers_d20_eq_455: clean, axioms [propext, Classical.choice, Quot.sound] (verdict `round-10.verdict.json` sha256 prefix 2a2ed646f2bc) |
| 2026-12-02 | `python3 -I scripts/check-lean-sources.py` (check-lean-sources) | 05a831e878e0 | exit code 0: Lean source requirements satisfied |

## 9. Independent statement reconstruction

- `statement-recon-claim-0005` (determinea217990correctiondimens/20261202T010620_statement-recon-statement-recon-claim-0005): transcript sha256 prefix `ee84fe36b46b7b6b`, isolation_mode `instruction-only`, status completed.
- `statement-recon-claim-0005-2` (determinea217990correctiondimens/20261202T071622_statement-recon-statement-recon-claim-0005-2): transcript sha256 prefix `64d842bd80f0279e`, isolation_mode `instruction-only`, status completed.
- `statement-recon-claim-0005-3` (determinea217990correctiondimens/20261202T083919_statement-recon-statement-recon-claim-0005-3): transcript sha256 prefix `8743e820e8363368`, isolation_mode `instruction-only`, status completed.
- `statement-recon-claim-0005-4` (determinea217990correctiondimens/20261202T112902_statement-recon-statement-recon-claim-0005-4): transcript sha256 prefix `13a9e7507f886a79`, isolation_mode `instruction-only`, status completed.

Comparison of `statement-recon-claim-0005-4` with the statements of record, made at commit `64868fc9beec` (run `review/recon.json`, transcript sha256 prefix `13a9e7507f886a79`, statement sha256 prefix `ee4c81f4fb08a474`, isolation breach False):
- `DetermineA217990CorrectionDimension.num_powers_le_454_of_dim_19`: AGREES
- `DetermineA217990CorrectionDimension.num_powers_d19_eq_454`: AGREES
- `DetermineA217990CorrectionDimension.num_powers_le_455_of_dim_20`: AGREES
- `DetermineA217990CorrectionDimension.num_powers_d20_eq_455`: AGREES

Lean check of the reconstruction's equivalence with the statements of record: NOT RUN (not built in conductor v1). The comparison above was made by a model.

## 10. Source provenance

Generated from the conductor template; Palomar scripts in `scripts/` (see `scripts/README.md`).

