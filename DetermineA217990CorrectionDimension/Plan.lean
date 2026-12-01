/-
Copyright (c) 2026 Ben Keene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Keene
-/
module

public import DetermineA217990CorrectionDimension.Basic

/-!
# Determine A217990(20), with a correction at dimension 19: the Lean plan

The planner's development: definitions and lemmas of `docs/PROOF.md`, with `sorry` bodies, and the
statements of record restated as `*_dev` theorems. `Solution.lean` bridges each record to its
`*_dev` counterpart.
-/

@[expose] public section

namespace DetermineA217990CorrectionDimension

namespace Plan

attribute [local instance] Classical.propDecidable

-- PROOF 64-75. Zero-length walks are allowed; all vertices lie in K.
def WalkIn {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) (x y : Fin n) (t : ℕ) : Prop := by sorry

-- PROOF 72-75. Finite sets of vertices of maximal SCCs, including isolated vertices.
noncomputable def components {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Finset (Finset (Fin n)) := by sorry

-- PROOF 72-75. A positive closed internal walk exists.
def Active {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) : Prop := by sorry

-- PROOF 73-75. Gcd of positive internal closed-walk lengths at most card K.
noncomputable def cyclicity {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) : ℕ := by sorry

-- PROOF 74-75. Lcm over active components; empty lcm is 1.
noncomputable def cyclePeriod {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ℕ := by sorry

-- PROOF 68-70,83. Equality of powers at all t at least T.
def PeriodFrom {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (T q : ℕ) :
    Prop := by sorry

-- PROOF 68-70. Least positive eventual period, then its least positive onset.
noncomputable def period {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ℕ := by sorry
noncomputable def index {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ℕ := by sorry

-- PROOF 13-16. Strong connectivity, a positive closed walk, and cyclicity one.
def Primitive {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : Prop := by sorry

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
variable {K : Finset (Fin n)} {x y : Fin n}

-- PROOF 64-70.
theorem boolMul_assoc (A B C : Matrix (Fin n) (Fin n) Bool) :
    boolMul (boolMul A B) C = boolMul A (boolMul B C) := by sorry
theorem boolPow_add (A : Matrix (Fin n) (Fin n) Bool) (r s : ℕ) :
    boolPow A (r + s) = boolMul (boolPow A r) (boolPow A s) := by sorry
theorem walk_univ (t : ℕ) :
    WalkIn A Finset.univ x y t ↔ boolPow A t x y = true := by sorry
theorem walk_append {z : Fin n} {r s : ℕ}
    (h : WalkIn A K x y r) (h2 : WalkIn A K y z s) :
    WalkIn A K x z (r + s) := by sorry
theorem orbit_spec (A : Matrix (Fin n) (Fin n) Bool) :
    1 ≤ index A ∧ 1 ≤ period A ∧ PeriodFrom A (index A) (period A) ∧
    Set.InjOn (boolPow A) (Set.Icc 1 (index A + period A - 1)) ∧
    numPowers A = index A + period A - 1 ∧
    (∀ T q, 1 ≤ T → 1 ≤ q → PeriodFrom A T q → index A ≤ T ∧ period A ∣ q) := by sorry

-- PROOF 83-87.
theorem periodic_count {T q : ℕ} (hT : 1 ≤ T) (hq : 1 ≤ q)
    (h : PeriodFrom A T q) : numPowers A ≤ T + q - 1 := by sorry

-- PROOF 408-410. A finite injection into the set of positive powers.
theorem count_of_injective {b : ℕ}
    (h : Set.InjOn (boolPow A) (Set.Icc 1 b)) : b ≤ numPowers A := by sorry

-- PROOF 13-19. External inputs, to be proved, not assumed.
theorem wielandt (hn : 1 ≤ n) (h : Primitive A) {t : ℕ}
    (ht : (n - 1)^2 + 1 ≤ t) : ∀ x y, boolPow A t x y = true := by sorry
theorem general_index_bound (hn : 1 ≤ n) :
    index A ≤ (n - 1)^2 + 1 := by sorry

-- PROOF 72-75,198-210.
theorem components_partition :
    (∀ K ∈ components A, K.Nonempty) ∧
    (∀ K ∈ components A, ∀ L ∈ components A, K ≠ L → Disjoint K L) ∧
    (components A).biUnion id = Finset.univ := by sorry
theorem component_convex (hK : K ∈ components A) (hx : x ∈ K) (hy : y ∈ K)
    (t : ℕ) : WalkIn A Finset.univ x y t ↔ WalkIn A K x y t := by sorry
theorem trivial_component (hK : K ∈ components A) (h : ¬ Active A K) :
    K.card = 1 ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ t,
      WalkIn A K x y t ↔ x = y ∧ t = 0 := by sorry

-- PROOF 93-116. Universal property of the gcd at every vertex.
theorem cyclicity_spec (hK : K ∈ components A) (h : Active A K) :
    1 ≤ cyclicity A K ∧ cyclicity A K ≤ K.card ∧
    ∀ x ∈ K, ∀ q : ℕ, q ∣ cyclicity A K ↔
      ∀ t, 0 < t → WalkIn A K x x t → q ∣ t := by sorry

-- PROOF 96-114. Nonempty cyclic classes, bounded labels and arc increment.
def ClassMap (A : Matrix (Fin n) (Fin n) Bool) (K : Finset (Fin n))
    (c : Fin n → ℕ) : Prop := by sorry
theorem cyclic_classes (hK : K ∈ components A) (h : Active A K) :
    ∃ c : Fin n → ℕ, ClassMap A K c := by sorry
theorem walk_class_residue {c : Fin n → ℕ} (hc : ClassMap A K c)
    {t : ℕ} (h : WalkIn A K x y t) :
    Nat.ModEq (cyclicity A K) (c x + t) (c y) := by sorry

-- PROOF 99-114,143-147. The class block is reindexed by Fin m.
theorem primitive_class_block (hK : K ∈ components A) (h : Active A K)
    {c : Fin n → ℕ} (hc : ClassMap A K c) {i : ℕ} (hi : i < cyclicity A K) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n) (B : Matrix (Fin m) (Fin m) Bool),
      1 ≤ m ∧ m ≤ K.card - cyclicity A K + 1 ∧
      Set.range e = {x | x ∈ K ∧ c x = i} ∧ Primitive B ∧
      ∀ a b q, boolPow B q a b = true ↔
        WalkIn A K (e a) (e b) (cyclicity A K * q) := by sorry

-- PROOF 101-116. Induced directed cycle: an enumeration, exactly successor arcs.
def IsCycle (A : Matrix (Fin n) (Fin n) Bool) (K : Finset (Fin n)) :
    Prop := by sorry
theorem zero_defect_cycle (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K) : IsCycle A K := by sorry

-- PROOF 118-123. Least start of a full cyclicity arithmetic progression.
noncomputable def alpha (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) (x y : Fin n) : ℕ := by sorry
-- PROOF 121. Integer subtraction, not truncated subtraction.
noncomputable def beta (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) (x y : Fin n) : ℤ := by sorry
theorem alpha_exists (hK : K ∈ components A) (h : Active A K)
    (hx : x ∈ K) (hy : y ∈ K) :
    ∃ a : ℕ, ∀ q : ℕ, WalkIn A K x y (a + cyclicity A K * q) := by sorry
theorem alpha_spec (hK : K ∈ components A) (h : Active A K)
    (hx : x ∈ K) (hy : y ∈ K) :
    (∀ q, WalkIn A K x y (alpha A K x y + cyclicity A K * q)) ∧
    (∀ a, (∀ q, WalkIn A K x y (a + cyclicity A K * q)) → alpha A K x y ≤ a) ∧
    (∀ t, WalkIn A K x y t → Nat.ModEq (cyclicity A K) t (alpha A K x y)) := by sorry

-- PROOF 125-148.
theorem alpha_cycle (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K) (hx : x ∈ K) (hy : y ∈ K) :
    alpha A K x y ≤ K.card - 1 ∧
    ∀ t, WalkIn A K x y t ↔ ∃ q, t = alpha A K x y + cyclicity A K * q := by sorry
theorem alpha_defect_one (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K + 1) (hd : 2 ≤ cyclicity A K)
    (hx : x ∈ K) (hy : y ∈ K) : alpha A K x y ≤ K.card - 1 := by sorry
theorem alpha_general (hK : K ∈ components A) (h : Active A K)
    (hj : cyclicity A K < K.card) (hx : x ∈ K) (hy : y ∈ K) :
    alpha A K x y ≤ cyclicity A K - 1 +
      cyclicity A K * ((K.card - cyclicity A K)^2 + 1) := by sorry
theorem cyclePeriod_spec :
    1 ≤ cyclePeriod A ∧ ∀ K ∈ components A, Active A K → cyclicity A K ∣ cyclePeriod A := by sorry

-- PROOF 75,154-171. Finset deduplicates generators, not components.
def Generated (S : Finset ℕ) : AddSubmonoid ℕ := by sorry
noncomputable def frobenius (S : Finset ℕ) : ℤ := by sorry
-- PROOF 75,158-167. Coefficients and bounded residue representatives.
theorem generated_iff_sum {S : Finset ℕ} {t : ℕ} :
    t ∈ Generated S ↔ ∃ c : ℕ → ℕ, t = ∑ a ∈ S, c a * a := by sorry
theorem residue_representatives {S : Finset ℕ}
    (hp : ∀ a ∈ S, 0 < a) (hg : S.gcd id = 1) {a b : ℕ}
    (ha : a ∈ S) (hmin : ∀ s ∈ S, a ≤ s) (hmax : ∀ s ∈ S, s ≤ b) :
    ∀ r : Fin a, ∃ t ∈ Generated S, t % a = r.val ∧ t ≤ (a - 1) * b := by sorry
theorem frobenius_bound {S : Finset ℕ} (hS : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < a) (hg : S.gcd id = 1) {a b : ℕ}
    (ha : a ∈ S) (hmin : ∀ s ∈ S, a ≤ s) (hmax : ∀ s ∈ S, s ≤ b)
    {t : ℕ} (ht : ((a : ℤ) - 1) * b - a < t) : t ∈ Generated S := by sorry
theorem frobenius_spec {S : Finset ℕ} (hS : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < a) :
    (∀ t : ℕ, S.gcd id ∣ t → frobenius S < t → t ∈ Generated S) ∧
    (frobenius S < 0 ∨ (frobenius S).toNat ∉ Generated S) := by sorry
theorem frobenius_singleton {d : ℕ} (hd : 0 < d) :
    frobenius {d} = -(d : ℤ) := by sorry
theorem frobenius_product_bound {S : Finset ℕ} (hS : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < a) {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S)
    (hmin : ∀ s ∈ S, a ≤ s) (hmax : ∀ s ∈ S, s ≤ b) :
    frobenius S < (a : ℤ) * b := by sorry

-- PROOF 177-191. Eleven upper bounds in table order; the singleton 1 convention.
theorem frobenius_table :
    frobenius {3,4} ≤ 5 ∧ frobenius {3,5} ≤ 7 ∧ frobenius {3,7} ≤ 11 ∧
    frobenius {4,5} ≤ 11 ∧ frobenius {4,7} ≤ 17 ∧ frobenius {5,7} ≤ 23 ∧
    frobenius {3,4,5} ≤ 2 ∧ frobenius {3,4,7} ≤ 5 ∧
    frobenius {3,5,7} ≤ 4 ∧ frobenius {4,5,7} ≤ 6 ∧
    frobenius {3,4,5,7} ≤ 2 := by sorry
theorem frobenius_one {S : Finset ℕ} (h : 1 ∈ S) :
    frobenius S = -1 := by sorry
theorem gaps_5_7 : 4 ∉ Generated {5,7} ∧ 13 ∉ Generated {5,7} ∧
    23 ∉ Generated {5,7} := by sorry

-- PROOF 198-216. A segment is (component, entrance, exit).
abbrev Segment (n : ℕ) := Finset (Fin n) × (Fin n × Fin n)
def Skeleton (A : Matrix (Fin n) (Fin n) Bool) (s : List (Segment n)) :
    Prop := by sorry
def Realizes (A : Matrix (Fin n) (Fin n) Bool) (s : List (Segment n))
    (x y : Fin n) (t : ℕ) : Prop := by sorry
noncomputable def skelGenerators (A : Matrix (Fin n) (Fin n) Bool)
    (s : List (Segment n)) : Finset ℕ := by sorry
noncomputable def skelBound (A : Matrix (Fin n) (Fin n) Bool)
    (s : List (Segment n)) : ℕ := by sorry
noncomputable def threshold (A : Matrix (Fin n) (Fin n) Bool) : ℕ := by sorry

-- PROOF 198-223.
theorem skeleton_decomposition (t : ℕ) :
    WalkIn A Finset.univ x y t ↔
      ∃ s, Skeleton A s ∧ Realizes A s x y t := by sorry
theorem skeletons_finite : {s | Skeleton A s}.Finite := by sorry
theorem skeleton_size {s : List (Segment n)} (hs : Skeleton A s) :
    (s.map (fun z => z.1.card)).sum +
      ∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card = n := by sorry
theorem skeleton_bound_identity {s : List (Segment n)} (hs : Skeleton A s) :
    (skelBound A s : ℤ) =
      ((s.map (fun z => z.1.card)).sum : ℤ) +
      ((s.filter (fun z => decide (Active A z.1))).map
        (fun z => beta A z.1 z.2.1 z.2.2)).sum +
      max (frobenius (skelGenerators A s)) 0 := by sorry
theorem threshold_spec :
    n ≤ threshold A ∧ ∀ s, Skeleton A s → (skelGenerators A s).Nonempty →
      skelBound A s ≤ threshold A := by sorry

-- PROOF 231-244; also the skeleton-specific form used in 464-477.
theorem skeleton_eventual {s : List (Segment n)} (hs : Skeleton A s)
    (hS : (skelGenerators A s).Nonempty) {t u : ℕ}
    (hu : Realizes A s x y u) (ht : skelBound A s ≤ t)
    (hr : Nat.ModEq ((skelGenerators A s).gcd id) t u) :
    Realizes A s x y t := by sorry
theorem structural_periodicity (hn : 1 ≤ n) :
    PeriodFrom A (threshold A) (cyclePeriod A) := by sorry
theorem structural_count (hn : 1 ≤ n) :
    numPowers A ≤ threshold A + cyclePeriod A - 1 ∧ period A ∣ cyclePeriod A := by sorry

-- PROOF 250-252,258-268. List retains repeated (size,cyclicity) pairs.
noncomputable def profile (A : Matrix (Fin n) (Fin n) Bool) :
    List (ℕ × ℕ) := by sorry
def defectCost (L : List (ℕ × ℕ)) : ℕ := by sorry
def primeWeight (p : ℕ) : ℕ := by sorry
theorem profile_spec :
    (∀ sd ∈ profile A, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1) ∧
    ((profile A).map Prod.fst).sum ≤ n ∧
    (profile A).toFinset.lcm Prod.snd = cyclePeriod A := by sorry
theorem crude_threshold (hn : 1 ≤ n) :
    threshold A ≤ n + defectCost (profile A) + n^2 / 4 := by sorry
theorem weight_budget {L : List (ℕ × ℕ)}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1) :
    primeWeight (L.toFinset.lcm Prod.snd) ≤ (L.map Prod.snd).sum := by sorry
theorem defect_budget (hp : 1 < cyclePeriod A) :
    primeWeight (cyclePeriod A) ≤ n ∧
    ((profile A).map (fun sd => sd.1 - sd.2)).sum ≤ n - primeWeight (cyclePeriod A) := by sorry

-- PROOF 258-286. Finite arithmetic alone.
theorem possible_periods_20 {p : ℕ} (hp : 95 ≤ p) (hw : primeWeight p ≤ 20) :
    p ∈ ({99,105,110,120,126,130,132,140,154,156,165,168,180,210,220,252,280,420} : Finset ℕ) := by sorry
theorem possible_periods_19 {p : ℕ} (hp : 130 < p) (hw : primeWeight p ≤ 19) :
    p ∈ ({132,140,165,168,180,210,420} : Finset ℕ) := by sorry

-- PROOF 292-302. All possible active-component profiles, up to permutation.
theorem profile_420 (hn : n ≤ 20) (hp : cyclePeriod A = 420) :
    19 ≤ n ∧
    ((profile A).Perm [(3,3),(4,4),(5,5),(7,7)] ∨
      (n = 20 ∧ (profile A).Perm [(1,1),(3,3),(4,4),(5,5),(7,7)]) ∨
      (n = 20 ∧ ∃ q ∈ ({3,4,5,7} : Finset ℕ),
        (profile A).Perm ([(3,3),(4,4),(5,5),(7,7)].map
          (fun sd : ℕ × ℕ => (sd.1 + if sd.2 = q then 1 else 0, sd.2))))) := by sorry

-- PROOF 304-328. Components outside a skeleton must still be charged.
theorem threshold_420 (hn : n = 19 ∨ n = 20) (hp : cyclePeriod A = 420) :
    threshold A ≤ n + 16 := by sorry

-- PROOF 337-346. Missing full prime powers must be supplied elsewhere.
theorem component_budget {L : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1)
    (hs : (L.map Prod.fst).sum ≤ n) (hl : L.toFinset.lcm Prod.snd = p)
    {sd : ℕ × ℕ} (hm : sd ∈ L) (hj : sd.2 < sd.1) :
    sd.2 + 1 +
      ∑ q ∈ p.factorization.support.filter
        (fun q => ¬ q ^ p.factorization q ∣ sd.2),
        q ^ p.factorization q ≤ n := by sorry

-- PROOF 334-364. Arithmetic table after the structural estimates.
theorem other_period_arithmetic {L : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1)
    (hs : (L.map Prod.fst).sum ≤ n) (hl : L.toFinset.lcm Prod.snd = p)
    (hr : (n = 20 ∧ 95 ≤ p ∧ p ≠ 420) ∨
      (n = 19 ∧ 130 < p ∧ p ≠ 420)) :
    n + defectCost L + n^2 / 4 + p - 1 ≤ 443 := by sorry
theorem other_period_count
    (hr : (n = 20 ∧ 95 ≤ cyclePeriod A ∧ cyclePeriod A ≠ 420) ∨
      (n = 19 ∧ 130 < cyclePeriod A ∧ cyclePeriod A ≠ 420)) :
    numPowers A ≤ 443 := by sorry
theorem small_period_count
    (hr : (n = 20 ∧ cyclePeriod A ≤ 94) ∨ (n = 19 ∧ cyclePeriod A ≤ 130)) :
    numPowers A ≤ n + 435 := by sorry
theorem upper_bound (hn : n = 19 ∨ n = 20) :
    numPowers A ≤ n + 435 := by sorry

-- PROOF 383-406. Full cycle blocks, and natural nonnegative offsets.
theorem witness_residues19 {t u : ℕ}
    (h : boolPow D19 t = boolPow D19 u) : Nat.ModEq 420 t u := by sorry
theorem witness_residues20 {t u : ℕ}
    (h : boolPow D20 t = boolPow D20 u) : Nat.ModEq 420 t u := by sorry
theorem witness_offsets19 {c : ℕ} (hc : c ∈ Finset.Icc 1 11) :
    ∃ x y : Fin 19, ∀ t,
      boolPow D19 t x y = true ↔ ∃ r ∈ Generated {5,7}, t = c + r := by sorry
theorem witness_offsets20 {c : ℕ} (hc : c ∈ Finset.Icc 1 12) :
    ∃ x y : Fin 20, ∀ t,
      boolPow D20 t x y = true ↔ ∃ r ∈ Generated {5,7}, t = c + r := by sorry
theorem witness_separates19 {t : ℕ} (ht : t ∈ Finset.Icc 1 34) :
    boolPow D19 t ≠ boolPow D19 (t + 420) := by sorry
theorem witness_separates20 {t : ℕ} (ht : t ∈ Finset.Icc 1 35) :
    boolPow D20 t ≠ boolPow D20 (t + 420) := by sorry
theorem witness_injective19 : Set.InjOn (boolPow D19) (Set.Icc 1 454) := by sorry
theorem witness_injective20 : Set.InjOn (boolPow D20) (Set.Icc 1 455) := by sorry

-- PROOF 436-441. Finite generation is an explicit intermediate obligation.
theorem finite_closed_gcd (hK : K ∈ components A) (h : Active A K) (hx : x ∈ K) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S.gcd id = cyclicity A K ∧
      ∀ t ∈ S, 0 < t ∧ WalkIn A K x x t := by sorry
theorem closed_eventually (hK : K ∈ components A) (h : Active A K) (hx : x ∈ K) :
    ∃ T, ∀ t, T ≤ t → (WalkIn A K x x t ↔ cyclicity A K ∣ t) := by sorry
theorem exact_period (hn : 1 ≤ n) : period A = cyclePeriod A := by sorry

-- PROOF 488-501. Labels 0..18 as D19; tail 19,20,..,18+l leading to 7.
def tailMatrix (l : ℕ) : Matrix (Fin (19 + l)) (Fin (19 + l)) Bool := by sorry
theorem tail_base : tailMatrix 0 = D19 ∧ tailMatrix 1 = D20 := by sorry
theorem tail_cycle_period (l : ℕ) : cyclePeriod (tailMatrix l) = 420 := by sorry
theorem tail_threshold (l : ℕ) : threshold (tailMatrix l) ≤ l + 35 := by sorry
theorem tail_critical_gap (l : ℕ) :
    boolPow (tailMatrix l) (l + 34) ≠ boolPow (tailMatrix l) (l + 454) := by sorry
theorem tail_exact (l : ℕ) :
    numPowers (tailMatrix l) = l + 454 ∧
    index (tailMatrix l) = l + 35 ∧ period (tailMatrix l) = 420 := by sorry

-- PROOF 442-445. Sharpened small-period bounds and necessity of period 420.
theorem sharp_small_count
    (hr : (n = 20 ∧ cyclePeriod A ≤ 94) ∨ (n = 19 ∧ cyclePeriod A ≤ 130)) :
    numPowers A ≤ if n = 19 then 450 else 452 := by sorry
theorem maximizing_period (hn : n = 19 ∨ n = 20) (hN : numPowers A = n + 435) :
    period A = 420 ∧ cyclePeriod A = 420 := by sorry

-- PROOF 446-483. Exact condition (i)-(ii), including either bridge orientation.
def Extremal19 (A : Matrix (Fin 19) (Fin 19) Bool) : Prop := by sorry
theorem extremal19_necessity {A : Matrix (Fin 19) (Fin 19) Bool}
    (h : numPowers A = 454) : Extremal19 A := by sorry
theorem extremal19_sufficiency {A : Matrix (Fin 19) (Fin 19) Bool}
    (h : Extremal19 A) : numPowers A = 454 := by sorry
theorem extremal19_iff (A : Matrix (Fin 19) (Fin 19) Bool) :
    numPowers A = 454 ↔ Extremal19 A := by sorry

-- PROOF 429-435. Four cycles, no direct 11-to-12 bridge; add 11-to-19,
-- 19-to-8 and 19-to-12.
def enlarged20 : Matrix (Fin 20) (Fin 20) Bool := by sorry
theorem enlarged20_language (t : ℕ) :
    boolPow enlarged20 t 7 18 = true ↔
      ∃ r ∈ Generated {5,7}, t = 12 + r := by sorry
theorem enlarged20_period : cyclePeriod enlarged20 = 420 := by sorry
theorem enlarged20_exact :
    numPowers enlarged20 = 455 ∧ index enlarged20 = 36 ∧ period enlarged20 = 420 := by sorry

-- PROOF 452-457. D19 plus 11-to-0 and 2-to-12; retain 11-to-12.
def detour19 : Matrix (Fin 19) (Fin 19) Bool := by sorry
theorem detour19_period : cyclePeriod detour19 = 420 := by sorry
theorem detour19_periodicity : PeriodFrom detour19 21 420 := by sorry
theorem detour19_gap : boolPow detour19 20 ≠ boolPow detour19 440 := by sorry
theorem detour19_exact :
    numPowers detour19 = 440 ∧ index detour19 = 21 ∧ period detour19 = 420 := by sorry

-- PROOF 485-487. Necessary condition only; no classification at dimension 20.
theorem critical_skeleton20 {A : Matrix (Fin 20) (Fin 20) Bool}
    (h : numPowers A = 455) :
    ∃ s, Skeleton A s ∧ skelGenerators A s = {5,7} ∧
      (s.map (fun z => z.1.card)).sum = 13 ∧
      ∀ z ∈ s, Active A z.1 → beta A z.1 z.2.1 z.2.2 = 0 := by sorry

end Plan

theorem num_powers_le_454_of_dim_19_dev (A : Matrix (Fin 19) (Fin 19) Bool) : numPowers A ≤ 454 := by
  sorry

theorem num_powers_d19_eq_454_dev : numPowers D19 = 454 := by
  sorry

theorem num_powers_le_455_of_dim_20_dev (A : Matrix (Fin 20) (Fin 20) Bool) : numPowers A ≤ 455 := by
  sorry

theorem num_powers_d20_eq_455_dev : numPowers D20 = 455 := by
  sorry

end DetermineA217990CorrectionDimension
