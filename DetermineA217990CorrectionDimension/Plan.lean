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
    (K : Finset (Fin n)) (x y : Fin n) (t : ℕ) : Prop :=
  ∃ f : ℕ → Fin n, f 0 = x ∧ f t = y ∧ (∀ i ≤ t, f i ∈ K) ∧
    ∀ i < t, A (f i) (f (i + 1)) = true

-- PROOF 72-75. Finite sets of vertices of maximal SCCs, including isolated vertices.
noncomputable def components {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (fun x => Finset.univ.filter
    (fun y => (∃ t, WalkIn A Finset.univ x y t) ∧ ∃ t, WalkIn A Finset.univ y x t))

-- PROOF 72-75. A positive closed internal walk exists.
def Active {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) : Prop :=
  ∃ x t, 0 < t ∧ WalkIn A K x x t

-- PROOF 73-75. Gcd of positive internal closed-walk lengths at most card K.
noncomputable def cyclicity {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) : ℕ :=
  ((Finset.Icc 1 K.card).filter (fun t => ∃ x, WalkIn A K x x t)).gcd id

-- PROOF 74-75. Lcm over active components; empty lcm is 1.
noncomputable def cyclePeriod {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ℕ :=
  ((components A).filter (fun K => Active A K)).lcm (cyclicity A)

-- PROOF 68-70,83. Equality of powers at all t at least T.
def PeriodFrom {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (T q : ℕ) :
    Prop :=
  ∀ t, T ≤ t → boolPow A t = boolPow A (t + q)

-- PROOF 68-70. Least positive eventual period, then its least positive onset.
noncomputable def period {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ℕ :=
  sInf {q | 0 < q ∧ ∃ T, PeriodFrom A T q}
noncomputable def index {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ℕ :=
  sInf {T | 0 < T ∧ PeriodFrom A T (period A)}

-- PROOF 13-16. Strong connectivity, a positive closed walk, and cyclicity one.
def Primitive {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : Prop :=
  (∀ x y, ∃ t, WalkIn A Finset.univ x y t) ∧ Active A Finset.univ ∧
    cyclicity A Finset.univ = 1

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
variable {K : Finset (Fin n)} {x y : Fin n}

-- PROOF 64-70.
theorem boolMul_assoc (A B C : Matrix (Fin n) (Fin n) Bool) :
    boolMul (boolMul A B) C = boolMul A (boolMul B C) := by
  funext i j
  simp only [boolMul, decide_eq_true_eq, decide_eq_decide]
  exact ⟨fun ⟨k, ⟨l, h1, h2⟩, h3⟩ => ⟨l, h1, k, h2, h3⟩,
    fun ⟨l, h1, k, h2, h3⟩ => ⟨k, ⟨l, h1, h2⟩, h3⟩⟩
private theorem boolMul_one {n : ℕ} (B C : Matrix (Fin n) (Fin n) Bool) :
    boolMul B (boolPow C 0) = B := by
  funext i j
  simp only [boolMul, boolPow, decide_eq_true_eq]
  cases h : B i j <;> simp [h]
theorem boolPow_add (A : Matrix (Fin n) (Fin n) Bool) (r s : ℕ) :
    boolPow A (r + s) = boolMul (boolPow A r) (boolPow A s) := by
  induction s with
  | zero => simp [boolMul_one]
  | succ s ih =>
    rw [← Nat.add_assoc, boolPow, ih, boolMul_assoc]
    rfl
private theorem walk_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} {x y : Fin n} : WalkIn A K x y 0 ↔ x ∈ K ∧ x = y := by
  constructor
  · rintro ⟨f, h0, h1, hK, -⟩
    exact ⟨h0 ▸ hK 0 le_rfl, h0.symm.trans h1⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨fun _ => x, rfl, rfl, fun _ _ => hx, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
private theorem walk_succ_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} {x y : Fin n} {t : ℕ} :
    WalkIn A K x y (t + 1) ↔ ∃ z, WalkIn A K x z t ∧ A z y = true ∧ y ∈ K := by
  constructor
  · rintro ⟨f, h0, h1, hK, hA⟩
    refine ⟨f t, ⟨f, h0, rfl, fun i hi => hK i (by omega), fun i hi => hA i (by omega)⟩,
      h1 ▸ hA t (by omega), h1 ▸ hK (t + 1) le_rfl⟩
  · rintro ⟨z, ⟨f, h0, h1, hK, hA⟩, hzy, hy⟩
    refine ⟨fun i => if i ≤ t then f i else y, by simp [h0], by simp, ?_, ?_⟩
    · intro i hi
      by_cases h : i ≤ t
      · simp [h, hK i h]
      · simp [h, hy]
    · intro i hi
      by_cases h : i + 1 ≤ t
      · simp [h, show i ≤ t by omega, hA i (by omega)]
      · have : i = t := by omega
        subst this
        simp [h1, hzy]
theorem walk_univ (t : ℕ) :
    WalkIn A Finset.univ x y t ↔ boolPow A t x y = true := by
  induction t generalizing y with
  | zero => simp [walk_zero_iff, boolPow]
  | succ t ih =>
    rw [walk_succ_iff]
    simp only [boolPow, boolMul, decide_eq_true_eq, Finset.mem_univ, and_true, ih]
theorem walk_append {z : Fin n} {r s : ℕ}
    (h : WalkIn A K x y r) (h2 : WalkIn A K y z s) :
    WalkIn A K x z (r + s) := by
  obtain ⟨f, hf0, hf1, hfK, hfA⟩ := h
  obtain ⟨g, hg0, hg1, hgK, hgA⟩ := h2
  refine ⟨fun i => if i ≤ r then f i else g (i - r), by simp [hf0], ?_, ?_, ?_⟩
  · by_cases hs : s = 0
    · subst hs; simp [hf1, ← hg0, hg1]
    · simp [show ¬ r + s ≤ r by omega, hg1]
  · intro i hi
    by_cases h : i ≤ r
    · simp [h, hfK i h]
    · simp [h, hgK (i - r) (by omega)]
  · intro i hi
    by_cases h : i + 1 ≤ r
    · simp [h, show i ≤ r by omega, hfA i (by omega)]
    · by_cases h' : i = r
      · subst h'
        have := hgA 0 (by omega)
        simp [hf1, ← hg0, this]
      · have := hgA (i - r) (by omega)
        simp only [h, show ¬ i ≤ r by omega, ite_false]
        rwa [show i + 1 - r = i - r + 1 by omega]
private theorem periodFrom_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T T' q : ℕ}
    (h : PeriodFrom A T q) (hT : T ≤ T') : PeriodFrom A T' q :=
  fun t ht => h t (le_trans hT ht)
private theorem periodFrom_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T q : ℕ}
    (h : PeriodFrom A T q) (m : ℕ) : ∀ t, T ≤ t → boolPow A t = boolPow A (t + q * m) := by
  induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht
    rw [ih t ht, h (t + q * m) (by omega)]
    ring_nf
private theorem periodFrom_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∃ T q, 0 < T ∧ 0 < q ∧ PeriodFrom A T q := by
  have hnot : ¬ Function.Injective (fun i : ℕ => boolPow A (i + 1)) :=
    fun h => not_injective_infinite_finite _ h
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · refine ⟨i + 1, j - i, by omega, by omega, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [boolPow_add A (i + 1) u, show i + 1 + u + (j - i) = (j + 1) + u by omega,
      boolPow_add A (j + 1) u, hij]
  · refine ⟨j + 1, i - j, by omega, by omega, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [boolPow_add A (j + 1) u, show j + 1 + u + (i - j) = (i + 1) + u by omega,
      boolPow_add A (i + 1) u, hij]
private theorem period_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    0 < period A ∧ ∃ T, PeriodFrom A T (period A) := by
  obtain ⟨T, q, -, hq, h⟩ := periodFrom_exists A
  exact Nat.sInf_mem (s := {q | 0 < q ∧ ∃ T, PeriodFrom A T q}) ⟨q, hq, T, h⟩
private theorem index_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    0 < index A ∧ PeriodFrom A (index A) (period A) := by
  obtain ⟨-, T, h⟩ := period_mem A
  exact Nat.sInf_mem (s := {T | 0 < T ∧ PeriodFrom A T (period A)})
    ⟨T + 1, by omega, periodFrom_mono h (by omega)⟩
private theorem period_dvd {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T q : ℕ}
    (hq : 0 < q) (h : PeriodFrom A T q) : period A ∣ q := by
  obtain ⟨hp, T', hT'⟩ := period_mem A
  by_contra hd
  have hr : 0 < q % period A := Nat.pos_of_ne_zero (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
  have hlt : q % period A < period A := Nat.mod_lt _ hp
  have hmem : q % period A ∈ {q | 0 < q ∧ ∃ T, PeriodFrom A T q} := by
    refine ⟨hr, max T T', fun t ht => ?_⟩
    have h1 := h t (le_trans (le_max_left _ _) ht)
    have h2 := periodFrom_mul hT' (q / period A) (t + q % period A)
      (by have := le_max_right T T'; omega)
    rw [h1, h2]
    congr 1
    have := Nat.mod_add_div q (period A)
    rw [mul_comm] at this ⊢
    omega
  exact absurd (Nat.sInf_le hmem) (by unfold period at hlt ⊢; omega)
private theorem index_le {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T q : ℕ}
    (hT : 0 < T) (hq : 0 < q) (h : PeriodFrom A T q) : index A ≤ T := by
  obtain ⟨m, hm⟩ := period_dvd hq h
  have hk := (index_mem A).2
  apply Nat.sInf_le
  refine ⟨hT, fun t ht => ?_⟩
  have e1 := periodFrom_mul h (index A) t ht
  have e2 := periodFrom_mul h (index A) (t + period A) (by omega)
  have hk1 : index A ≤ t + q * index A := by
    have : index A ≤ q * index A := Nat.le_mul_of_pos_left _ hq
    omega
  rw [e2, e1, show t + period A + q * index A = t + q * index A + period A by ring]
  exact hk _ hk1
theorem orbit_spec (A : Matrix (Fin n) (Fin n) Bool) :
    1 ≤ index A ∧ 1 ≤ period A ∧ PeriodFrom A (index A) (period A) ∧
    Set.InjOn (boolPow A) (Set.Icc 1 (index A + period A - 1)) ∧
    numPowers A = index A + period A - 1 ∧
    (∀ T q, 1 ≤ T → 1 ≤ q → PeriodFrom A T q → index A ≤ T ∧ period A ∣ q) := by
  obtain ⟨hp, -⟩ := period_mem A
  obtain ⟨hk, hkp⟩ := index_mem A
  have hinj : Set.InjOn (boolPow A) (Set.Icc 1 (index A + period A - 1)) := by
    have key : ∀ i j, 1 ≤ i → i < j → j ≤ index A + period A - 1 →
        boolPow A i ≠ boolPow A j := by
      intro i j hi hij hj heq
      have hP : PeriodFrom A i (j - i) := by
        intro t ht
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
        rw [boolPow_add A i u, show i + u + (j - i) = j + u by omega, boolPow_add A j u, heq]
      have h1 := index_le (by omega) (by omega) hP
      have h2 := Nat.le_of_dvd (by omega) (period_dvd (by omega) hP)
      omega
    intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (key i j hi.1 h hj.2)
    · exact h
    · exact absurd heq.symm (key j i hj.1 h hi.2)
  have hred : ∀ t, 1 ≤ t → ∃ u ∈ Set.Icc 1 (index A + period A - 1),
      boolPow A u = boolPow A t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      by_cases hle : t ≤ index A + period A - 1
      · exact ⟨t, ⟨ht, hle⟩, rfl⟩
      · obtain ⟨u, hu, he⟩ := ih (t - period A) (by omega) (by omega)
        refine ⟨u, hu, he.trans ?_⟩
        rw [hkp (t - period A) (by omega), Nat.sub_add_cancel (by omega)]
  have hset : powerSet A = boolPow A '' Set.Icc 1 (index A + period A - 1) := by
    ext B
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, hu, he⟩ := hred t ht
      exact ⟨u, hu, he⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu.1, rfl⟩
  refine ⟨hk, hp, hkp, hinj, ?_, fun T q hT hq h => ⟨index_le hT hq h, period_dvd hq h⟩⟩
  rw [numPowers, hset, hinj.ncard_image, Set.ncard_eq_toFinset_card',
    Set.toFinset_Icc, Nat.card_Icc]
  omega

-- PROOF 83-87.
theorem periodic_count {T q : ℕ} (hT : 1 ≤ T) (hq : 1 ≤ q)
    (h : PeriodFrom A T q) : numPowers A ≤ T + q - 1 := by
  obtain ⟨-, -, -, -, he, hmin⟩ := orbit_spec A
  obtain ⟨h1, h2⟩ := hmin T q hT hq h
  have := Nat.le_of_dvd (by omega) h2
  omega

-- PROOF 408-410. A finite injection into the set of positive powers.
theorem count_of_injective {b : ℕ}
    (h : Set.InjOn (boolPow A) (Set.Icc 1 b)) : b ≤ numPowers A := by
  have hsub : boolPow A '' Set.Icc 1 b ⊆ powerSet A := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu.1, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h.ncard_image, Set.ncard_eq_toFinset_card', Set.toFinset_Icc,
    Nat.card_Icc] at this
  unfold numPowers
  omega

-- PROOF 13-19. External inputs, to be proved, not assumed.
theorem wielandt (hn : 1 ≤ n) (h : Primitive A) {t : ℕ}
    (ht : (n - 1)^2 + 1 ≤ t) : ∀ x y, boolPow A t x y = true := by sorry
theorem general_index_bound (hn : 1 ≤ n) :
    index A ≤ (n - 1)^2 + 1 := by sorry

-- PROOF 72-75,198-210.
private theorem walk_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K L : Finset (Fin n)}
    {x y : Fin n} {t : ℕ} (hKL : K ⊆ L) (h : WalkIn A K x y t) : WalkIn A L x y t :=
  let ⟨f, h0, h1, hK, hA⟩ := h
  ⟨f, h0, h1, fun i hi => hKL (hK i hi), hA⟩
private theorem walk_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {f : ℕ → Fin n} {t : ℕ} (hK : ∀ i ≤ t, f i ∈ K) (hA : ∀ i < t, A (f i) (f (i + 1)) = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t) : WalkIn A K (f i) (f j) (j - i) :=
  ⟨fun k => f (i + k), by simp, by show f (i + (j - i)) = f j; congr 1; omega,
    fun k hk => hK _ (by omega),
    fun k hk => hA (i + k) (by omega)⟩
private theorem walk_left_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} {t : ℕ} (h : WalkIn A K x y t) : x ∈ K := by
  obtain ⟨f, h0, -, hK, -⟩ := h
  exact h0 ▸ hK 0 (Nat.zero_le _)
private theorem walk_right_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} {t : ℕ} (h : WalkIn A K x y t) : y ∈ K := by
  obtain ⟨f, -, h1, hK, -⟩ := h
  exact h1 ▸ hK t le_rfl
private theorem walk_refl {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ K) : WalkIn A K x x 0 :=
  ⟨fun _ => x, rfl, rfl, fun _ _ => hx, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
private theorem mem_components {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) : ∃ z, ∀ y, y ∈ K ↔
      (∃ t, WalkIn A Finset.univ z y t) ∧ ∃ t, WalkIn A Finset.univ y z t := by
  unfold components at hK
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hK
  exact ⟨z, fun y => by simp⟩
private theorem comp_reach {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) {x y : Fin n} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ t, WalkIn A Finset.univ x y t := by
  obtain ⟨z, hz⟩ := mem_components hK
  obtain ⟨-, s, hs⟩ := (hz x).1 hx
  obtain ⟨⟨r, hr⟩, -⟩ := (hz y).1 hy
  exact ⟨s + r, walk_append hs hr⟩
private theorem comp_closed {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) {x y : Fin n} (hx : x ∈ K)
    (h1 : ∃ t, WalkIn A Finset.univ x y t) (h2 : ∃ t, WalkIn A Finset.univ y x t) : y ∈ K := by
  obtain ⟨z, hz⟩ := mem_components hK
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hz x).1 hx
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  exact (hz y).2 ⟨⟨a + c, walk_append ha hc⟩, ⟨d + b, walk_append hd hb⟩⟩
private theorem comp_self {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (x : Fin n) :
    x ∈ Finset.univ.filter (fun y => (∃ t, WalkIn A Finset.univ x y t) ∧
      ∃ t, WalkIn A Finset.univ y x t) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨0, walk_refl (Finset.mem_univ x)⟩, ⟨0, walk_refl (Finset.mem_univ x)⟩⟩
theorem components_partition :
    (∀ K ∈ components A, K.Nonempty) ∧
    (∀ K ∈ components A, ∀ L ∈ components A, K ≠ L → Disjoint K L) ∧
    (components A).biUnion id = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    unfold components at hK
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨z, comp_self A z⟩
  · intro K hK L hL hne
    rw [Finset.disjoint_left]
    intro z hzK hzL
    apply hne
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := comp_reach hK hzK hy
      obtain ⟨b, hb⟩ := comp_reach hK hy hzK
      exact comp_closed hL hzL ⟨a, ha⟩ ⟨b, hb⟩
    · intro hy
      obtain ⟨a, ha⟩ := comp_reach hL hzL hy
      obtain ⟨b, hb⟩ := comp_reach hL hy hzL
      exact comp_closed hK hzK ⟨a, ha⟩ ⟨b, hb⟩
  · ext y
    simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ y), comp_self A y⟩
theorem component_convex (hK : K ∈ components A) (hx : x ∈ K) (hy : y ∈ K)
    (t : ℕ) : WalkIn A Finset.univ x y t ↔ WalkIn A K x y t := by
  constructor
  · intro h
    obtain ⟨f, h0, h1, hU, hA⟩ := h
    refine ⟨f, h0, h1, fun i hi => ?_, hA⟩
    have hpre := walk_sub (K := Finset.univ) hU hA (Nat.zero_le i) hi
    have hsuf := walk_sub (K := Finset.univ) hU hA hi le_rfl
    rw [h0] at hpre
    rw [h1] at hsuf
    obtain ⟨s, hs⟩ := comp_reach hK hy hx
    exact comp_closed hK hx ⟨_, hpre⟩ ⟨_, walk_append hsuf hs⟩
  · exact walk_mono (Finset.subset_univ K)
theorem trivial_component (hK : K ∈ components A) (h : ¬ Active A K) :
    K.card = 1 ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ t,
      WalkIn A K x y t ↔ x = y ∧ t = 0 := by
  have hsub : ∀ x ∈ K, ∀ y ∈ K, x = y := by
    intro x hx y hy
    by_contra hne
    obtain ⟨a, ha⟩ := comp_reach hK hx hy
    obtain ⟨b, hb⟩ := comp_reach hK hy hx
    rw [component_convex hK hx hy] at ha
    rw [component_convex hK hy hx] at hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hne (walk_zero_iff.mp ha).2
    exact h ⟨x, a + b, by omega, walk_append ha hb⟩
  obtain ⟨z, hz⟩ := (components_partition (A := A)).1 K hK
  refine ⟨?_, fun x hx y hy t => ?_⟩
  · rw [Finset.card_eq_one]
    exact ⟨z, Finset.eq_singleton_iff_unique_mem.mpr ⟨hz, fun x hx => hsub x hx z hz⟩⟩
  · obtain rfl := hsub x hx y hy
    constructor
    · intro hw
      refine ⟨rfl, ?_⟩
      by_contra ht
      exact h ⟨x, t, by omega, hw⟩
    · rintro ⟨-, rfl⟩
      exact walk_refl hx

-- PROOF 93-116. Universal property of the gcd at every vertex.
private theorem walk_pigeon {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} {t : ℕ} (h : WalkIn A K x y t) (ht : K.card < t) :
    ∃ f : ℕ → Fin n, f 0 = x ∧ f t = y ∧ (∀ i ≤ t, f i ∈ K) ∧
      (∀ i < t, A (f i) (f (i + 1)) = true) ∧ ∃ i j, i < j ∧ j < t ∧ f i = f j := by
  obtain ⟨f, h0, h1, hK, hA⟩ := h
  have hc : K.card < (Finset.range t).card := by rw [Finset.card_range]; exact ht
  have hmaps : ∀ a ∈ Finset.range t, f a ∈ K := fun a ha =>
    hK a (Finset.mem_range.mp ha).le
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  rw [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨f, h0, h1, hK, hA, i, j, hlt, hj, heq⟩
  · exact ⟨f, h0, h1, hK, hA, j, i, hlt, hi, heq.symm⟩
private theorem closed_short {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)} :
    ∀ t (x : Fin n), 0 < t → WalkIn A K x x t →
      ∃ y s, 0 < s ∧ s ≤ K.card ∧ WalkIn A K y y s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x ht h
    by_cases hc : t ≤ K.card
    · exact ⟨x, t, ht, hc, h⟩
    · obtain ⟨f, -, -, hK, hA, i, j, hij, hj, heq⟩ := walk_pigeon h (by omega)
      have hw := walk_sub hK hA hij.le hj.le
      rw [heq] at hw
      exact ih (j - i) (by omega) (f j) (by omega) hw
private theorem dvd_closed {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)} (d : ℕ)
    (hd : ∀ y s, 0 < s → s ≤ K.card → WalkIn A K y y s → d ∣ s) :
    ∀ t (x : Fin n), 0 < t → WalkIn A K x x t → d ∣ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x ht h
    by_cases hc : t ≤ K.card
    · exact hd x t ht hc h
    · obtain ⟨f, h0, h1, hK, hA, i, j, hij, hj, heq⟩ := walk_pigeon h (by omega)
      have hin := walk_sub hK hA hij.le hj.le
      rw [heq] at hin
      have hpre := walk_sub hK hA (Nat.zero_le i) (by omega : i ≤ t)
      have hsuf := walk_sub hK hA hj.le le_rfl
      rw [h0, heq] at hpre
      rw [h1] at hsuf
      have hout := walk_append hpre hsuf
      have d1 := ih (j - i) (by omega) (f j) (by omega) hin
      have d2 := ih (i - 0 + (t - j)) (by omega) x (by omega) hout
      have e : t = (j - i) + (i - 0 + (t - j)) := by omega
      rw [e]
      exact dvd_add d1 d2
theorem cyclicity_spec (hK : K ∈ components A) (h : Active A K) :
    1 ≤ cyclicity A K ∧ cyclicity A K ≤ K.card ∧
    ∀ x ∈ K, ∀ q : ℕ, q ∣ cyclicity A K ↔
      ∀ t, 0 < t → WalkIn A K x x t → q ∣ t := by
  obtain ⟨x0, t0, ht0, hw0⟩ := h
  obtain ⟨y0, s0, hs0, hs0K, hws0⟩ := closed_short t0 x0 ht0 hw0
  have hmemS : ∀ s, 0 < s → s ≤ K.card → (∃ y, WalkIn A K y y s) →
      s ∈ (Finset.Icc 1 K.card).filter (fun t => ∃ x, WalkIn A K x x t) := by
    intro s h1 h2 h3
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  have hs0mem := hmemS s0 hs0 hs0K ⟨y0, hws0⟩
  have hdvd0 : cyclicity A K ∣ s0 := Finset.gcd_dvd hs0mem
  have hpos : 1 ≤ cyclicity A K := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hdvd0
    have := Nat.eq_zero_of_zero_dvd hdvd0
    omega)
  refine ⟨hpos, le_trans (Nat.le_of_dvd hs0 hdvd0) hs0K, fun x hx q => ⟨?_, ?_⟩⟩
  · intro hq t ht hw
    exact dvd_trans hq (dvd_closed (cyclicity A K)
      (fun y s h1 h2 h3 => Finset.gcd_dvd (hmemS s h1 h2 ⟨y, h3⟩)) t x ht hw)
  · intro hq
    apply Finset.dvd_gcd
    intro s hs
    obtain ⟨hs1, y, hy⟩ := Finset.mem_filter.mp hs
    rw [Finset.mem_Icc] at hs1
    have hyK := walk_left_mem hy
    obtain ⟨a, ha⟩ := comp_reach hK hx hyK
    obtain ⟨b, hb⟩ := comp_reach hK hyK hx
    rw [component_convex hK hx hyK] at ha
    rw [component_convex hK hyK hx] at hb
    have hab : q ∣ a + b := by
      by_cases h0 : a + b = 0
      · rw [h0]; exact dvd_zero q
      · exact hq _ (by omega) (walk_append ha hb)
    have hasb : q ∣ a + s + b := hq _ (by omega) (walk_append (walk_append ha hy) hb)
    have e : a + s + b = s + (a + b) := by ring
    rw [e] at hasb
    exact (Nat.dvd_add_left hab).mp hasb

-- PROOF 96-114. Nonempty cyclic classes, bounded labels and arc increment.
def ClassMap (A : Matrix (Fin n) (Fin n) Bool) (K : Finset (Fin n))
    (c : Fin n → ℕ) : Prop :=
  (∀ x ∈ K, c x < cyclicity A K) ∧ (∀ i < cyclicity A K, ∃ x ∈ K, c x = i) ∧
    ∀ x ∈ K, ∀ y ∈ K, A x y = true → Nat.ModEq (cyclicity A K) (c x + 1) (c y)
private theorem exists_succ_in {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : Active A K) {y : Fin n} (hy : y ∈ K) :
    ∃ z ∈ K, A y z = true := by
  obtain ⟨x0, t0, ht0, hw0⟩ := h
  have hx0 := walk_left_mem hw0
  obtain ⟨a, ha⟩ := comp_reach hK hy hx0
  obtain ⟨b, hb⟩ := comp_reach hK hx0 hy
  rw [component_convex hK hy hx0] at ha
  rw [component_convex hK hx0 hy] at hb
  obtain ⟨f, h0, -, hKf, hA⟩ := walk_append (walk_append ha hw0) hb
  exact ⟨f 1, hKf 1 (by omega), h0 ▸ hA 0 (by omega)⟩
private theorem walk_any_length {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : Active A K) {v : Fin n} (hv : v ∈ K) :
    ∀ m, ∃ y, WalkIn A K v y m := by
  intro m
  induction m with
  | zero => exact ⟨v, walk_refl hv⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz, hyz⟩ := exists_succ_in hK h (walk_right_mem hy)
    exact ⟨z, walk_succ_iff.mpr ⟨y, hy, hyz, hz⟩⟩
theorem cyclic_classes (hK : K ∈ components A) (h : Active A K) :
    ∃ c : Fin n → ℕ, ClassMap A K c := by
  obtain ⟨v, hv⟩ := (components_partition (A := A)).1 K hK
  obtain ⟨hd1, -, hdq⟩ := cyclicity_spec hK h
  have hdv : ∀ t, WalkIn A K v v t → cyclicity A K ∣ t := fun t hw => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact dvd_zero _
    · exact (hdq v hv _).1 dvd_rfl t ht hw
  have hwd : ∀ y a a', WalkIn A K v y a → WalkIn A K v y a' →
      Nat.ModEq (cyclicity A K) a a' := by
    intro y a a' ha ha'
    have hyK := walk_right_mem ha
    obtain ⟨b, hb⟩ := comp_reach hK hyK hv
    rw [component_convex hK hyK hv] at hb
    have h1 := hdv _ (walk_append ha hb)
    have h2 := hdv _ (walk_append ha' hb)
    exact Nat.ModEq.add_right_cancel' b
      ((Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm)
  have hex : ∀ y ∈ K, ∃ a, WalkIn A K v y a := fun y hy => by
    obtain ⟨a, ha⟩ := comp_reach hK hv hy
    exact ⟨a, (component_convex hK hv hy a).1 ha⟩
  let c : Fin n → ℕ := fun y =>
    if hy : ∃ a, WalkIn A K v y a then hy.choose % cyclicity A K else 0
  have hc : ∀ y a, WalkIn A K v y a → c y = a % cyclicity A K := by
    intro y a ha
    have hy : ∃ a, WalkIn A K v y a := ⟨a, ha⟩
    simp only [c, dif_pos hy]
    exact hwd y _ _ hy.choose_spec ha
  refine ⟨c, fun x hx => ?_, fun i hi => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨a, ha⟩ := hex x hx
    rw [hc x a ha]
    exact Nat.mod_lt _ (by omega)
  · obtain ⟨y, hy⟩ := walk_any_length hK h hv i
    exact ⟨y, walk_right_mem hy, by rw [hc y i hy, Nat.mod_eq_of_lt hi]⟩
  · obtain ⟨a, ha⟩ := hex x hx
    have hay : WalkIn A K v y (a + 1) := walk_succ_iff.mpr ⟨x, ha, hxy, hy⟩
    rw [hc x a ha, hc y (a + 1) hay]
    exact ((Nat.mod_modEq a _).add_right 1).trans (Nat.mod_modEq (a + 1) _).symm
theorem walk_class_residue {c : Fin n → ℕ} (hc : ClassMap A K c)
    {t : ℕ} (h : WalkIn A K x y t) :
    Nat.ModEq (cyclicity A K) (c x + t) (c y) := by
  induction t generalizing y with
  | zero =>
    obtain ⟨-, rfl⟩ := walk_zero_iff.mp h
    rfl
  | succ t ih =>
    obtain ⟨z, hz, hzy, hy⟩ := walk_succ_iff.mp h
    have := hc.2.2 z (walk_right_mem hz) y hy hzy
    rw [← add_assoc]
    exact (Nat.ModEq.add_right 1 (ih hz)).trans this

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
    Prop :=
  ∃ f : Fin K.card → Fin n, Function.Injective f ∧ (∀ i, f i ∈ K) ∧
    ∀ i j, A (f i) (f j) = true ↔ (j : ℕ) = ((i : ℕ) + 1) % K.card
private theorem classes_singleton {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} {c : Fin n → ℕ} (hc : ClassMap A K c)
    (hj : K.card = cyclicity A K) : ∀ x ∈ K, ∀ y ∈ K, c x = c y → x = y := by
  intro x hx y hy hxy
  exact Finset.inj_on_of_surj_on_of_card_le (s := K) (t := Finset.range (cyclicity A K))
    (fun a _ => c a) (fun a ha => Finset.mem_range.mpr (hc.1 a ha))
    (fun b hb => by
      obtain ⟨a, ha, hab⟩ := hc.2.1 b (Finset.mem_range.mp hb)
      exact ⟨a, ha, hab⟩)
    (by rw [Finset.card_range, hj]) hx hy hxy
theorem zero_defect_cycle (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K) : IsCycle A K := by
  obtain ⟨c, hc⟩ := cyclic_classes hK h
  have huniq := classes_singleton hc hj
  have hex : ∀ i : Fin K.card, ∃ x ∈ K, c x = i := fun i => hc.2.1 i (hj ▸ i.isLt)
  choose f hfK hfc using hex
  refine ⟨f, fun i j hij => Fin.ext (by rw [← hfc i, ← hfc j, hij]), hfK, fun i j => ?_⟩
  constructor
  · intro hA
    have := hc.2.2 _ (hfK i) _ (hfK j) hA
    rw [hfc, hfc] at this
    unfold Nat.ModEq at this
    rw [congrArg (fun m => ((i : ℕ) + 1) % m) hj, this,
      Nat.mod_eq_of_lt (hj ▸ j.isLt : (j : ℕ) < cyclicity A K)]
  · intro hji
    obtain ⟨z, hz, hfz⟩ := exists_succ_in hK h (hfK i)
    have := hc.2.2 _ (hfK i) _ hz hfz
    rw [hfc] at this
    unfold Nat.ModEq at this
    have hcz : c z = j := by
      rw [hji, congrArg (fun m => ((i : ℕ) + 1) % m) hj, this, Nat.mod_eq_of_lt (hc.1 z hz)]
    have : z = f j := huniq z hz (f j) (hfK j) (by rw [hcz, hfc])
    rw [← this]
    exact hfz

-- PROOF 118-123. Least start of a full cyclicity arithmetic progression.
noncomputable def alpha (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) (x y : Fin n) : ℕ :=
  sInf {a | ∀ q : ℕ, WalkIn A K x y (a + cyclicity A K * q)}
-- PROOF 121. Integer subtraction, not truncated subtraction.
noncomputable def beta (A : Matrix (Fin n) (Fin n) Bool)
    (K : Finset (Fin n)) (x y : Fin n) : ℤ :=
  (alpha A K x y : ℤ) - ((K.card : ℤ) - 1)
private theorem walk_pigeon' {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} {t : ℕ} (h : WalkIn A K x y t) (ht : K.card ≤ t) :
    ∃ f : ℕ → Fin n, f 0 = x ∧ f t = y ∧ (∀ i ≤ t, f i ∈ K) ∧
      (∀ i < t, A (f i) (f (i + 1)) = true) ∧ ∃ i j, i < j ∧ j ≤ t ∧ f i = f j := by
  obtain ⟨f, h0, h1, hK, hA⟩ := h
  have hc : K.card < (Finset.range (t + 1)).card := by rw [Finset.card_range]; omega
  have hmaps : ∀ a ∈ Finset.range (t + 1), f a ∈ K := fun a ha =>
    hK a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  rw [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨f, h0, h1, hK, hA, i, j, hlt, by omega, heq⟩
  · exact ⟨f, h0, h1, hK, hA, j, i, hlt, by omega, heq.symm⟩
private theorem walk_short {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)} :
    ∀ t (x y : Fin n), WalkIn A K x y t → ∃ s < K.card, WalkIn A K x y s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x y h
    by_cases hc : t < K.card
    · exact ⟨t, hc, h⟩
    · obtain ⟨f, h0, h1, hK, hA, i, j, hij, hj, heq⟩ := walk_pigeon' h (by omega)
      have hpre := walk_sub hK hA (Nat.zero_le i) (by omega : i ≤ t)
      have hsuf := walk_sub hK hA hj le_rfl
      rw [h0, heq] at hpre
      rw [h1] at hsuf
      exact ih _ (by omega) x y (walk_append hpre hsuf)
private theorem closed_gcd_aux {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : Active A K) {x : Fin n} (hx : x ∈ K) :
    ((Finset.Icc 1 (3 * K.card)).filter (fun t => WalkIn A K x x t)).Nonempty ∧
    ((Finset.Icc 1 (3 * K.card)).filter (fun t => WalkIn A K x x t)).gcd id =
      cyclicity A K := by
  have hspec := cyclicity_spec hK h
  have hmem : ∀ y ∈ K, ∀ s, 0 < s → s ≤ K.card → WalkIn A K y y s →
      (∃ a < K.card, ∃ b < K.card, WalkIn A K x y a ∧ WalkIn A K y x b) := by
    intro y hy s _ _ _
    obtain ⟨a0, ha0⟩ := comp_reach hK hx hy
    obtain ⟨b0, hb0⟩ := comp_reach hK hy hx
    rw [component_convex hK hx hy] at ha0
    rw [component_convex hK hy hx] at hb0
    obtain ⟨a, ha, hwa⟩ := walk_short _ _ _ ha0
    obtain ⟨b, hb, hwb⟩ := walk_short _ _ _ hb0
    exact ⟨a, ha, b, hb, hwa, hwb⟩
  obtain ⟨x0, t0, ht0, hw0⟩ := h
  obtain ⟨y0, s0, hs0, hs0K, hws0⟩ := closed_short t0 x0 ht0 hw0
  have hy0 := walk_left_mem hws0
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hwa, hwb⟩ := hmem y0 hy0 s0 hs0 hs0K hws0
    exact ⟨a + s0 + b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      walk_append (walk_append hwa hws0) hwb⟩⟩
  · apply Nat.dvd_antisymm
    · -- the gcd divides every cycle length
      have : ∀ s ∈ (Finset.Icc 1 K.card).filter (fun t => ∃ x, WalkIn A K x x t),
          ((Finset.Icc 1 (3 * K.card)).filter (fun t => WalkIn A K x x t)).gcd id ∣ s := by
        intro s hs
        obtain ⟨hs1, y, hy⟩ := Finset.mem_filter.mp hs
        rw [Finset.mem_Icc] at hs1
        obtain ⟨a, ha, b, hb, hwa, hwb⟩ := hmem y (walk_left_mem hy) s hs1.1 hs1.2 hy
        have h2 : ((Finset.Icc 1 (3 * K.card)).filter (fun t => WalkIn A K x x t)).gcd id ∣
            a + s + b := Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨by omega, by omega⟩, walk_append (walk_append hwa hy) hwb⟩)
        have h1 : ((Finset.Icc 1 (3 * K.card)).filter (fun t => WalkIn A K x x t)).gcd id ∣
            a + b := by
          by_cases h0 : a + b = 0
          · rw [h0]; exact dvd_zero _
          · exact Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨by omega, by omega⟩, walk_append hwa hwb⟩)
        rw [show a + s + b = s + (a + b) by ring] at h2
        exact (Nat.dvd_add_left h1).mp h2
      exact Finset.dvd_gcd this
    · apply Finset.dvd_gcd
      intro t ht
      obtain ⟨ht1, hw⟩ := Finset.mem_filter.mp ht
      rw [Finset.mem_Icc] at ht1
      exact (hspec.2.2 x hx _).1 dvd_rfl t ht1.1 hw
private theorem closed_eventually_aux {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} (hK : K ∈ components A) (h : Active A K) {x : Fin n} (hx : x ∈ K) :
    ∃ T, ∀ t, T ≤ t → (WalkIn A K x x t ↔ cyclicity A K ∣ t) := by
  obtain ⟨-, hg⟩ := closed_gcd_aux hK h hx
  set S := (Finset.Icc 1 (3 * K.card)).filter (fun t => WalkIn A K x x t) with hS
  have hsg : Nat.setGcd (S : Set ℕ) = S.gcd id := by
    apply Nat.dvd_antisymm
    · exact Finset.dvd_gcd (fun s hs => Nat.setGcd_dvd_of_mem (by simpa using hs))
    · exact Nat.dvd_setGcd_iff.mpr (fun m hm => Finset.gcd_dvd (by simpa using hm))
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
  rw [hsg, hg] at hN
  have hcl : ∀ t ∈ AddSubmonoid.closure (S : Set ℕ), WalkIn A K x x t := by
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem s hs => exact (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    | zero => exact walk_refl hx
    | add a b _ _ ha hb => exact walk_append ha hb
  refine ⟨N + 1, fun t ht => ⟨fun hw => ?_, fun hd => hcl t (hN t (by omega) hd)⟩⟩
  exact ((cyclicity_spec hK h).2.2 x hx _).1 dvd_rfl t (by omega) hw
theorem alpha_exists (hK : K ∈ components A) (h : Active A K)
    (hx : x ∈ K) (hy : y ∈ K) :
    ∃ a : ℕ, ∀ q : ℕ, WalkIn A K x y (a + cyclicity A K * q) := by
  obtain ⟨T, hT⟩ := closed_eventually_aux hK h hy
  obtain ⟨r, hr⟩ := comp_reach hK hx hy
  rw [component_convex hK hx hy] at hr
  have hd1 := (cyclicity_spec hK h).1
  refine ⟨r + cyclicity A K * T, fun q => ?_⟩
  rw [add_assoc, ← mul_add]
  refine walk_append hr ((hT _ ?_).2 (dvd_mul_right _ _))
  nlinarith
theorem alpha_spec (hK : K ∈ components A) (h : Active A K)
    (hx : x ∈ K) (hy : y ∈ K) :
    (∀ q, WalkIn A K x y (alpha A K x y + cyclicity A K * q)) ∧
    (∀ a, (∀ q, WalkIn A K x y (a + cyclicity A K * q)) → alpha A K x y ≤ a) ∧
    (∀ t, WalkIn A K x y t → Nat.ModEq (cyclicity A K) t (alpha A K x y)) := by
  obtain ⟨a, ha⟩ := alpha_exists hK h hx hy
  have hmem := Nat.sInf_mem (s := {a | ∀ q : ℕ, WalkIn A K x y (a + cyclicity A K * q)}) ⟨a, ha⟩
  refine ⟨hmem, fun a ha => Nat.sInf_le ha, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := cyclic_classes hK h
  have h1 := walk_class_residue hc ht
  have h2 := walk_class_residue hc (by simpa using hmem 0)
  exact Nat.ModEq.add_left_cancel' (c x) (h1.trans h2.symm)

-- PROOF 125-148.
theorem alpha_cycle (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K) (hx : x ∈ K) (hy : y ∈ K) :
    alpha A K x y ≤ K.card - 1 ∧
    ∀ t, WalkIn A K x y t ↔ ∃ q, t = alpha A K x y + cyclicity A K * q := by
  obtain ⟨c, hc⟩ := cyclic_classes hK h
  have huniq := classes_singleton hc hj
  have hd1 := (cyclicity_spec hK h).1
  have hiff : ∀ t, WalkIn A K x y t ↔ Nat.ModEq (cyclicity A K) (c x + t) (c y) := by
    intro t
    refine ⟨walk_class_residue hc, fun hm => ?_⟩
    obtain ⟨z, hz⟩ := walk_any_length hK h hx t
    have hzK := walk_right_mem hz
    have h1 := walk_class_residue hc hz
    have h2 : c z = c y := by
      have := h1.symm.trans hm
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt (hc.1 z hzK), Nat.mod_eq_of_lt (hc.1 y hy)] at this
    rwa [huniq z hzK y hy h2] at hz
  obtain ⟨hA1, hA2, hA3⟩ := alpha_spec hK h hx hy
  have hlt : alpha A K x y < cyclicity A K := by
    by_contra hge
    push_neg at hge
    have := hA2 (alpha A K x y - cyclicity A K) (fun q => by
      rcases q with _ | q
      · rw [hiff, mul_zero, add_zero]
        have := (hiff _).1 (hA1 0)
        rw [mul_zero, add_zero] at this
        refine Nat.ModEq.trans ?_ this
        unfold Nat.ModEq
        rw [show c x + alpha A K x y = c x + (alpha A K x y - cyclicity A K) + cyclicity A K by
          omega, Nat.add_mod_right]
      · have := hA1 q
        rwa [show alpha A K x y - cyclicity A K + cyclicity A K * (q + 1) =
          alpha A K x y + cyclicity A K * q by rw [mul_add]; omega])
    omega
  refine ⟨by omega, fun t => ⟨fun ht => ?_, fun ⟨q, hq⟩ => hq ▸ hA1 q⟩⟩
  have hm := hA3 t ht
  have hle : alpha A K x y ≤ t := by
    by_contra hlt'
    push_neg at hlt'
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt] at hm
    omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hm.symm
  exact ⟨q, by omega⟩
theorem alpha_defect_one (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K + 1) (hd : 2 ≤ cyclicity A K)
    (hx : x ∈ K) (hy : y ∈ K) : alpha A K x y ≤ K.card - 1 := by sorry
theorem alpha_general (hK : K ∈ components A) (h : Active A K)
    (hj : cyclicity A K < K.card) (hx : x ∈ K) (hy : y ∈ K) :
    alpha A K x y ≤ cyclicity A K - 1 +
      cyclicity A K * ((K.card - cyclicity A K)^2 + 1) := by sorry
theorem cyclePeriod_spec :
    1 ≤ cyclePeriod A ∧ ∀ K ∈ components A, Active A K → cyclicity A K ∣ cyclePeriod A := by
  refine ⟨Nat.pos_of_ne_zero ?_, fun K hK hA => Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hK, hA⟩)⟩
  intro h0
  unfold cyclePeriod at h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨K, hK, hK0⟩ := h0
  obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp hK
  have := (cyclicity_spec hK1 hK2).1
  omega

-- PROOF 75,154-171. Finset deduplicates generators, not components.
def Generated (S : Finset ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (S : Set ℕ)
noncomputable def frobenius (S : Finset ℕ) : ℤ :=
  if ∃ t : ℕ, S.gcd id ∣ t ∧ t ∉ Generated S then
    ((sSup {t : ℕ | S.gcd id ∣ t ∧ t ∉ Generated S} : ℕ) : ℤ)
  else -((S.gcd id : ℕ) : ℤ)
-- PROOF 75,158-167. Coefficients and bounded residue representatives.
theorem generated_iff_sum {S : Finset ℕ} {t : ℕ} :
    t ∈ Generated S ↔ ∃ c : ℕ → ℕ, t = ∑ a ∈ S, c a * a := by
  unfold Generated
  rw [AddSubmonoid.mem_closure_finset]
  constructor
  · rintro ⟨f, -, rfl⟩
    exact ⟨f, by simp [smul_eq_mul]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun a => if a ∈ S then c a else 0, fun a ha => ?_, ?_⟩
    · by_contra h
      exact ha (by simp only [Finset.mem_coe] at h; simp [h])
    · exact Finset.sum_congr rfl (fun a ha => by simp [ha, smul_eq_mul])
private theorem gen_mem {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : a ∈ Generated S :=
  AddSubmonoid.subset_closure (by simpa using ha)
theorem residue_representatives {S : Finset ℕ}
    (hp : ∀ a ∈ S, 0 < a) (hg : S.gcd id = 1) {a b : ℕ}
    (ha : a ∈ S) (hmin : ∀ s ∈ S, a ≤ s) (hmax : ∀ s ∈ S, s ≤ b) :
    ∀ r : Fin a, ∃ t ∈ Generated S, t % a = r.val ∧ t ≤ (a - 1) * b := by
  have hapos : 0 < a := hp a ha
  let P : ℕ → Finset ℕ := fun h => (Finset.range a).filter
    (fun r => ∃ t ∈ Generated S, t % a = r ∧ t ≤ h * b)
  have hmono : ∀ h, P h ⊆ P (h + 1) := by
    intro h r hr
    simp only [P, Finset.mem_filter] at hr ⊢
    obtain ⟨hr1, t, ht, h1, h2⟩ := hr
    exact ⟨hr1, t, ht, h1, by nlinarith⟩
  have h0 : 0 ∈ P 0 := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hapos, 0, zero_mem _, Nat.zero_mod _, by simp⟩
  have hall : ∀ r < a, ∃ t ∈ Generated S, t % a = r := by
    obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
    have hsg : Nat.setGcd (S : Set ℕ) = 1 := by
      apply Nat.dvd_one.mp
      rw [← hg]
      exact Finset.dvd_gcd (fun s hs => Nat.setGcd_dvd_of_mem (by simpa using hs))
    intro r hr
    refine ⟨N * a + r, hN _ (by nlinarith) (by rw [hsg]; exact one_dvd _), ?_⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hstable : ∀ h, P h = P (h + 1) → ∀ r < a, r ∈ P h := by
    intro h heq
    have key : ∀ t ∈ Generated S, t % a ∈ P h := by
      intro t ht
      induction ht using AddSubmonoid.closure_induction_left with
      | zero =>
        rw [Nat.zero_mod]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hapos, 0, zero_mem _, rfl, by simp⟩
      | add_left s hs y hy ih =>
        rw [heq]
        simp only [P, Finset.mem_filter, Finset.mem_range] at ih ⊢
        obtain ⟨-, t', ht', h1, h2⟩ := ih
        refine ⟨Nat.mod_lt _ hapos, t' + s, add_mem ht' (AddSubmonoid.subset_closure hs), ?_, ?_⟩
        · show Nat.ModEq a (t' + s) (s + y)
          rw [add_comm s y]
          exact Nat.ModEq.add_right s h1
        · have := hmax s (by simpa using hs)
          nlinarith
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hall r hr
    exact key t ht
  have hcard : ∀ h, min (h + 1) a ≤ (P h).card := by
    intro h
    induction h with
    | zero =>
      have := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    | succ h ih =>
      by_cases heq : P h = P (h + 1)
      · have hfull : P (h + 1) = Finset.range a := by
          apply Finset.Subset.antisymm (Finset.filter_subset _ _)
          intro r hr
          show r ∈ P (h + 1)
          rw [← heq]
          exact hstable h heq r (Finset.mem_range.mp hr)
        rw [hfull, Finset.card_range]
        omega
      · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono h, heq⟩)
        omega
  have hfull : P (a - 1) = Finset.range a :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [Finset.card_range]; have := hcard (a - 1); omega)
  intro r
  have hr : r.val ∈ P (a - 1) := by rw [hfull]; exact Finset.mem_range.mpr r.isLt
  simp only [P, Finset.mem_filter] at hr
  obtain ⟨-, t, ht, h1, h2⟩ := hr
  exact ⟨t, ht, h1, h2⟩
theorem frobenius_bound {S : Finset ℕ} (hS : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < a) (hg : S.gcd id = 1) {a b : ℕ}
    (ha : a ∈ S) (hmin : ∀ s ∈ S, a ≤ s) (hmax : ∀ s ∈ S, s ≤ b)
    {t : ℕ} (ht : ((a : ℤ) - 1) * b - a < t) : t ∈ Generated S := by
  have hapos := hp a ha
  obtain ⟨t0, ht0, h1, h2⟩ :=
    residue_representatives hp hg ha hmin hmax ⟨t % a, Nat.mod_lt _ hapos⟩
  have key : (a - 1) * b < t + a := by
    have e : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by rw [Nat.cast_sub hapos]; simp
    have : (((a - 1) * b : ℕ) : ℤ) < ((t + a : ℕ) : ℤ) := by
      push_cast [e]; linarith
    exact_mod_cast this
  have h1' : Nat.ModEq a t0 t := by
    exact h1
  have hle : t0 ≤ t := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp h1'.symm
    rcases k with _ | k
    · omega
    · have : a ≤ a * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h1'
  have e : t = t0 + k • a := by rw [smul_eq_mul, mul_comm]; omega
  rw [e]
  exact add_mem ht0 (nsmul_mem (gen_mem ha) k)
private theorem gcd_pos_of_pos {S : Finset ℕ} (hS : S.Nonempty) (hp : ∀ a ∈ S, 0 < a) :
    0 < S.gcd id := by
  obtain ⟨s, hs⟩ := hS
  refine Nat.pos_of_ne_zero (fun h0 => ?_)
  rw [Finset.gcd_eq_zero_iff] at h0
  have h1 := hp s hs
  have h2 : id s = 0 := h0 s hs
  simp only [id] at h2
  omega
theorem frobenius_spec {S : Finset ℕ} (hS : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < a) :
    (∀ t : ℕ, S.gcd id ∣ t → frobenius S < t → t ∈ Generated S) ∧
    (frobenius S < 0 ∨ (frobenius S).toNat ∉ Generated S) := by
  have hgpos := gcd_pos_of_pos hS hp
  have hsg : Nat.setGcd (S : Set ℕ) = S.gcd id := by
    apply Nat.dvd_antisymm
    · exact Finset.dvd_gcd (fun s hs => Nat.setGcd_dvd_of_mem (by simpa using hs))
    · exact Nat.dvd_setGcd_iff.mpr (fun m hm => Finset.gcd_dvd (by simpa using hm))
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
  rw [hsg] at hN
  have hbdd : BddAbove {t : ℕ | S.gcd id ∣ t ∧ t ∉ Generated S} :=
    ⟨N, fun t ⟨h1, h2⟩ => by
      by_contra h
      exact h2 (hN t (by omega) h1)⟩
  unfold frobenius
  split_ifs with hM
  · have hmem := Nat.sSup_mem hM hbdd
    refine ⟨fun t ht hlt => ?_, Or.inr ?_⟩
    · by_contra hn
      have := le_csSup hbdd ⟨ht, hn⟩
      omega
    · rw [Int.toNat_natCast]; exact hmem.2
  · push_neg at hM
    exact ⟨fun t ht _ => hM t ht, Or.inl (by omega)⟩
theorem frobenius_singleton {d : ℕ} (hd : 0 < d) :
    frobenius {d} = -(d : ℤ) := by
  unfold frobenius
  rw [if_neg]
  · simp
  · push_neg
    intro t ht
    simp only [Finset.gcd_singleton, id, normalize_eq] at ht
    obtain ⟨k, rfl⟩ := ht
    rw [mul_comm, ← smul_eq_mul]
    exact nsmul_mem (gen_mem (Finset.mem_singleton_self d)) k
theorem frobenius_product_bound {S : Finset ℕ} (hS : S.Nonempty)
    (hp : ∀ a ∈ S, 0 < a) {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S)
    (hmin : ∀ s ∈ S, a ≤ s) (hmax : ∀ s ∈ S, s ≤ b) :
    frobenius S < (a : ℤ) * b := by
  have hapos := hp a ha
  have hbpos := hp b hb
  have hgpos := gcd_pos_of_pos hS hp
  have hdvd : ∀ s ∈ S, S.gcd id ∣ s := fun s hs => Finset.gcd_dvd hs
  set g := S.gcd id with hgdef
  let S' := S.image (· / g)
  have hp' : ∀ x ∈ S', 0 < x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.div_pos (Nat.le_of_dvd (hp s hs) (hdvd s hs)) hgpos
  have hg' : S'.gcd id = 1 := by
    rw [Finset.gcd_image]
    exact Finset.extract_gcd' id (· / g) ⟨a, ha, by simp; omega⟩
      (fun s hs => (Nat.mul_div_cancel' (hdvd s hs)).symm)
  have hscale : ∀ t ∈ Generated S', g * t ∈ Generated S := by
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [Nat.mul_div_cancel' (hdvd s hs)]
      exact gen_mem hs
    | zero => simpa using zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  obtain ⟨a', ha'⟩ := hdvd a ha
  obtain ⟨b', hb'⟩ := hdvd b hb
  have hda : a / g = a' := by rw [ha']; exact Nat.mul_div_cancel_left _ hgpos
  have hdb : b / g = b' := by rw [hb']; exact Nat.mul_div_cancel_left _ hgpos
  have hmulti : ∀ m, g ∣ m → a * b ≤ m → m ∈ Generated S := by
    intro m hm hab
    obtain ⟨t, rfl⟩ := hm
    apply hscale
    have ha'S : a' ∈ S' := hda ▸ Finset.mem_image_of_mem _ ha
    have hb'S : b' ∈ S' := hdb ▸ Finset.mem_image_of_mem _ hb
    refine frobenius_bound (b := b') ⟨a', ha'S⟩ hp' hg' ha'S ?_ ?_ ?_
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      rw [← hda]; exact Nat.div_le_div_right (hmin x hx)
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      rw [← hdb]; exact Nat.div_le_div_right (hmax x hx)
    · have h1 : a' * b' ≤ t := by
        rw [ha', hb'] at hab
        have : g * (a' * g * b') ≤ g * t := by nlinarith
        have := Nat.le_of_mul_le_mul_left this hgpos
        nlinarith
      have : ((a' * b' : ℕ) : ℤ) ≤ t := by exact_mod_cast h1
      push_cast at this
      nlinarith
  unfold frobenius
  split_ifs with hM
  · have hbdd : BddAbove {t : ℕ | g ∣ t ∧ t ∉ Generated S} :=
      ⟨a * b, fun t ⟨h1, h2⟩ => by
        by_contra h
        exact h2 (hmulti t h1 (le_of_lt (not_le.mp h)))⟩
    have hmem := Nat.sSup_mem hM hbdd
    have : sSup {t : ℕ | g ∣ t ∧ t ∉ Generated S} < a * b := by
      by_contra h
      exact hmem.2 (hmulti _ hmem.1 (not_lt.mp h))
    exact_mod_cast this
  · have : (0 : ℤ) < a * b := by positivity
    omega

-- PROOF 177-191. Eleven upper bounds in table order; the singleton 1 convention.
private theorem frob_le {S : Finset ℕ} {c : ℕ} (h : ∀ t : ℕ, c < t → t ∈ Generated S) :
    frobenius S ≤ c := by
  unfold frobenius
  split_ifs with hM
  · have : sSup {t : ℕ | S.gcd id ∣ t ∧ t ∉ Generated S} ≤ c :=
      csSup_le hM (fun t ⟨_, h2⟩ => by
        by_contra hc
        exact h2 (h t (by omega)))
    exact_mod_cast this
  · have : (0 : ℤ) ≤ ((S.gcd id : ℕ) : ℤ) := by positivity
    omega
private theorem gen_pair {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) {t : ℕ}
    (m k : ℕ) (h : t = m * a + k * b) : t ∈ Generated S := by
  rw [h, ← smul_eq_mul, ← smul_eq_mul]
  exact add_mem (nsmul_mem (gen_mem ha) m) (nsmul_mem (gen_mem hb) k)
theorem frobenius_table :
    frobenius {3,4} ≤ 5 ∧ frobenius {3,5} ≤ 7 ∧ frobenius {3,7} ≤ 11 ∧
    frobenius {4,5} ≤ 11 ∧ frobenius {4,7} ≤ 17 ∧ frobenius {5,7} ≤ 23 ∧
    frobenius {3,4,5} ≤ 2 ∧ frobenius {3,4,7} ≤ 5 ∧
    frobenius {3,5,7} ≤ 4 ∧ frobenius {4,5,7} ≤ 6 ∧
    frobenius {3,4,5,7} ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast frob_le (c := 5) fun t ht =>
      gen_pair (a := 3) (b := 4) (by simp) (by simp) ((t - 4 * (t % 3)) / 3) (t % 3) (by omega)
  · exact_mod_cast frob_le (c := 7) fun t ht =>
      gen_pair (a := 3) (b := 5) (by simp) (by simp) ((t - 5 * (2 * t % 3)) / 3) (2 * t % 3)
        (by omega)
  · exact_mod_cast frob_le (c := 11) fun t ht =>
      gen_pair (a := 3) (b := 7) (by simp) (by simp) ((t - 7 * (t % 3)) / 3) (t % 3) (by omega)
  · exact_mod_cast frob_le (c := 11) fun t ht =>
      gen_pair (a := 4) (b := 5) (by simp) (by simp) ((t - 5 * (t % 4)) / 4) (t % 4) (by omega)
  · exact_mod_cast frob_le (c := 17) fun t ht =>
      gen_pair (a := 4) (b := 7) (by simp) (by simp) ((t - 7 * (3 * t % 4)) / 4) (3 * t % 4)
        (by omega)
  · exact_mod_cast frob_le (c := 23) fun t ht =>
      gen_pair (a := 5) (b := 7) (by simp) (by simp) ((t - 7 * (3 * t % 5)) / 5) (3 * t % 5)
        (by omega)
  · exact_mod_cast frob_le (c := 2) fun t ht => by
      rcases (show t = 3 ∨ t = 4 ∨ t = 5 ∨ 5 < t by omega) with rfl | rfl | rfl | h
      · exact gen_mem (by simp)
      · exact gen_mem (by simp)
      · exact gen_mem (by simp)
      · exact gen_pair (a := 3) (b := 4) (by simp) (by simp) ((t - 4 * (t % 3)) / 3) (t % 3)
          (by omega)
  · exact_mod_cast frob_le (c := 5) fun t ht =>
      gen_pair (a := 3) (b := 4) (by simp) (by simp) ((t - 4 * (t % 3)) / 3) (t % 3) (by omega)
  · exact_mod_cast frob_le (c := 4) fun t ht => by
      rcases (show t = 5 ∨ t = 6 ∨ t = 7 ∨ 7 < t by omega) with rfl | rfl | rfl | h
      · exact gen_mem (by simp)
      · exact gen_pair (a := 3) (b := 5) (by simp) (by simp) 2 0 (by norm_num)
      · exact gen_mem (by simp)
      · exact gen_pair (a := 3) (b := 5) (by simp) (by simp) ((t - 5 * (2 * t % 3)) / 3)
          (2 * t % 3) (by omega)
  · exact_mod_cast frob_le (c := 6) fun t ht => by
      rcases (show t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ 11 < t by omega)
        with rfl | rfl | rfl | rfl | rfl | h
      · exact gen_mem (by simp)
      · exact gen_pair (a := 4) (b := 5) (by simp) (by simp) 2 0 (by norm_num)
      · exact gen_pair (a := 4) (b := 5) (by simp) (by simp) 1 1 (by norm_num)
      · exact gen_pair (a := 4) (b := 5) (by simp) (by simp) 0 2 (by norm_num)
      · exact gen_pair (a := 4) (b := 7) (by simp) (by simp) 1 1 (by norm_num)
      · exact gen_pair (a := 4) (b := 5) (by simp) (by simp) ((t - 5 * (t % 4)) / 4) (t % 4)
          (by omega)
  · exact_mod_cast frob_le (c := 2) fun t ht => by
      rcases (show t = 3 ∨ t = 4 ∨ t = 5 ∨ 5 < t by omega) with rfl | rfl | rfl | h
      · exact gen_mem (by simp)
      · exact gen_mem (by simp)
      · exact gen_mem (by simp)
      · exact gen_pair (a := 3) (b := 4) (by simp) (by simp) ((t - 4 * (t % 3)) / 3) (t % 3)
          (by omega)
theorem frobenius_one {S : Finset ℕ} (h : 1 ∈ S) :
    frobenius S = -1 := by
  have hg : S.gcd id = 1 := Nat.dvd_one.mp (Finset.gcd_dvd h)
  unfold frobenius
  rw [if_neg]
  · simp [hg]
  · push_neg
    intro t _
    rw [show t = t • 1 by simp]
    exact nsmul_mem (gen_mem h) t
private theorem mem_gen57 {t : ℕ} :
    t ∈ Generated {5,7} ↔ ∃ b < 5, 7 * b ≤ t ∧ 5 ∣ t - 7 * b := by
  rw [Generated, Finset.coe_insert, Finset.coe_singleton, AddSubmonoid.mem_closure_pair]
  constructor
  · rintro ⟨m, k, h⟩
    simp only [smul_eq_mul] at h
    exact ⟨k % 5, Nat.mod_lt _ (by omega), by omega, by omega⟩
  · rintro ⟨b, -, h1, ⟨a, ha⟩⟩
    exact ⟨a, b, by simp only [smul_eq_mul]; omega⟩
theorem gaps_5_7 : 4 ∉ Generated {5,7} ∧ 13 ∉ Generated {5,7} ∧
    23 ∉ Generated {5,7} := by
  simp only [mem_gen57]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨b, hb, h1, h2⟩ <;> interval_cases b <;> omega

-- PROOF 198-216. A segment is (component, entrance, exit).
abbrev Segment (n : ℕ) := Finset (Fin n) × (Fin n × Fin n)
def Skeleton (A : Matrix (Fin n) (Fin n) Bool) (s : List (Segment n)) :
    Prop :=
  s ≠ [] ∧ (∀ z ∈ s, z.1 ∈ components A ∧ z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1) ∧
    (s.map Prod.fst).Nodup ∧ s.IsChain (fun z w => A z.2.2 w.2.1 = true)
def Realizes (A : Matrix (Fin n) (Fin n) Bool) (s : List (Segment n))
    (x y : Fin n) (t : ℕ) : Prop :=
  (s.head?.map (fun z => z.2.1) = some x) ∧ (s.getLast?.map (fun z => z.2.2) = some y) ∧
    ∃ l : List ℕ, List.Forall₂ (fun z k => WalkIn A z.1 z.2.1 z.2.2 k) s l ∧
      t + 1 = s.length + l.sum
noncomputable def skelGenerators (A : Matrix (Fin n) (Fin n) Bool)
    (s : List (Segment n)) : Finset ℕ :=
  ((s.filter (fun z => decide (Active A z.1))).map (fun z => cyclicity A z.1)).toFinset
noncomputable def skelBound (A : Matrix (Fin n) (Fin n) Bool)
    (s : List (Segment n)) : ℕ :=
  ((s.filter (fun z => !decide (Active A z.1))).map (fun z => z.1.card)).sum +
    ((s.filter (fun z => decide (Active A z.1))).map
      (fun z => alpha A z.1 z.2.1 z.2.2 + 1)).sum +
    (frobenius (skelGenerators A s)).toNat
noncomputable def threshold (A : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  sSup ({n} ∪ {b | ∃ s, Skeleton A s ∧ (skelGenerators A s).Nonempty ∧ b = skelBound A s})

-- PROOF 198-223.
private noncomputable def compOf {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter
    (fun y => (∃ t, WalkIn A Finset.univ x y t) ∧ ∃ t, WalkIn A Finset.univ y x t)
private theorem compOf_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (x : Fin n) :
    compOf A x ∈ components A :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)
private theorem self_mem_compOf {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (x : Fin n) :
    x ∈ compOf A x :=
  comp_self A x
private theorem walk_cons_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} {t : ℕ} :
    WalkIn A K x y (t + 1) ↔ ∃ z, A x z = true ∧ x ∈ K ∧ WalkIn A K z y t := by
  constructor
  · rintro ⟨f, h0, h1, hK, hA⟩
    refine ⟨f 1, h0 ▸ hA 0 (by omega), h0 ▸ hK 0 (by omega), ?_⟩
    have := walk_sub hK hA (i := 1) (j := t + 1) (by omega) le_rfl
    rw [h1] at this
    simpa using this
  · rintro ⟨z, hxz, hx, hw⟩
    have h1 : WalkIn A K x z 1 := walk_succ_iff.mpr ⟨x, walk_refl hx, hxz, walk_left_mem hw⟩
    have := walk_append h1 hw
    rwa [add_comm] at this
private theorem realizes_head {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {seg : Segment n}
    {rest : List (Segment n)} {x y : Fin n} {t : ℕ} (h : Realizes A (seg :: rest) x y t) :
    seg.2.1 = x := by
  have := h.1
  simpa using this
private theorem realizes_single {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {seg : Segment n}
    {x y : Fin n} {t : ℕ} :
    Realizes A [seg] x y t ↔ seg.2.1 = x ∧ seg.2.2 = y ∧ WalkIn A seg.1 seg.2.1 seg.2.2 t := by
  unfold Realizes
  constructor
  · rintro ⟨h1, h2, l, hl, ht⟩
    obtain ⟨k, l', hk, hl', rfl⟩ := List.forall₂_cons_left_iff.mp hl
    obtain rfl := List.forall₂_nil_left_iff.mp hl'
    simp only [List.head?_cons, Option.map_some, Option.some.injEq, List.getLast?_singleton,
      List.length_singleton, List.sum_cons, List.sum_nil, add_zero] at h1 h2 ht
    refine ⟨h1, h2, ?_⟩
    rwa [show t = k by omega]
  · rintro ⟨h1, h2, hw⟩
    refine ⟨by simp [h1], by simp [h2], [t], List.Forall₂.cons hw List.Forall₂.nil, by simp; omega⟩
private theorem realizes_cons {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {seg seg' : Segment n}
    {rest : List (Segment n)} {x y : Fin n} {t : ℕ} :
    Realizes A (seg :: seg' :: rest) x y t ↔ seg.2.1 = x ∧ ∃ l0 t',
      WalkIn A seg.1 seg.2.1 seg.2.2 l0 ∧ Realizes A (seg' :: rest) seg'.2.1 y t' ∧
        t = l0 + 1 + t' := by
  unfold Realizes
  constructor
  · rintro ⟨h1, h2, l, hl, ht⟩
    obtain ⟨k, l', hk, hl', rfl⟩ := List.forall₂_cons_left_iff.mp hl
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h1
    rw [List.getLast?_cons_cons] at h2
    simp only [List.length_cons, List.sum_cons] at ht
    refine ⟨h1, k, rest.length + l'.sum, hk, ⟨by simp, h2, l', hl', ?_⟩, by omega⟩
    simp only [List.length_cons]
    omega
  · rintro ⟨h1, l0, t', hw, ⟨-, h2, l', hl', ht'⟩, rfl⟩
    refine ⟨by simp [h1], by rwa [List.getLast?_cons_cons], l0 :: l', List.Forall₂.cons hw hl', ?_⟩
    simp only [List.length_cons, List.sum_cons] at ht' ⊢
    omega
private theorem realizes_walk {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} :
    ∀ (s : List (Segment n)) (x y : Fin n) (t : ℕ),
      s.IsChain (fun z w => A z.2.2 w.2.1 = true) → Realizes A s x y t →
        WalkIn A Finset.univ x y t
  | [], x, y, t, _, h => by simp [Realizes] at h
  | [seg], x, y, t, _, h => by
    obtain ⟨h1, h2, hw⟩ := realizes_single.mp h
    subst h1 h2
    exact walk_mono (Finset.subset_univ _) hw
  | seg :: seg' :: rest, x, y, t, hc, h => by
    obtain ⟨h1, l0, t', hw, hr, rfl⟩ := realizes_cons.mp h
    rw [List.isChain_cons_cons] at hc
    have ih := realizes_walk (seg' :: rest) _ _ _ hc.2 hr
    have hb : WalkIn A Finset.univ seg.2.2 seg'.2.1 1 :=
      walk_succ_iff.mpr ⟨_, walk_refl (Finset.mem_univ _), hc.1, Finset.mem_univ _⟩
    subst h1
    exact walk_append (walk_append (walk_mono (Finset.subset_univ _) hw) hb) ih
private theorem realizes_reach {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} :
    ∀ (s : List (Segment n)) (x y : Fin n) (t : ℕ),
      (∀ z ∈ s, z.1 ∈ components A ∧ z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1) →
      s.IsChain (fun z w => A z.2.2 w.2.1 = true) → Realizes A s x y t →
        ∀ z ∈ s, ∀ w ∈ z.1, ∃ r, WalkIn A Finset.univ x w r
  | [], x, y, t, _, _, h => by simp [Realizes] at h
  | [seg], x, y, t, hm, _, h => by
    obtain ⟨h1, -, -⟩ := realizes_single.mp h
    intro z hz w hw
    rw [List.mem_singleton] at hz
    subst hz h1
    have := hm z (List.mem_singleton_self _)
    exact comp_reach this.1 this.2.1 hw
  | seg :: seg' :: rest, x, y, t, hm, hc, h => by
    obtain ⟨h1, l0, t', hw, hr, rfl⟩ := realizes_cons.mp h
    rw [List.isChain_cons_cons] at hc
    have hseg := hm seg (List.mem_cons_self ..)
    have ih := realizes_reach (seg' :: rest) _ _ _
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) hc.2 hr
    intro z hz w hwz
    subst h1
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact comp_reach hseg.1 hseg.2.1 hwz
    · obtain ⟨a, ha⟩ := comp_reach hseg.1 hseg.2.1 hseg.2.2
      obtain ⟨b, hb⟩ := ih z hz' w hwz
      have hbr : WalkIn A Finset.univ seg.2.2 seg'.2.1 1 :=
        walk_succ_iff.mpr ⟨_, walk_refl (Finset.mem_univ _), hc.1, Finset.mem_univ _⟩
      exact ⟨_, walk_append (walk_append ha hbr) hb⟩
theorem skeleton_decomposition (t : ℕ) :
    WalkIn A Finset.univ x y t ↔
      ∃ s, Skeleton A s ∧ Realizes A s x y t := by
  constructor
  · intro h
    induction t generalizing x with
    | zero =>
      obtain ⟨-, rfl⟩ := walk_zero_iff.mp h
      refine ⟨[(compOf A x, x, x)], ⟨by simp, ?_, by simp, List.isChain_singleton _⟩,
        realizes_single.mpr ⟨rfl, rfl, walk_refl (self_mem_compOf A x)⟩⟩
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨compOf_mem A x, self_mem_compOf A x, self_mem_compOf A x⟩
    | succ t ih =>
      obtain ⟨z, hxz, -, hw⟩ := walk_cons_iff.mp h
      obtain ⟨s, ⟨hne, hmem, hnd, hch⟩, hr⟩ := ih hw
      obtain ⟨seg, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hz : seg.2.1 = z := realizes_head hr
      have hseg := hmem seg (List.mem_cons_self ..)
      by_cases hx : x ∈ seg.1
      · refine ⟨(seg.1, x, seg.2.2) :: rest, ⟨by simp, ?_, ?_, ?_⟩, ?_⟩
        · intro w hw'
          rcases List.mem_cons.mp hw' with rfl | hw'
          · exact ⟨hseg.1, hx, hseg.2.2⟩
          · exact hmem w (List.mem_cons_of_mem _ hw')
        · simpa using hnd
        · cases rest with
          | nil => exact List.isChain_singleton _
          | cons seg' rest' =>
            rw [List.isChain_cons_cons] at hch ⊢
            exact hch
        · cases rest with
          | nil =>
            obtain ⟨-, h2, hw2⟩ := realizes_single.mp hr
            refine realizes_single.mpr ⟨rfl, h2, ?_⟩
            rw [hz] at hw2
            exact walk_cons_iff.mpr ⟨z, hxz, hx, hw2⟩
          | cons seg' rest' =>
            obtain ⟨-, l0, t', hw0, hr', ht'⟩ := realizes_cons.mp hr
            rw [hz] at hw0
            exact realizes_cons.mpr ⟨rfl, l0 + 1, t', walk_cons_iff.mpr ⟨z, hxz, hx, hw0⟩, hr',
              by omega⟩
      · refine ⟨(compOf A x, x, x) :: seg :: rest, ⟨by simp, ?_, ?_, ?_⟩, ?_⟩
        · intro w hw'
          rcases List.mem_cons.mp hw' with rfl | hw'
          · exact ⟨compOf_mem A x, self_mem_compOf A x, self_mem_compOf A x⟩
          · exact hmem w hw'
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hin => ?_, hnd⟩
          obtain ⟨w, hw', hweq⟩ := List.mem_map.mp hin
          have hxw : x ∈ w.1 := by rw [hweq]; exact self_mem_compOf A x
          obtain ⟨r, hrw⟩ := realizes_reach _ _ _ _ hmem hch hr w hw' x hxw
          have hzx : z ∈ compOf A x := by
            simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨1, walk_succ_iff.mpr ⟨x, walk_refl (Finset.mem_univ _), hxz,
              Finset.mem_univ _⟩⟩, ⟨r, hrw⟩⟩
          have hzseg : z ∈ seg.1 := hz ▸ hseg.2.1
          have heq : seg.1 = compOf A x := by
            by_contra hne'
            exact Finset.disjoint_left.mp
              ((components_partition (A := A)).2.1 _ hseg.1 _ (compOf_mem A x) hne') hzseg hzx
          exact hx (heq ▸ self_mem_compOf A x)
        · rw [List.isChain_cons_cons]
          exact ⟨hz ▸ hxz, hch⟩
        · exact realizes_cons.mpr ⟨rfl, 0, t, walk_refl (self_mem_compOf A x), hz ▸ hr, by omega⟩
  · rintro ⟨s, hs, hr⟩
    exact realizes_walk s x y t hs.2.2.2 hr
theorem skeletons_finite : {s | Skeleton A s}.Finite := by
  apply (List.finite_length_le (Segment n) (Fintype.card (Finset (Fin n)))).subset
  intro s hs
  have := hs.2.2.1.length_le_card
  simpa using this
theorem skeleton_size {s : List (Segment n)} (hs : Skeleton A s) :
    (s.map (fun z => z.1.card)).sum +
      ∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card = n := by
  obtain ⟨-, hmem, hnd, -⟩ := hs
  have h1 : (s.map (fun z => z.1.card)).sum = ∑ K ∈ (s.map Prod.fst).toFinset, K.card := by
    rw [List.sum_toFinset _ hnd, List.map_map]
    rfl
  have h2 : (s.map Prod.fst).toFinset = (components A).filter (fun K => K ∈ s.map Prod.fst) := by
    ext K
    simp only [List.mem_toFinset, Finset.mem_filter, iff_and_self]
    intro hK
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hK
    exact (hmem z hz).1
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
  obtain ⟨-, hdisj, hcov⟩ := components_partition (A := A)
  have := Finset.card_biUnion (s := components A) (t := id)
    (fun K hK L hL hne => hdisj K hK L hL hne)
  rw [hcov, Finset.card_univ, Fintype.card_fin] at this
  simpa using this.symm
private theorem bound_identity_aux {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∀ s : List (Segment n),
      ((((s.filter (fun z => !decide (Active A z.1))).map (fun z => z.1.card)).sum +
        ((s.filter (fun z => decide (Active A z.1))).map
          (fun z => alpha A z.1 z.2.1 z.2.2 + 1)).sum : ℕ) : ℤ) =
      ((s.map (fun z => z.1.card)).sum : ℤ) +
        ((s.filter (fun z => decide (Active A z.1))).map (fun z => beta A z.1 z.2.1 z.2.2)).sum
  | [] => by simp
  | z :: s => by
    have ih := bound_identity_aux A s
    by_cases hz : Active A z.1
    · simp only [List.filter_cons, hz, decide_true, Bool.not_true, if_true, List.map_cons,
        List.sum_cons, Bool.false_eq_true, if_false] at ih ⊢
      push_cast at ih ⊢
      have hb : beta A z.1 z.2.1 z.2.2 = (alpha A z.1 z.2.1 z.2.2 : ℤ) - ((z.1.card : ℤ) - 1) :=
        rfl
      rw [hb]
      linarith
    · simp only [List.filter_cons, hz, decide_false, Bool.not_false, if_true, List.map_cons,
        List.sum_cons, Bool.false_eq_true, if_false] at ih ⊢
      push_cast at ih ⊢
      linarith
theorem skeleton_bound_identity {s : List (Segment n)} (hs : Skeleton A s) :
    (skelBound A s : ℤ) =
      ((s.map (fun z => z.1.card)).sum : ℤ) +
      ((s.filter (fun z => decide (Active A z.1))).map
        (fun z => beta A z.1 z.2.1 z.2.2)).sum +
      max (frobenius (skelGenerators A s)) 0 := by
  unfold skelBound
  rw [← Int.toNat_eq_max, ← bound_identity_aux A s]
  push_cast
  ring
theorem threshold_spec :
    n ≤ threshold A ∧ ∀ s, Skeleton A s → (skelGenerators A s).Nonempty →
      skelBound A s ≤ threshold A := by
  have hfin : ({n} ∪ {b | ∃ s, Skeleton A s ∧ (skelGenerators A s).Nonempty ∧
      b = skelBound A s}).Finite := by
    apply Set.Finite.union (Set.finite_singleton n)
    apply ((skeletons_finite (A := A)).image (skelBound A)).subset
    rintro b ⟨s, hs, -, rfl⟩
    exact ⟨s, hs, rfl⟩
  have hbdd := hfin.bddAbove
  exact ⟨le_csSup hbdd (Or.inl rfl), fun s hs hS => le_csSup hbdd (Or.inr ⟨s, hs, hS, rfl⟩)⟩

-- PROOF 231-244; also the skeleton-specific form used in 464-477.
private noncomputable def skelBase {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (s : List (Segment n)) : ℕ :=
  ((s.filter (fun z => decide (Active A z.1))).map (fun z => alpha A z.1 z.2.1 z.2.2)).sum
private theorem skelBase_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (seg : Segment n)
    (rest : List (Segment n)) :
    skelBase A (seg :: rest) =
      (if Active A seg.1 then alpha A seg.1 seg.2.1 seg.2.2 else 0) + skelBase A rest := by
  unfold skelBase
  by_cases h : Active A seg.1 <;> simp [List.filter_cons, h]
private theorem skelGen_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (seg : Segment n)
    (rest : List (Segment n)) :
    skelGenerators A (seg :: rest) = if Active A seg.1 then
      insert (cyclicity A seg.1) (skelGenerators A rest) else skelGenerators A rest := by
  unfold skelGenerators
  by_cases h : Active A seg.1 <;> simp [List.filter_cons, h]
private theorem gen_insert {d : ℕ} {G : Finset ℕ} {r : ℕ} (h : r ∈ Generated (insert d G)) :
    ∃ q, ∃ r2 ∈ Generated G, r = d * q + r2 := by
  unfold Generated at h ⊢
  rw [Finset.coe_insert, Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.mem_sup] at h
  obtain ⟨y, hy, z, hz, rfl⟩ := h
  obtain ⟨q, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hy
  exact ⟨q, z, hz, by rw [smul_eq_mul, mul_comm]⟩
private theorem gen_empty {r : ℕ} (h : r ∈ Generated ∅) : r = 0 := by
  unfold Generated at h
  rw [Finset.coe_empty, AddSubmonoid.closure_empty] at h
  exact (AddSubmonoid.mem_bot).mp h
private theorem inactive_walk {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : ¬ Active A K) {a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) {t : ℕ} :
    WalkIn A K a b t ↔ a = b ∧ t = 0 :=
  (trivial_component hK h).2 a ha b hb t
private theorem inactive_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : ¬ Active A K) {a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) :
    a = b := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (trivial_component hK h).1
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb]
private theorem gen_realizes {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} :
    ∀ (s : List (Segment n)) (x y : Fin n),
      (∀ z ∈ s, z.1 ∈ components A ∧ z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1) →
      s.head?.map (fun z => z.2.1) = some x → s.getLast?.map (fun z => z.2.2) = some y →
      ∀ r ∈ Generated (skelGenerators A s), Realizes A s x y (s.length - 1 + skelBase A s + r)
  | [], x, y, _, hx, _, _, _ => by simp at hx
  | [seg], x, y, hm, hx, hy, r, hr => by
    have hseg := hm seg (List.mem_singleton_self _)
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hy
    rw [skelGen_cons] at hr
    rw [skelBase_cons]
    refine realizes_single.mpr ⟨hx, hy, ?_⟩
    by_cases hact : Active A seg.1
    · rw [if_pos hact] at hr ⊢
      obtain ⟨q, r2, hr2, rfl⟩ := gen_insert hr
      have : skelGenerators A [] = ∅ := rfl
      rw [this] at hr2
      rw [gen_empty hr2]
      simpa [skelBase] using (alpha_spec hseg.1 hact hseg.2.1 hseg.2.2).1 q
    · rw [if_neg hact] at hr ⊢
      have : skelGenerators A [] = ∅ := rfl
      rw [this] at hr
      rw [gen_empty hr]
      simp only [List.length_singleton, Nat.sub_self, add_zero, zero_add, skelBase,
        List.filter_nil, List.map_nil, List.sum_nil]
      exact (inactive_walk hseg.1 hact hseg.2.1 hseg.2.2).2
        ⟨inactive_eq hseg.1 hact hseg.2.1 hseg.2.2, rfl⟩
  | seg :: seg' :: rest, x, y, hm, hx, hy, r, hr => by
    have hseg := hm seg (List.mem_cons_self ..)
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
    rw [List.getLast?_cons_cons] at hy
    rw [skelGen_cons] at hr
    rw [skelBase_cons]
    have ih := gen_realizes (seg' :: rest) seg'.2.1 y
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) (by simp) hy
    by_cases hact : Active A seg.1
    · rw [if_pos hact] at hr ⊢
      obtain ⟨q, r2, hr2, rfl⟩ := gen_insert hr
      refine realizes_cons.mpr ⟨hx, _, _, (alpha_spec hseg.1 hact hseg.2.1 hseg.2.2).1 q,
        ih r2 hr2, ?_⟩
      simp only [List.length_cons]
      omega
    · rw [if_neg hact] at hr ⊢
      refine realizes_cons.mpr ⟨hx, 0, _, (inactive_walk hseg.1 hact hseg.2.1 hseg.2.2).2
        ⟨inactive_eq hseg.1 hact hseg.2.1 hseg.2.2, rfl⟩, ih r hr, ?_⟩
      simp only [List.length_cons]
      omega
private theorem realizes_mod {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (m : ℕ) :
    ∀ (s : List (Segment n)) (x y : Fin n) (u : ℕ),
      (∀ z ∈ s, z.1 ∈ components A ∧ z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1) →
      (∀ z ∈ s, Active A z.1 → m ∣ cyclicity A z.1) → Realizes A s x y u →
        Nat.ModEq m u (s.length - 1 + skelBase A s)
  | [], x, y, u, _, _, h => by simp [Realizes] at h
  | [seg], x, y, u, hm, hd, h => by
    have hseg := hm seg (List.mem_singleton_self _)
    obtain ⟨-, -, hw⟩ := realizes_single.mp h
    rw [skelBase_cons]
    by_cases hact : Active A seg.1
    · rw [if_pos hact]
      simp only [List.length_singleton, Nat.sub_self, zero_add, skelBase, List.filter_nil,
        List.map_nil, List.sum_nil, add_zero]
      exact Nat.ModEq.of_dvd (hd seg (List.mem_singleton_self _) hact)
        ((alpha_spec hseg.1 hact hseg.2.1 hseg.2.2).2.2 u hw)
    · rw [if_neg hact]
      obtain ⟨-, rfl⟩ := (inactive_walk hseg.1 hact hseg.2.1 hseg.2.2).1 hw
      rfl
  | seg :: seg' :: rest, x, y, u, hm, hd, h => by
    have hseg := hm seg (List.mem_cons_self ..)
    obtain ⟨-, l0, t', hw, hr, rfl⟩ := realizes_cons.mp h
    have ih := realizes_mod m (seg' :: rest) _ _ _ (fun z hz => hm z (List.mem_cons_of_mem _ hz))
      (fun z hz => hd z (List.mem_cons_of_mem _ hz)) hr
    rw [skelBase_cons]
    have h0 : Nat.ModEq m l0 (if Active A seg.1 then alpha A seg.1 seg.2.1 seg.2.2 else 0) := by
      by_cases hact : Active A seg.1
      · rw [if_pos hact]
        exact Nat.ModEq.of_dvd (hd seg (List.mem_cons_self ..) hact)
          ((alpha_spec hseg.1 hact hseg.2.1 hseg.2.2).2.2 l0 hw)
      · rw [if_neg hact]
        obtain ⟨-, rfl⟩ := (inactive_walk hseg.1 hact hseg.2.1 hseg.2.2).1 hw
        rfl
    have := (h0.add_right 1).add ih
    simp only [List.length_cons] at this ⊢
    convert this using 1
    omega
private theorem bound_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} :
    ∀ (s : List (Segment n)), (∀ z ∈ s, z.1.Nonempty) →
      s.length + skelBase A s ≤
        ((s.filter (fun z => !decide (Active A z.1))).map (fun z => z.1.card)).sum +
        ((s.filter (fun z => decide (Active A z.1))).map
          (fun z => alpha A z.1 z.2.1 z.2.2 + 1)).sum
  | [], _ => by simp [skelBase]
  | z :: s, hne => by
    have ih := bound_ge (A := A) s (fun w hw => hne w (List.mem_cons_of_mem _ hw))
    have hz := Finset.card_pos.mpr (hne z (List.mem_cons_self ..))
    rw [skelBase_cons]
    by_cases hact : Active A z.1
    · simp only [List.filter_cons, hact, decide_true, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
    · simp only [List.filter_cons, hact, decide_false, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
theorem skeleton_eventual {s : List (Segment n)} (hs : Skeleton A s)
    (hS : (skelGenerators A s).Nonempty) {t u : ℕ}
    (hu : Realizes A s x y u) (ht : skelBound A s ≤ t)
    (hr : Nat.ModEq ((skelGenerators A s).gcd id) t u) :
    Realizes A s x y t := by
  obtain ⟨hne, hmem, -, -⟩ := hs
  have hgens : ∀ z ∈ s, Active A z.1 → cyclicity A z.1 ∈ skelGenerators A s := by
    intro z hz hact
    unfold skelGenerators
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simpa using hact⟩, rfl⟩
  have hpos : ∀ a ∈ skelGenerators A s, 0 < a := by
    intro a ha
    unfold skelGenerators at ha
    rw [List.mem_toFinset] at ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
    exact (cyclicity_spec (hmem z hz1).1 (by simpa using hz2)).1
  have hmod := realizes_mod ((skelGenerators A s).gcd id) s x y u hmem
    (fun z hz hact => Finset.gcd_dvd (hgens z hz hact)) hu
  have hB := bound_ge (A := A) s (fun z hz =>
    (components_partition (A := A)).1 _ (hmem z hz).1)
  have hlen : 1 ≤ s.length := List.length_pos_of_ne_nil hne
  have hsb : s.length + skelBase A s + (frobenius (skelGenerators A s)).toNat ≤ t := by
    unfold skelBound at ht
    omega
  have hmodt := hr.trans hmod
  have htB : s.length - 1 + skelBase A s ≤ t := by omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' htB).mp hmodt.symm
  have hF := Int.self_le_toNat (frobenius (skelGenerators A s))
  have hrmem : t - (s.length - 1 + skelBase A s) ∈ Generated (skelGenerators A s) :=
    (frobenius_spec hS hpos).1 _ ⟨k, hk⟩ (by omega)
  have := gen_realizes s x y hmem hu.1 hu.2.1 _ hrmem
  rwa [show s.length - 1 + skelBase A s + (t - (s.length - 1 + skelBase A s)) = t by omega]
    at this
private theorem length_le_sum_card {n : ℕ} : ∀ (s : List (Segment n)),
    (∀ z ∈ s, z.1.Nonempty) → s.length ≤ (s.map (fun z => z.1.card)).sum
  | [], _ => by simp
  | z :: s, hne => by
    have ih := length_le_sum_card s (fun w hw => hne w (List.mem_cons_of_mem _ hw))
    have hz := Finset.card_pos.mpr (hne z (List.mem_cons_self ..))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
theorem structural_periodicity (hn : 1 ≤ n) :
    PeriodFrom A (threshold A) (cyclePeriod A) := by
  intro t ht
  obtain ⟨hnT, hbound⟩ := threshold_spec (A := A)
  funext x y
  have key : ∀ s u v, Skeleton A s → Realizes A s x y u → n ≤ u →
      Nat.ModEq (cyclePeriod A) u v → threshold A ≤ v → Realizes A s x y v := by
    intro s u v hs hu hnu huv hv
    have hS : (skelGenerators A s).Nonempty := by
      by_contra hS0
      rw [Finset.not_nonempty_iff_eq_empty] at hS0
      have hnoact : ∀ z ∈ s, ¬ Active A z.1 := by
        intro z hz hact
        have : cyclicity A z.1 ∈ skelGenerators A s := by
          unfold skelGenerators
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simpa using hact⟩, rfl⟩
        rw [hS0] at this
        simp at this
      have hm := realizes_mod 0 s x y u hs.2.1 (fun z hz hact => absurd hact (hnoact z hz)) hu
      have hbase : skelBase A s = 0 := by
        unfold skelBase
        rw [List.filter_eq_nil_iff.mpr (fun z hz => by simpa using hnoact z hz)]
        rfl
      rw [hbase, Nat.modEq_zero_iff] at hm
      have h1 := skeleton_size hs
      have h2 := length_le_sum_card s (fun z hz =>
        (components_partition (A := A)).1 _ (hs.2.1 z hz).1)
      omega
    apply skeleton_eventual hs hS hu (le_trans (hbound s hs hS) hv)
    have hg : (skelGenerators A s).gcd id ∣ cyclePeriod A := by
      obtain ⟨d, hd⟩ := hS
      refine dvd_trans (Finset.gcd_dvd hd) ?_
      unfold skelGenerators at hd
      rw [List.mem_toFinset] at hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
      exact (cyclePeriod_spec (A := A)).2 _ (hs.2.1 z hz1).1 (by simpa using hz2)
    exact (Nat.ModEq.of_dvd hg huv).symm
  rw [Bool.eq_iff_iff, ← walk_univ, ← walk_univ, skeleton_decomposition, skeleton_decomposition]
  have hmod : Nat.ModEq (cyclePeriod A) t (t + cyclePeriod A) := (Nat.add_mod_right t _).symm
  constructor
  · rintro ⟨s, hs, hr⟩
    exact ⟨s, hs, key s t _ hs hr (by omega) hmod (by omega)⟩
  · rintro ⟨s, hs, hr⟩
    exact ⟨s, hs, key s _ t hs hr (by omega) hmod.symm ht⟩
theorem structural_count (hn : 1 ≤ n) :
    numPowers A ≤ threshold A + cyclePeriod A - 1 ∧ period A ∣ cyclePeriod A := by
  have hT := (threshold_spec (A := A)).1
  have hp := (cyclePeriod_spec (A := A)).1
  have hper := structural_periodicity (A := A) hn
  exact ⟨periodic_count (by omega) hp hper,
    ((orbit_spec A).2.2.2.2.2 _ _ (by omega) hp hper).2⟩

-- PROOF 250-252,258-268. List retains repeated (size,cyclicity) pairs.
noncomputable def profile (A : Matrix (Fin n) (Fin n) Bool) :
    List (ℕ × ℕ) :=
  ((components A).filter (fun K => Active A K)).toList.map (fun K => (K.card, cyclicity A K))
def defectCost (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun sd => if sd.2 < sd.1 then sd.2 * ((sd.1 - sd.2) ^ 2 + 1) else 0)).sum
def primeWeight (p : ℕ) : ℕ := p.factorization.sum (fun q a => q ^ a)
private theorem sum_card_components {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    ∑ K ∈ components A, K.card = n := by
  obtain ⟨-, hdisj, hcov⟩ := components_partition (A := A)
  have := Finset.card_biUnion (s := components A) (t := id)
    (fun K hK L hL hne => hdisj K hK L hL hne)
  rw [hcov, Finset.card_univ, Fintype.card_fin] at this
  simpa using this.symm
theorem profile_spec :
    (∀ sd ∈ profile A, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1) ∧
    ((profile A).map Prod.fst).sum ≤ n ∧
    (profile A).toFinset.lcm Prod.snd = cyclePeriod A := by
  refine ⟨?_, ?_, ?_⟩
  · intro sd hsd
    unfold profile at hsd
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hsd
    rw [Finset.mem_toList, Finset.mem_filter] at hK
    obtain ⟨h1, h2, -⟩ := cyclicity_spec hK.1 hK.2
    exact ⟨h1, h2⟩
  · unfold profile
    rw [List.map_map, Finset.sum_map_toList]
    calc ∑ K ∈ (components A).filter (fun K => Active A K),
          (Prod.fst ∘ fun K => (K.card, cyclicity A K)) K
        = ∑ K ∈ (components A).filter (fun K => Active A K), K.card := rfl
      _ ≤ ∑ K ∈ components A, K.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n := sum_card_components A
  · unfold profile cyclePeriod
    have : (((components A).filter (fun K => Active A K)).toList.map
        (fun K => (K.card, cyclicity A K))).toFinset =
        ((components A).filter (fun K => Active A K)).image (fun K => (K.card, cyclicity A K)) := by
      ext p
      simp
    rw [this, Finset.lcm_image]
    rfl
theorem crude_threshold (hn : 1 ≤ n) :
    threshold A ≤ n + defectCost (profile A) + n^2 / 4 := by sorry
private theorem primeWeight_eq (p : ℕ) :
    primeWeight p = ∑ q ∈ p.primeFactors, q ^ p.factorization q := by
  unfold primeWeight
  rw [Finsupp.sum, Nat.support_factorization]
private theorem sum_le_prod_of_two_le {S : Finset ℕ} {f : ℕ → ℕ} (h : ∀ q ∈ S, 2 ≤ f q) :
    ∑ q ∈ S, f q ≤ ∏ q ∈ S, f q := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have ih' := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    by_cases hS : S = ∅
    · subst hS
      simp
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have h2 : 2 ≤ ∑ q ∈ S, f q :=
        le_trans (h b (Finset.mem_insert_of_mem hb)) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb)
      nlinarith
private theorem primeWeight_le_self {d : ℕ} (hd : 0 < d) : primeWeight d ≤ d := by
  rw [primeWeight_eq]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp hd)]
  rw [Finsupp.prod, Nat.support_factorization]
  apply sum_le_prod_of_two_le
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hpos : 0 < d.factorization q := Nat.Prime.factorization_pos_of_dvd hqp
    (Nat.pos_iff_ne_zero.mp hd) (Nat.dvd_of_mem_primeFactors hq)
  calc 2 ≤ q := hqp.two_le
    _ = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ d.factorization q := Nat.pow_le_pow_right hqp.pos hpos
private theorem primeWeight_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight (Nat.lcm a b) ≤ primeWeight a + primeWeight b := by
  unfold primeWeight
  rw [Nat.factorization_lcm ha hb]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.support_sup]
  have hA : ∑ q ∈ a.factorization.support, q ^ a.factorization q =
      ∑ q ∈ a.factorization.support ∪ b.factorization.support,
        (if q ∈ a.factorization.support then q ^ a.factorization q else 0) :=
    calc ∑ q ∈ a.factorization.support, q ^ a.factorization q
        = ∑ q ∈ a.factorization.support,
            (if q ∈ a.factorization.support then q ^ a.factorization q else 0) :=
          Finset.sum_congr rfl (fun x hx => (if_pos hx).symm)
      _ = _ := Finset.sum_subset Finset.subset_union_left (fun x _ hx => if_neg hx)
  have hB : ∑ q ∈ b.factorization.support, q ^ b.factorization q =
      ∑ q ∈ a.factorization.support ∪ b.factorization.support,
        (if q ∈ b.factorization.support then q ^ b.factorization q else 0) :=
    calc ∑ q ∈ b.factorization.support, q ^ b.factorization q
        = ∑ q ∈ b.factorization.support,
            (if q ∈ b.factorization.support then q ^ b.factorization q else 0) :=
          Finset.sum_congr rfl (fun x hx => (if_pos hx).symm)
      _ = _ := Finset.sum_subset Finset.subset_union_right (fun x _ hx => if_neg hx)
  rw [hA, hB, ← Finset.sum_add_distrib]
  set Sa := a.factorization.support
  set Sb := b.factorization.support
  apply Finset.sum_le_sum
  intro q hq
  simp only [Finsupp.sup_apply]
  by_cases h1 : q ∈ Sa <;> by_cases h2 : q ∈ Sb
  · simp only [h1, h2, if_true]
    rcases le_total (a.factorization q) (b.factorization q) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · have : b.factorization q = 0 := Finsupp.notMem_support_iff.mp h2
    simp [h1, h2, this]
  · have : a.factorization q = 0 := Finsupp.notMem_support_iff.mp h1
    simp [h1, h2, this]
  · exact absurd hq (by simp [Finset.mem_union, h1, h2])
theorem weight_budget {L : List (ℕ × ℕ)}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1) :
    primeWeight (L.toFinset.lcm Prod.snd) ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [primeWeight]
  | cons x L ih =>
    rw [List.toFinset_cons, Finset.lcm_insert, List.map_cons, List.sum_cons]
    have hx := hv x (List.mem_cons_self ..)
    have ih' := ih (fun sd h => hv sd (List.mem_cons_of_mem _ h))
    have hm : L.toFinset.lcm Prod.snd ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨y, hy, hy0⟩ := h0
      have := (hv y (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy))).1
      omega
    calc primeWeight (lcm x.2 (L.toFinset.lcm Prod.snd))
        = primeWeight (Nat.lcm x.2 (L.toFinset.lcm Prod.snd)) := rfl
      _ ≤ primeWeight x.2 + primeWeight (L.toFinset.lcm Prod.snd) :=
          primeWeight_lcm (by omega) hm
      _ ≤ x.2 + (L.map Prod.snd).sum := add_le_add (primeWeight_le_self (by omega)) ih'
private theorem list_sub_sum : ∀ L : List (ℕ × ℕ), (∀ sd ∈ L, sd.2 ≤ sd.1) →
    (L.map (fun sd => sd.1 - sd.2)).sum + (L.map Prod.snd).sum = (L.map Prod.fst).sum
  | [], _ => by simp
  | x :: L, h => by
    have ih := list_sub_sum L (fun sd hsd => h sd (List.mem_cons_of_mem _ hsd))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    omega
theorem defect_budget (hp : 1 < cyclePeriod A) :
    primeWeight (cyclePeriod A) ≤ n ∧
    ((profile A).map (fun sd => sd.1 - sd.2)).sum ≤ n - primeWeight (cyclePeriod A) := by
  obtain ⟨hv, hs, hl⟩ := profile_spec (A := A)
  have hw := weight_budget hv
  rw [hl] at hw
  have key := list_sub_sum (profile A) (fun sd hsd => (hv sd hsd).2)
  omega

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
private def stepR : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: R, m => (if m % 2 = 1 then r else 0) ||| stepR R (m / 2)
private theorem testBit_stepR (R : List ℕ) (m y : ℕ) :
    (stepR R m).testBit y = true ↔
      ∃ k < R.length, m.testBit k = true ∧ (R.getD k 0).testBit y = true := by
  induction R generalizing m with
  | nil => simp [stepR]
  | cons r R ih =>
    simp only [stepR, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨k, hk, h1, h2⟩)
      · split_ifs at h with hm
        · exact ⟨0, by simp, by simp [Nat.testBit_zero, hm], by simpa using h⟩
        · simp at h
      · exact ⟨k + 1, by simp; omega, by rwa [Nat.testBit_succ], by simpa using h2⟩
    · rintro ⟨k, hk, h1, h2⟩
      cases k with
      | zero =>
        left
        have : m % 2 = 1 := by simpa [Nat.testBit_zero] using h1
        simpa [this] using h2
      | succ k =>
        right
        exact ⟨k, by simp at hk; omega, by rwa [← Nat.testBit_succ], by simpa using h2⟩
private theorem boolPow_eq_testBit {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (R : List ℕ)
    (hlen : R.length = n) (hR : ∀ k j : Fin n, A k j = (R.getD k 0).testBit j) (t : ℕ)
    (x y : Fin n) : boolPow A t x y = ((stepR R)^[t] (2 ^ (x : ℕ))).testBit y := by
  induction t generalizing y with
  | zero =>
    simp only [boolPow, Function.iterate_zero, id, Nat.testBit_two_pow]
    rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
  | succ t ih =>
    rw [Function.iterate_succ_apply', Bool.eq_iff_iff, testBit_stepR]
    simp only [boolPow, boolMul, decide_eq_true_eq]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨k, by omega, by rw [← ih]; exact h1, by rw [← hR]; exact h2⟩
    · rintro ⟨k, hk, h1, h2⟩
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · rw [ih]; exact h1
      · rw [hR]; exact h2
private def checkLoop (R : List ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | N + 1, s, m => P s m && checkLoop R P N (s + 1) (stepR R m)
private theorem checkLoop_spec (R : List ℕ) (P : ℕ → ℕ → Bool) (N s m : ℕ)
    (h : checkLoop R P N s m = true) : ∀ i < N, P (s + i) ((stepR R)^[i] m) = true := by
  induction N generalizing s m with
  | zero => intro i hi; omega
  | succ N ih =>
    simp only [checkLoop, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [Function.iterate_succ_apply, show s + (i + 1) = (s + 1) + i by omega]
      exact ih (s + 1) (stepR R m) h.2 i (by omega)
private theorem boolPow_reduce {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T q : ℕ}
    (h : PeriodFrom A T q) (t : ℕ) (ht : T ≤ t) :
    boolPow A t = boolPow A (T + (t - T) % q) := by
  rw [periodFrom_mul h ((t - T) / q) (T + (t - T) % q) (by omega)]
  congr 1
  have := Nat.mod_add_div (t - T) q
  omega
private theorem periodFrom_of_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T q : ℕ}
    (h : boolPow A T = boolPow A (T + q)) : PeriodFrom A T q := by
  intro t ht
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  calc boolPow A (T + u) = boolMul (boolPow A T) (boolPow A u) := by rw [boolPow_add]
    _ = boolMul (boolPow A (T + q)) (boolPow A u) := by rw [h]
    _ = boolPow A (T + u + q) := by rw [← boolPow_add]; congr 1; omega
private theorem modEq_of_dvd_iff {q t u : ℕ} (hq : 0 < q)
    (h : ∀ m, q ∣ t + m ↔ q ∣ u + m) : Nat.ModEq q t u := by
  have h1 : q ∣ t + (q * (t + 1) - t) := by
    rw [show t + (q * (t + 1) - t) = q * (t + 1) by
      have : t ≤ q * (t + 1) := by nlinarith
      omega]
    exact dvd_mul_right _ _
  have h2 := (h _).1 h1
  exact Nat.ModEq.add_right_cancel' _
    ((Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm)
private theorem diag_all {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {R : List ℕ}
    (hlen : R.length = n) (hR : ∀ k j : Fin n, A k j = (R.getD k 0).testBit j) {T : ℕ}
    (hper : PeriodFrom A T 420) (x : Fin n) (q : ℕ) (hq : q ∣ 420)
    (hchk : checkLoop R (fun s m => m.testBit x == (s % q == 0)) (T + 420) 0
      (2 ^ (x : ℕ)) = true) (s : ℕ) :
    boolPow A s x x = decide (q ∣ s) := by
  have small : ∀ s < T + 420, boolPow A s x x = decide (q ∣ s) := by
    intro s hs
    have := checkLoop_spec _ _ _ _ _ hchk s hs
    rw [boolPow_eq_testBit A R hlen hR]
    simp only [zero_add, beq_iff_eq] at this
    rw [this, Bool.eq_iff_iff, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
    simp
  by_cases hs : s < T + 420
  · exact small s hs
  · rw [boolPow_reduce hper s (by omega), small _ (by omega)]
    have e : s = T + (s - T) % 420 + 420 * ((s - T) / 420) := by omega
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    conv_rhs => rw [e]
    rw [Nat.dvd_add_left (dvd_mul_of_dvd_left hq _)]
private theorem modEq420_of_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {t u : ℕ}
    (h : boolPow A t = boolPow A u) (x3 x4 x5 x7 : Fin n)
    (hd : ∀ s, boolPow A s x3 x3 = decide (3 ∣ s) ∧ boolPow A s x4 x4 = decide (4 ∣ s) ∧
      boolPow A s x5 x5 = decide (5 ∣ s) ∧ boolPow A s x7 x7 = decide (7 ∣ s)) :
    Nat.ModEq 420 t u := by
  have hm : ∀ m, boolPow A (t + m) = boolPow A (u + m) := fun m => by
    rw [boolPow_add, boolPow_add, h]
  have h3 : Nat.ModEq 3 t u := modEq_of_dvd_iff (by norm_num) fun m => by
    have := (hd (t + m)).1; rw [hm, (hd (u + m)).1] at this; simpa using this.symm
  have h4 : Nat.ModEq 4 t u := modEq_of_dvd_iff (by norm_num) fun m => by
    have := (hd (t + m)).2.1; rw [hm, (hd (u + m)).2.1] at this; simpa using this.symm
  have h5 : Nat.ModEq 5 t u := modEq_of_dvd_iff (by norm_num) fun m => by
    have := (hd (t + m)).2.2.1; rw [hm, (hd (u + m)).2.2.1] at this; simpa using this.symm
  have h7 : Nat.ModEq 7 t u := modEq_of_dvd_iff (by norm_num) fun m => by
    have := (hd (t + m)).2.2.2; rw [hm, (hd (u + m)).2.2.2] at this; simpa using this.symm
  unfold Nat.ModEq at h3 h4 h5 h7 ⊢
  omega
private def genB (k : ℕ) : Bool :=
  (List.range 5).any (fun b => Nat.ble (7 * b) k && (k - 7 * b) % 5 == 0)
private theorem genB_iff (k : ℕ) : genB k = true ↔ k ∈ Generated {5,7} := by
  rw [mem_gen57]
  simp [genB, List.any_eq_true, Nat.dvd_iff_mod_eq_zero]
private theorem offsets_all {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {R : List ℕ}
    (hlen : R.length = n) (hR : ∀ k j : Fin n, A k j = (R.getD k 0).testBit j) {T c : ℕ}
    (hper : PeriodFrom A T 420) (hc : c + 24 ≤ T) (x y : Fin n)
    (hchk : checkLoop R (fun s m => m.testBit y == (Nat.ble c s && genB (s - c))) (T + 420) 0
      (2 ^ (x : ℕ)) = true) (t : ℕ) :
    boolPow A t x y = true ↔ ∃ r ∈ Generated {5,7}, t = c + r := by
  have hrhs : ∀ s, (∃ r ∈ Generated {5,7}, s = c + r) ↔ (Nat.ble c s && genB (s - c)) = true := by
    intro s
    simp only [Bool.and_eq_true, Nat.ble_eq, genB_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by omega, by simpa using hr⟩
    · rintro ⟨h1, h2⟩
      exact ⟨s - c, h2, by omega⟩
  have small : ∀ s < T + 420, boolPow A s x y = (Nat.ble c s && genB (s - c)) := by
    intro s hs
    have := checkLoop_spec _ _ _ _ _ hchk s hs
    rw [boolPow_eq_testBit A R hlen hR]
    simpa using this
  have big : ∀ k, 24 ≤ k → genB k = true := by
    intro k hk
    rw [genB_iff, mem_gen57]
    exact ⟨(3 * k) % 5, by omega, by omega, by omega⟩
  rw [hrhs]
  by_cases ht : t < T + 420
  · rw [small t ht]
  · rw [boolPow_reduce hper t (by omega), small _ (by omega)]
    simp only [Bool.and_eq_true, Nat.ble_eq]
    constructor <;> intro _ <;> exact ⟨by omega, big _ (by omega)⟩
private def rows19 : List ℕ :=
  [2, 4, 1, 16, 32, 64, 8, 256, 512, 1024, 2048, 4224, 8192, 16384, 32768, 65536, 131072,
    262144, 4096]
private theorem rows19_spec : ∀ k j : Fin 19, D19 k j = (rows19.getD k 0).testBit j := by
  unfold D19
  decide +kernel
private theorem per19_check : ∀ x : Fin 19, (stepR rows19)^[35] (2 ^ (x : ℕ)) =
    (stepR rows19)^[455] (2 ^ (x : ℕ)) := by
  decide +kernel
private theorem periodFrom19 : PeriodFrom D19 35 420 := by
  apply periodFrom_of_eq
  funext x y
  rw [boolPow_eq_testBit D19 rows19 rfl rows19_spec, boolPow_eq_testBit D19 rows19 rfl rows19_spec,
    per19_check x]
private theorem diag19 (s : ℕ) :
    boolPow D19 s 0 0 = decide (3 ∣ s) ∧ boolPow D19 s 3 3 = decide (4 ∣ s) ∧
      boolPow D19 s 7 7 = decide (5 ∣ s) ∧ boolPow D19 s 12 12 = decide (7 ∣ s) :=
  ⟨diag_all (A := D19) (R := rows19) rfl rows19_spec periodFrom19 0 3 (by norm_num) (by decide +kernel) s,
    diag_all (A := D19) (R := rows19) rfl rows19_spec periodFrom19 3 4 (by norm_num) (by decide +kernel) s,
    diag_all (A := D19) (R := rows19) rfl rows19_spec periodFrom19 7 5 (by norm_num) (by decide +kernel) s,
    diag_all (A := D19) (R := rows19) rfl rows19_spec periodFrom19 12 7 (by norm_num) (by decide +kernel) s⟩
theorem witness_residues19 {t u : ℕ}
    (h : boolPow D19 t = boolPow D19 u) : Nat.ModEq 420 t u :=
  modEq420_of_diag h 0 3 7 12 diag19
private def rows20 : List ℕ := rows19 ++ [128]
private theorem rows20_spec : ∀ k j : Fin 20, D20 k j = (rows20.getD k 0).testBit j := by
  unfold D20
  decide +kernel
private theorem per20_check : ∀ x : Fin 20, (stepR rows20)^[36] (2 ^ (x : ℕ)) =
    (stepR rows20)^[456] (2 ^ (x : ℕ)) := by
  decide +kernel
private theorem periodFrom20 : PeriodFrom D20 36 420 := by
  apply periodFrom_of_eq
  funext x y
  rw [boolPow_eq_testBit D20 rows20 rfl rows20_spec, boolPow_eq_testBit D20 rows20 rfl rows20_spec,
    per20_check x]
private theorem diag20 (s : ℕ) :
    boolPow D20 s 0 0 = decide (3 ∣ s) ∧ boolPow D20 s 3 3 = decide (4 ∣ s) ∧
      boolPow D20 s 7 7 = decide (5 ∣ s) ∧ boolPow D20 s 12 12 = decide (7 ∣ s) :=
  ⟨diag_all (A := D20) (R := rows20) rfl rows20_spec periodFrom20 0 3 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := D20) (R := rows20) rfl rows20_spec periodFrom20 3 4 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := D20) (R := rows20) rfl rows20_spec periodFrom20 7 5 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := D20) (R := rows20) rfl rows20_spec periodFrom20 12 7 (by norm_num)
      (by decide +kernel) s⟩
theorem witness_residues20 {t u : ℕ}
    (h : boolPow D20 t = boolPow D20 u) : Nat.ModEq 420 t u :=
  modEq420_of_diag h 0 3 7 12 diag20
private def offX (c : ℕ) : ℕ := if c ≤ 5 then 12 - c else if c ≤ 11 then 7 else 19
private def offY (c : ℕ) : ℕ := if c ≤ 5 then 12 else if c ≤ 11 then 7 + c else 18
private theorem off19_check : ∀ c < 12, 1 ≤ c →
    checkLoop rows19 (fun s m => m.testBit (offY c) == (Nat.ble c s && genB (s - c))) (35 + 420) 0
      (2 ^ offX c) = true := by
  decide +kernel
theorem witness_offsets19 {c : ℕ} (hc : c ∈ Finset.Icc 1 11) :
    ∃ x y : Fin 19, ∀ t,
      boolPow D19 t x y = true ↔ ∃ r ∈ Generated {5,7}, t = c + r := by
  rw [Finset.mem_Icc] at hc
  have hx : offX c < 19 := by unfold offX; split_ifs <;> omega
  have hy : offY c < 19 := by unfold offY; split_ifs <;> omega
  exact ⟨⟨offX c, hx⟩, ⟨offY c, hy⟩, offsets_all (A := D19) (R := rows19) rfl rows19_spec
    periodFrom19 (by omega) _ _ (off19_check c (by omega) hc.1)⟩
private theorem off20_check : ∀ c < 13, 1 ≤ c →
    checkLoop rows20 (fun s m => m.testBit (offY c) == (Nat.ble c s && genB (s - c))) (36 + 420) 0
      (2 ^ offX c) = true := by
  decide +kernel
theorem witness_offsets20 {c : ℕ} (hc : c ∈ Finset.Icc 1 12) :
    ∃ x y : Fin 20, ∀ t,
      boolPow D20 t x y = true ↔ ∃ r ∈ Generated {5,7}, t = c + r := by
  rw [Finset.mem_Icc] at hc
  have hx : offX c < 20 := by unfold offX; split_ifs <;> omega
  have hy : offY c < 20 := by unfold offY; split_ifs <;> omega
  exact ⟨⟨offX c, hx⟩, ⟨offY c, hy⟩, offsets_all (A := D20) (R := rows20) rfl rows20_spec
    periodFrom20 (by omega) _ _ (off20_check c (by omega) hc.1)⟩
private theorem sep19_check : ∀ t < 35, 1 ≤ t → ∃ y : Fin 19,
    ((stepR rows19)^[t] (2 ^ 7)).testBit y ≠ ((stepR rows19)^[t + 420] (2 ^ 7)).testBit y := by
  decide +kernel
theorem witness_separates19 {t : ℕ} (ht : t ∈ Finset.Icc 1 34) :
    boolPow D19 t ≠ boolPow D19 (t + 420) := by
  rw [Finset.mem_Icc] at ht
  intro h
  obtain ⟨y, hy⟩ := sep19_check t (by omega) ht.1
  apply hy
  have e := congrFun (congrFun h 7) y
  rwa [boolPow_eq_testBit D19 rows19 rfl rows19_spec,
    boolPow_eq_testBit D19 rows19 rfl rows19_spec] at e
private theorem sep20_check : ∀ t < 36, 1 ≤ t → ∃ y : Fin 20,
    ((stepR rows20)^[t] (2 ^ 19)).testBit y ≠ ((stepR rows20)^[t + 420] (2 ^ 19)).testBit y := by
  decide +kernel
theorem witness_separates20 {t : ℕ} (ht : t ∈ Finset.Icc 1 35) :
    boolPow D20 t ≠ boolPow D20 (t + 420) := by
  rw [Finset.mem_Icc] at ht
  intro h
  obtain ⟨y, hy⟩ := sep20_check t (by omega) ht.1
  apply hy
  have e := congrFun (congrFun h 19) y
  rwa [boolPow_eq_testBit D20 rows20 rfl rows20_spec,
    boolPow_eq_testBit D20 rows20 rfl rows20_spec] at e
private theorem injOn_of_sep {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {b : ℕ} (hb : b ≤ 840)
    (hres : ∀ t u, boolPow A t = boolPow A u → Nat.ModEq 420 t u)
    (hsep : ∀ t, 1 ≤ t → t + 420 ≤ b → boolPow A t ≠ boolPow A (t + 420)) :
    Set.InjOn (boolPow A) (Set.Icc 1 b) := by
  intro i hi j hj h
  have hm := hres i j h
  unfold Nat.ModEq at hm
  rcases lt_trichotomy i j with hij | hij | hij
  · have e : j = i + 420 := by simp only [Set.mem_Icc] at hi hj; omega
    exact absurd (e ▸ h) (hsep i hi.1 (by simp only [Set.mem_Icc] at hj; omega))
  · exact hij
  · have e : i = j + 420 := by simp only [Set.mem_Icc] at hi hj; omega
    exact absurd (e ▸ h.symm) (hsep j hj.1 (by simp only [Set.mem_Icc] at hi; omega))
theorem witness_injective19 : Set.InjOn (boolPow D19) (Set.Icc 1 454) :=
  injOn_of_sep (by norm_num) (fun _ _ h => witness_residues19 h)
    (fun t h1 h2 => witness_separates19 (by rw [Finset.mem_Icc]; omega))
theorem witness_injective20 : Set.InjOn (boolPow D20) (Set.Icc 1 455) :=
  injOn_of_sep (by norm_num) (fun _ _ h => witness_residues20 h)
    (fun t h1 h2 => witness_separates20 (by rw [Finset.mem_Icc]; omega))

-- PROOF 436-441. Finite generation is an explicit intermediate obligation.
theorem finite_closed_gcd (hK : K ∈ components A) (h : Active A K) (hx : x ∈ K) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S.gcd id = cyclicity A K ∧
      ∀ t ∈ S, 0 < t ∧ WalkIn A K x x t := by
  obtain ⟨h1, h2⟩ := closed_gcd_aux hK h hx
  refine ⟨_, h1, h2, fun t ht => ?_⟩
  obtain ⟨ht1, hw⟩ := Finset.mem_filter.mp ht
  exact ⟨(Finset.mem_Icc.mp ht1).1, hw⟩
theorem closed_eventually (hK : K ∈ components A) (h : Active A K) (hx : x ∈ K) :
    ∃ T, ∀ t, T ≤ t → (WalkIn A K x x t ↔ cyclicity A K ∣ t) :=
  closed_eventually_aux hK h hx
private theorem cyclePeriod_dvd_period {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    cyclePeriod A ∣ period A := by
  apply Finset.lcm_dvd
  intro K hK
  obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp hK
  obtain ⟨x, hx⟩ := (components_partition (A := A)).1 K hK1
  obtain ⟨T, hT⟩ := closed_eventually hK1 hK2 hx
  obtain ⟨hk, hp, hkp, -⟩ := orbit_spec A
  have hd := (cyclicity_spec hK1 hK2).1
  set d := cyclicity A K
  have ht1 : T ≤ d * (T + index A) := by nlinarith
  have ht2 : index A ≤ d * (T + index A) := by nlinarith
  have hw := (hT _ ht1).2 (dvd_mul_right _ _)
  rw [← component_convex hK1 hx hx, walk_univ, hkp _ ht2, ← walk_univ,
    component_convex hK1 hx hx] at hw
  have := (hT _ (by omega)).1 hw
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp this
theorem exact_period (hn : 1 ≤ n) : period A = cyclePeriod A :=
  Nat.dvd_antisymm (structural_count hn).2 (cyclePeriod_dvd_period A)

-- PROOF 488-501. Labels 0..18 as D19; tail 19,20,..,18+l leading to 7.
def tailMatrix (l : ℕ) : Matrix (Fin (19 + l)) (Fin (19 + l)) Bool :=
  fun i j => decide ((i.val, j.val) ∈ d19Arcs ∨
    (19 ≤ i.val ∧ i.val + 1 < 19 + l ∧ j.val = i.val + 1) ∨
    (19 ≤ i.val ∧ i.val = 18 + l ∧ j.val = 7))
theorem tail_base : tailMatrix 0 = D19 ∧ tailMatrix 1 = D20 := by
  constructor
  · funext i j
    revert i j
    unfold tailMatrix D19
    decide +kernel
  · funext i j
    revert i j
    unfold tailMatrix D20
    decide +kernel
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
def Extremal19 (A : Matrix (Fin 19) (Fin 19) Bool) : Prop :=
  ∃ K3 K4 K5 K7 : Finset (Fin 19),
    components A = {K3, K4, K5, K7} ∧
    K3.card = 3 ∧ K4.card = 4 ∧ K5.card = 5 ∧ K7.card = 7 ∧
    IsCycle A K3 ∧ IsCycle A K4 ∧ IsCycle A K5 ∧ IsCycle A K7 ∧
    ∃ Ka Kb : Finset (Fin 19), ((Ka = K5 ∧ Kb = K7) ∨ (Ka = K7 ∧ Kb = K5)) ∧
      (∃ y ∈ Ka, ∃ x ∈ Kb, A y x = true ∧
        ∀ y' ∈ Ka, ∀ x' ∈ Kb, A y' x' = true → y' = y ∧ x' = x) ∧
      (∀ y ∈ Kb, ∀ x ∈ Ka, A y x = false) ∧
      ¬ ∃ y ∈ Ka, ∃ w ∈ K3 ∪ K4, ∃ x ∈ Kb,
        (∃ t, WalkIn A Finset.univ y w t) ∧ ∃ t, WalkIn A Finset.univ w x t
theorem extremal19_necessity {A : Matrix (Fin 19) (Fin 19) Bool}
    (h : numPowers A = 454) : Extremal19 A := by sorry
theorem extremal19_sufficiency {A : Matrix (Fin 19) (Fin 19) Bool}
    (h : Extremal19 A) : numPowers A = 454 := by sorry
theorem extremal19_iff (A : Matrix (Fin 19) (Fin 19) Bool) :
    numPowers A = 454 ↔ Extremal19 A := by sorry

-- PROOF 429-435. Four cycles, no direct 11-to-12 bridge; add 11-to-19,
-- 19-to-8 and 19-to-12.
def enlarged20 : Matrix (Fin 20) (Fin 20) Bool :=
  fun i j => decide (((i.val, j.val) ∈ d19Arcs ∧ (i.val, j.val) ≠ (11, 12)) ∨
    (i.val, j.val) = (11, 19) ∨ (i.val, j.val) = (19, 8) ∨ (i.val, j.val) = (19, 12))
private def rowsE : List ℕ :=
  [2, 4, 1, 16, 32, 64, 8, 256, 512, 1024, 2048, 524416, 8192, 16384, 32768, 65536, 131072,
    262144, 4096, 4352]
private theorem rowsE_spec : ∀ k j : Fin 20, enlarged20 k j = (rowsE.getD k 0).testBit j := by
  unfold enlarged20
  decide +kernel
private theorem perE_check : ∀ x : Fin 20, (stepR rowsE)^[36] (2 ^ (x : ℕ)) =
    (stepR rowsE)^[456] (2 ^ (x : ℕ)) := by
  decide +kernel
private theorem periodFromE : PeriodFrom enlarged20 36 420 := by
  apply periodFrom_of_eq
  funext x y
  rw [boolPow_eq_testBit enlarged20 rowsE rfl rowsE_spec,
    boolPow_eq_testBit enlarged20 rowsE rfl rowsE_spec, perE_check x]
theorem enlarged20_language (t : ℕ) :
    boolPow enlarged20 t 7 18 = true ↔
      ∃ r ∈ Generated {5,7}, t = 12 + r :=
  offsets_all (A := enlarged20) (R := rowsE) rfl rowsE_spec periodFromE (c := 12) (by norm_num)
    7 18 (by decide +kernel) t
private def rowsEq (n a b : ℕ) : Bool := (List.range n).all fun y => a.testBit y == b.testBit y
private theorem ne_of_rowsEq {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {R : List ℕ}
    (hlen : R.length = n) (hR : ∀ k j : Fin n, A k j = (R.getD k 0).testBit j) {t u : ℕ}
    (x : Fin n) (h : rowsEq n ((stepR R)^[t] (2 ^ (x : ℕ))) ((stepR R)^[u] (2 ^ (x : ℕ))) = false) :
    boolPow A t ≠ boolPow A u := by
  intro he
  have : rowsEq n ((stepR R)^[t] (2 ^ (x : ℕ))) ((stepR R)^[u] (2 ^ (x : ℕ))) = true := by
    simp only [rowsEq, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro y hy
    have := congrFun (congrFun he x) ⟨y, hy⟩
    rwa [boolPow_eq_testBit A R hlen hR, boolPow_eq_testBit A R hlen hR] at this
  rw [h] at this
  exact Bool.false_ne_true this
private theorem exact_of_inj {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {T : ℕ} (hT : 1 ≤ T)
    (hper : PeriodFrom A T 420) (hinj : Set.InjOn (boolPow A) (Set.Icc 1 (T + 419))) :
    numPowers A = T + 419 ∧ index A = T ∧ period A = 420 := by
  have h1 := periodic_count hT (by norm_num) hper
  have h2 := count_of_injective hinj
  obtain ⟨hk, hp, -, -, he, hmin⟩ := orbit_spec A
  obtain ⟨hkT, hpq⟩ := hmin T 420 hT (by norm_num) hper
  have := Nat.le_of_dvd (by norm_num) hpq
  omega
private theorem diagE (s : ℕ) :
    boolPow enlarged20 s 0 0 = decide (3 ∣ s) ∧ boolPow enlarged20 s 3 3 = decide (4 ∣ s) ∧
      boolPow enlarged20 s 7 7 = decide (5 ∣ s) ∧ boolPow enlarged20 s 12 12 = decide (7 ∣ s) :=
  ⟨diag_all (A := enlarged20) (R := rowsE) rfl rowsE_spec periodFromE 0 3 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := enlarged20) (R := rowsE) rfl rowsE_spec periodFromE 3 4 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := enlarged20) (R := rowsE) rfl rowsE_spec periodFromE 7 5 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := enlarged20) (R := rowsE) rfl rowsE_spec periodFromE 12 7 (by norm_num)
      (by decide +kernel) s⟩
private theorem sepE_check : ∀ t < 36, 1 ≤ t → ∃ x : Fin 20,
    rowsEq 20 ((stepR rowsE)^[t] (2 ^ (x : ℕ))) ((stepR rowsE)^[t + 420] (2 ^ (x : ℕ))) = false := by
  decide +kernel
private theorem enlarged_exact_aux :
    numPowers enlarged20 = 455 ∧ index enlarged20 = 36 ∧ period enlarged20 = 420 :=
  exact_of_inj (T := 36) (by norm_num) periodFromE
    (injOn_of_sep (by norm_num) (fun _ _ h => modEq420_of_diag h 0 3 7 12 diagE)
      (fun t h1 h2 => by
        obtain ⟨x, hx⟩ := sepE_check t (by omega) h1
        exact ne_of_rowsEq (A := enlarged20) rfl rowsE_spec x hx))
theorem enlarged20_period : cyclePeriod enlarged20 = 420 := by
  rw [← exact_period (by norm_num)]
  exact enlarged_exact_aux.2.2
theorem enlarged20_exact :
    numPowers enlarged20 = 455 ∧ index enlarged20 = 36 ∧ period enlarged20 = 420 :=
  enlarged_exact_aux
-- PROOF 452-457. D19 plus 11-to-0 and 2-to-12; retain 11-to-12.
def detour19 : Matrix (Fin 19) (Fin 19) Bool :=
  fun i j => decide ((i.val, j.val) ∈ d19Arcs ∨ (i.val, j.val) = (11, 0) ∨
    (i.val, j.val) = (2, 12))
private def rowsT : List ℕ :=
  [2, 4, 4097, 16, 32, 64, 8, 256, 512, 1024, 2048, 4225, 8192, 16384, 32768, 65536, 131072,
    262144, 4096]
private theorem rowsT_spec : ∀ k j : Fin 19, detour19 k j = (rowsT.getD k 0).testBit j := by
  unfold detour19
  decide +kernel
private theorem perT_check : ∀ x : Fin 19, (stepR rowsT)^[21] (2 ^ (x : ℕ)) =
    (stepR rowsT)^[441] (2 ^ (x : ℕ)) := by
  decide +kernel
private theorem periodFromT : PeriodFrom detour19 21 420 := by
  apply periodFrom_of_eq
  funext x y
  rw [boolPow_eq_testBit detour19 rowsT rfl rowsT_spec,
    boolPow_eq_testBit detour19 rowsT rfl rowsT_spec, perT_check x]
private theorem sepT_check : ∀ t < 21, 1 ≤ t → ∃ x : Fin 19,
    rowsEq 19 ((stepR rowsT)^[t] (2 ^ (x : ℕ))) ((stepR rowsT)^[t + 420] (2 ^ (x : ℕ))) = false := by
  decide +kernel
private theorem diagT (s : ℕ) :
    boolPow detour19 s 0 0 = decide (3 ∣ s) ∧ boolPow detour19 s 3 3 = decide (4 ∣ s) ∧
      boolPow detour19 s 7 7 = decide (5 ∣ s) ∧ boolPow detour19 s 12 12 = decide (7 ∣ s) :=
  ⟨diag_all (A := detour19) (R := rowsT) rfl rowsT_spec periodFromT 0 3 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := detour19) (R := rowsT) rfl rowsT_spec periodFromT 3 4 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := detour19) (R := rowsT) rfl rowsT_spec periodFromT 7 5 (by norm_num)
      (by decide +kernel) s,
    diag_all (A := detour19) (R := rowsT) rfl rowsT_spec periodFromT 12 7 (by norm_num)
      (by decide +kernel) s⟩
private theorem detour_exact_aux :
    numPowers detour19 = 440 ∧ index detour19 = 21 ∧ period detour19 = 420 :=
  exact_of_inj (T := 21) (by norm_num) periodFromT
    (injOn_of_sep (by norm_num) (fun _ _ h => modEq420_of_diag h 0 3 7 12 diagT)
      (fun t h1 h2 => by
        obtain ⟨x, hx⟩ := sepT_check t (by omega) h1
        exact ne_of_rowsEq (A := detour19) rfl rowsT_spec x hx))
theorem detour19_period : cyclePeriod detour19 = 420 := by
  rw [← exact_period (by norm_num)]
  exact detour_exact_aux.2.2
theorem detour19_periodicity : PeriodFrom detour19 21 420 := periodFromT
theorem detour19_gap : boolPow detour19 20 ≠ boolPow detour19 440 := by
  obtain ⟨x, hx⟩ := sepT_check 20 (by norm_num) (by norm_num)
  exact ne_of_rowsEq (A := detour19) rfl rowsT_spec x hx
theorem detour19_exact :
    numPowers detour19 = 440 ∧ index detour19 = 21 ∧ period detour19 = 420 :=
  detour_exact_aux

-- PROOF 485-487. Necessary condition only; no classification at dimension 20.
theorem critical_skeleton20 {A : Matrix (Fin 20) (Fin 20) Bool}
    (h : numPowers A = 455) :
    ∃ s, Skeleton A s ∧ skelGenerators A s = {5,7} ∧
      (s.map (fun z => z.1.card)).sum = 13 ∧
      ∀ z ∈ s, Active A z.1 → beta A z.1 z.2.1 z.2.2 = 0 := by sorry

end Plan

theorem num_powers_le_454_of_dim_19_dev (A : Matrix (Fin 19) (Fin 19) Bool) : numPowers A ≤ 454 := by
  sorry

theorem num_powers_d19_eq_454_dev : numPowers D19 = 454 :=
  le_antisymm (Plan.periodic_count (T := 35) (q := 420) (by norm_num) (by norm_num)
    Plan.periodFrom19) (Plan.count_of_injective Plan.witness_injective19)

theorem num_powers_le_455_of_dim_20_dev (A : Matrix (Fin 20) (Fin 20) Bool) : numPowers A ≤ 455 := by
  sorry

theorem num_powers_d20_eq_455_dev : numPowers D20 = 455 :=
  le_antisymm (Plan.periodic_count (T := 36) (q := 420) (by norm_num) (by norm_num)
    Plan.periodFrom20) (Plan.count_of_injective Plan.witness_injective20)

end DetermineA217990CorrectionDimension
