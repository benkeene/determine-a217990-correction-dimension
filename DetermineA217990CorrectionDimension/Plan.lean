/-
Copyright (c) 2026 Ben Keene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Keene
-/
module

public import DetermineA217990CorrectionDimension.Basic

/-!
# Determine A217990(20), with a correction at dimension 19: the Lean plan

The development: the definitions and lemmas of `docs/PROOF.md`, all proved (no `sorry`), and the
statements of record restated as `*_dev` theorems. `Solution.lean` bridges each record to its
`*_dev` counterpart. The lemmas here are auxiliary theorems, not statements of record.
-/

@[expose] public section

namespace DetermineA217990CorrectionDimension

namespace Plan

attribute [local instance] Classical.propDecidable

-- PROOF 64-66,118-121. Zero-length walks are allowed; all vertices lie in K.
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

-- PROOF 13-19. The informal proof cites these two bounds. This section proves `wielandt` and `general_index_bound`.
private theorem wl_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {f : ℕ → Fin n} {t : ℕ} (hK : ∀ i ≤ t, f i ∈ K) (hA : ∀ i < t, A (f i) (f (i + 1)) = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t) : WalkIn A K (f i) (f j) (j - i) :=
  ⟨fun k => f (i + k), by simp, by show f (i + (j - i)) = f j; congr 1; omega,
    fun k hk => hK _ (by omega),
    fun k hk => hA (i + k) (by omega)⟩
private theorem wl_split {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} {a b : ℕ} (h : WalkIn A K x y (a + b)) :
    ∃ z, WalkIn A K x z a ∧ WalkIn A K z y b := by
  obtain ⟨f, h0, h1, hK, hA⟩ := h
  refine ⟨f a, ?_, ?_⟩
  · have := wl_sub hK hA (Nat.zero_le a) (by omega : a ≤ a + b)
    rw [h0] at this
    simpa using this
  · have := wl_sub hK hA (by omega : a ≤ a + b) le_rfl
    rw [h1] at this
    simpa using this
private theorem wl_one {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {x y : Fin n}
    (h : A x y = true) : WalkIn A Finset.univ x y 1 :=
  walk_succ_iff.mpr ⟨x, walk_zero_iff.mpr ⟨Finset.mem_univ _, rfl⟩, h, Finset.mem_univ _⟩
private theorem wl_one_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {x y : Fin n} (h : WalkIn A K x y 1) : A x y = true := by
  obtain ⟨z, hz, hzy, -⟩ := walk_succ_iff.mp h
  obtain ⟨-, rfl⟩ := walk_zero_iff.mp hz
  exact hzy
private theorem wl_chain {n : ℕ} (P : ℕ → Finset (Fin n)) (hmono : ∀ m, P m ⊆ P (m + 1))
    (hstab : ∀ m, P m = P (m + 1) → P m = Finset.univ) :
    ∀ m, min ((P 0).card + m) n ≤ (P m).card := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases heq : P m = P (m + 1)
    · rw [← heq, hstab m heq, Finset.card_univ, Fintype.card_fin]; omega
    · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono m, heq⟩)
      omega
private theorem wl_chain_full {n : ℕ} (P : ℕ → Finset (Fin n)) (hmono : ∀ m, P m ⊆ P (m + 1))
    (hstab : ∀ m, P m = P (m + 1) → P m = Finset.univ) {m : ℕ} (hm : n ≤ (P 0).card + m) :
    P m = Finset.univ := by
  have h := wl_chain P hmono hstab m
  apply Finset.eq_univ_of_card
  have := Finset.card_le_univ (P m)
  simp only [Fintype.card_fin] at this ⊢
  omega
private theorem wl_mono_le {n : ℕ} (P : ℕ → Finset (Fin n)) (hmono : ∀ m, P m ⊆ P (m + 1))
    {a b : ℕ} (hab : a ≤ b) : P a ⊆ P b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (ih (by omega)).trans (hmono b)
private theorem wl_closed_ev {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (h : Primitive A)
    (y : Fin n) : ∃ T, ∀ t, T ≤ t → WalkIn A Finset.univ y y t := by
  set S : Set ℕ := {t | 0 < t ∧ WalkIn A Finset.univ y y t} with hS
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
  have hg : Nat.setGcd S = 1 := by
    apply Nat.dvd_one.mp
    rw [← h.2.2]
    unfold cyclicity
    apply Finset.dvd_gcd
    intro c hc
    obtain ⟨hc1, x, hx⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_Icc] at hc1
    obtain ⟨a, ha⟩ := h.1 y x
    obtain ⟨b, hb⟩ := h.1 x y
    have h1 : Nat.setGcd S ∣ a + c + b :=
      Nat.setGcd_dvd_of_mem ⟨by omega, walk_append (walk_append ha hx) hb⟩
    have h2 : Nat.setGcd S ∣ a + b := by
      by_cases h0 : a + b = 0
      · rw [h0]; exact dvd_zero _
      · exact Nat.setGcd_dvd_of_mem ⟨by omega, walk_append ha hb⟩
    rw [show a + c + b = c + (a + b) by ring] at h1
    exact (Nat.dvd_add_left h2).mp h1
  have key : ∀ t ∈ AddSubmonoid.closure S, WalkIn A Finset.univ y y t := by
    intro t ht
    induction ht using AddSubmonoid.closure_induction with
    | mem s hs => exact hs.2
    | zero => exact walk_zero_iff.mpr ⟨Finset.mem_univ _, rfl⟩
    | add a b _ _ ha hb => exact walk_append ha hb
  exact ⟨N, fun t ht => key t (hN t ht (by rw [hg]; exact one_dvd _))⟩
private theorem wl_any {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hs : ∀ v : Fin n, ∃ z, A v z = true) :
    ∀ m (v : Fin n), ∃ y, WalkIn A Finset.univ v y m := by
  intro m
  induction m with
  | zero => intro v; exact ⟨v, walk_zero_iff.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  | succ m ih =>
    intro v
    obtain ⟨y, hy⟩ := ih v
    obtain ⟨z, hz⟩ := hs y
    exact ⟨z, walk_succ_iff.mpr ⟨y, hy, hz, Finset.mem_univ _⟩⟩
private theorem wl_reach {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (hn : 1 ≤ n)
    (h : Primitive A) {w : Fin n} {s : ℕ} (hs : 0 < s) (hw : WalkIn A Finset.univ w w s) :
    ∀ y, WalkIn A Finset.univ w y (s * (n - 1)) := by
  classical
  set R : ℕ → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun y => WalkIn A Finset.univ w y (s * k)) with hR
  have hmemR : ∀ k y, y ∈ R k ↔ WalkIn A Finset.univ w y (s * k) := by
    intro k y; simp [hR]
  have hmono : ∀ k, R k ⊆ R (k + 1) := by
    intro k y hy
    rw [hmemR] at hy ⊢
    have := walk_append hw hy
    rwa [show s + s * k = s * (k + 1) by ring] at this
  have hstab : ∀ k, R k = R (k + 1) → R k = Finset.univ := by
    intro k heq
    have hsub : ∀ j, R (k + j) ⊆ R k := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        intro y hy
        rw [hmemR, show s * (k + (j + 1)) = s * (k + j) + s by ring] at hy
        obtain ⟨z, hz1, hz2⟩ := wl_split hy
        have hz : z ∈ R k := ih ((hmemR _ _).mpr hz1)
        rw [hmemR] at hz
        have := walk_append hz hz2
        rw [show s * k + s = s * (k + 1) by ring, ← hmemR, ← heq] at this
        exact this
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨a, ha⟩ := h.1 w y
    obtain ⟨T, hT⟩ := wl_closed_ev h y
    have hL : T ≤ s * (a + T) - a := by
      have : a + T ≤ s * (a + T) := Nat.le_mul_of_pos_left _ hs
      omega
    have hwy := walk_append ha (hT _ hL)
    rw [show a + (s * (a + T) - a) = s * (a + T) by
      have : a + T ≤ s * (a + T) := Nat.le_mul_of_pos_left _ hs
      omega, ← hmemR] at hwy
    by_cases hle : a + T ≤ k
    · exact wl_mono_le R hmono hle hwy
    · have := hsub (a + T - k)
      rw [show k + (a + T - k) = a + T by omega] at this
      exact this hwy
  have hfull := wl_chain_full R hmono hstab (m := n - 1) (by
    have : w ∈ R 0 := (hmemR 0 w).mpr (by simpa using walk_zero_iff.mpr ⟨Finset.mem_univ w, rfl⟩)
    have := Finset.card_pos.mpr ⟨w, this⟩
    omega)
  intro y
  rw [← hmemR, hfull]
  exact Finset.mem_univ y
private theorem wl_core {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (hn : 1 ≤ n)
    (h : Primitive A) :
    ∃ T, T ≤ (n - 1)^2 + 1 ∧ ∀ u y, WalkIn A Finset.univ u y T := by
  classical
  have hex : ∃ s, 0 < s ∧ ∃ x, WalkIn A Finset.univ x x s := by
    obtain ⟨x, t, ht, hw⟩ := h.2.1
    exact ⟨t, ht, x, hw⟩
  obtain ⟨hs0, x0, hΓ⟩ := Nat.find_spec hex
  set s := Nat.find hex with hsdef
  have hmin : ∀ t, 0 < t → t < s → ∀ x, ¬ WalkIn A Finset.univ x x t := fun t ht hts x hw =>
    Nat.find_min hex hts ⟨ht, x, hw⟩
  obtain ⟨f, hf0, hfs, hfK, hfA⟩ := hΓ
  have hinj : ∀ i j, i < j → j < s → f i ≠ f j := by
    intro i j hij hjs heq
    have := wl_sub hfK hfA hij.le (by omega)
    rw [heq] at this
    exact hmin (j - i) (by omega) (by omega) _ this
  have hrot : ∀ i ≤ s, WalkIn A Finset.univ (f i) (f i) s := by
    intro i hi
    have h1 := wl_sub hfK hfA hi le_rfl
    have h2 := wl_sub hfK hfA (Nat.zero_le i) hi
    rw [hfs, ← hf0] at h1
    have := walk_append h1 h2
    rwa [show s - i + (i - 0) = s by omega] at this
  -- s ≤ n
  have hsn : s ≤ n := by
    have := Finset.card_le_card_of_injOn (s := Finset.range s) (t := Finset.univ) f
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hinj i j hlt hj hij
        · exact hinj j i hlt hi hij.symm)
    simpa using this
  -- s < n unless n = 1
  have hsn' : s ≤ n - 1 ∨ n = 1 := by
    by_contra hcon
    push_neg at hcon
    have hseq : s = n := by omega
    have hC : (Finset.Icc 1 (Finset.univ : Finset (Fin n)).card).filter
        (fun t => ∃ x, WalkIn A Finset.univ x x t) = {n} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.card_univ, Fintype.card_fin,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, x, hx⟩
        by_contra hne
        exact hmin t (by omega) (by omega) x hx
      · rintro rfl
        refine ⟨⟨hn, le_rfl⟩, f 0, ?_⟩
        have := hrot 0 (Nat.zero_le _)
        rwa [hseq] at this
    have := h.2.2
    unfold cyclicity at this
    rw [hC, Finset.gcd_singleton] at this
    simp at this
    omega
  -- the chain towards the cycle
  set P : ℕ → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun u => ∃ i < s, WalkIn A Finset.univ u (f i) m) with hP
  have hmemP : ∀ m u, u ∈ P m ↔ ∃ i < s, WalkIn A Finset.univ u (f i) m := by
    intro m u; simp [hP]
  have hmono : ∀ m, P m ⊆ P (m + 1) := by
    intro m u hu
    rw [hmemP] at hu ⊢
    obtain ⟨i, hi, hw⟩ := hu
    have hw' : WalkIn A Finset.univ u (f (i + 1)) (m + 1) :=
      walk_succ_iff.mpr ⟨f i, hw, hfA i hi, Finset.mem_univ _⟩
    by_cases hi1 : i + 1 < s
    · exact ⟨i + 1, hi1, hw'⟩
    · refine ⟨0, hs0, ?_⟩
      rw [show i + 1 = s by omega, hfs, ← hf0] at hw'
      exact hw'
  have hstab : ∀ m, P m = P (m + 1) → P m = Finset.univ := by
    intro m heq
    have hpred : ∀ v u, A v u = true → u ∈ P m → v ∈ P m := by
      intro v u hvu hu
      rw [heq, hmemP]
      rw [hmemP] at hu
      obtain ⟨i, hi, hw⟩ := hu
      have := walk_append (wl_one hvu) hw
      rw [show 1 + m = m + 1 by ring] at this
      exact ⟨i, hi, this⟩
    have hall : ∀ ℓ v, WalkIn A Finset.univ v (f 0) ℓ → v ∈ P m := by
      intro ℓ
      induction ℓ with
      | zero =>
        intro v hv
        obtain ⟨-, rfl⟩ := walk_zero_iff.mp hv
        exact wl_mono_le P hmono (Nat.zero_le m)
          ((hmemP 0 _).mpr ⟨0, hs0, walk_zero_iff.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      | succ ℓ ih =>
        intro v hv
        rw [add_comm] at hv
        obtain ⟨z, hz1, hz2⟩ := wl_split hv
        exact hpred v z (wl_one_inv hz1) (ih z hz2)
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨ℓ, hℓ⟩ := h.1 v (f 0)
    exact hall ℓ v hℓ
  have hP0 : s ≤ (P 0).card := by
    have hsub : (Finset.range s).image f ⊆ P 0 := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact (hmemP 0 _).mpr ⟨i, Finset.mem_range.mp hi, walk_zero_iff.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hinj i j hlt hj hij
        · exact hinj j i hlt hi hij.symm), Finset.card_range] at hcard
    exact hcard
  have hPfull := wl_chain_full P hmono hstab (m := n - s) (by omega)
  refine ⟨(n - s) + s * (n - 1), ?_, fun u y => ?_⟩
  · rcases hsn' with h1 | h1
    · obtain ⟨d, hd⟩ : ∃ d, n - 1 = s + d := ⟨n - 1 - s, by omega⟩
      have e1 : n - s = d + 1 := by omega
      rw [e1, hd]
      nlinarith
    · subst h1
      norm_num <;> omega
  · have hu : u ∈ P (n - s) := by rw [hPfull]; exact Finset.mem_univ u
    obtain ⟨i, hi, hw⟩ := (hmemP _ _).mp hu
    exact walk_append hw (wl_reach hn h hs0 (hrot i hi.le) y)
theorem wielandt (hn : 1 ≤ n) (h : Primitive A) {t : ℕ}
    (ht : (n - 1)^2 + 1 ≤ t) : ∀ x y, boolPow A t x y = true := by
  obtain ⟨T, hT, hall⟩ := wl_core hn h
  have hsucc : ∀ v : Fin n, ∃ z, A v z = true := by
    intro v
    obtain ⟨x, t0, ht0, hw0⟩ := h.2.1
    obtain ⟨a, ha⟩ := h.1 v x
    obtain ⟨f, h0, -, -, hA⟩ := walk_append ha hw0
    exact ⟨f 1, h0 ▸ hA 0 (by omega)⟩
  intro x y
  obtain ⟨u, hu⟩ := wl_any hsucc (t - T) x
  have := walk_append hu (hall u y)
  rw [show t - T + T = t by omega] at this
  exact (walk_univ t).mp this
private theorem gi_repeat {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {v : Fin n} {s : ℕ} (h : WalkIn A Finset.univ v v s) (m : ℕ) :
    WalkIn A Finset.univ v v (s * m) := by
  induction m with
  | zero => simpa using walk_zero_iff.mpr ⟨Finset.mem_univ v, rfl⟩
  | succ m ih =>
    simpa [Nat.mul_succ] using walk_append ih h

private theorem gi_chain {n : ℕ} (hn : 1 ≤ n) (P : ℕ → Finset (Fin n))
    (h0 : (P 0).Nonempty) (hm : ∀ k, P k ⊆ P (k + 1))
    (hs : ∀ k, P k = P (k + 1) → P (k + 1) = P (k + 2)) :
    ∀ k, n - 1 ≤ k → P k = P (k + 1) := by
  have hg : ∀ k, P k = P (k + 1) ∨ k + 1 ≤ (P k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Finset.card_pos.mpr h0)
    | succ k ih =>
      rcases ih with he | hc
      · exact Or.inl (hs k he)
      · by_cases he : P (k + 1) = P (k + 2)
        · exact Or.inl he
        · by_cases he0 : P k = P (k + 1)
          · exact False.elim (he (hs k he0))
          · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hm k, he0⟩)
            exact Or.inr (by omega)
  have hb : P (n - 1) = P n := by
    have he : n - 1 + 1 = n := by omega
    rcases hg (n - 1) with h | h
    · simpa [he] using h
    · by_contra hne
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨by simpa [he] using hm (n - 1), hne⟩)
      have hcard := Finset.card_le_univ (P n)
      simp only [Fintype.card_fin] at hcard
      omega
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simpa only [Nat.add_zero, show n - 1 + 1 = n by omega] using hb
  | succ d ih =>
    simpa [Nat.add_assoc] using hs (n - 1 + d) ih

private theorem gi_row_step {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hn : 1 ≤ n) {v y : Fin n} {s t : ℕ}
    (hs : 0 < s) (hc : WalkIn A Finset.univ v v s)
    (ht : s * (n - 1) ≤ t) :
    WalkIn A Finset.univ v y t ↔ WalkIn A Finset.univ v y (t + s) := by
  classical
  let r := t % s
  let P : ℕ → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun z => WalkIn A Finset.univ v z (r + s * k))
  have hm : ∀ k z, z ∈ P k ↔ WalkIn A Finset.univ v z (r + s * k) := by
    intro k z
    simp [P]
  have hmono : ∀ k, P k ⊆ P (k + 1) := by
    intro k z hz
    rw [hm] at hz ⊢
    convert walk_append hc hz using 1 <;> ring
  have hstab : ∀ k, P k = P (k + 1) → P (k + 1) = P (k + 2) := by
    intro k he
    apply Finset.Subset.antisymm (hmono (k + 1))
    intro z hz
    rw [hm] at hz
    rw [show r + s * (k + 2) = (r + s * (k + 1)) + s by ring] at hz
    obtain ⟨w, hw, hwz⟩ := wl_split hz
    have hw0 : w ∈ P k := by rw [he, hm]; exact hw
    rw [hm] at hw0
    rw [hm]
    convert walk_append hw0 hwz using 1 <;> ring
  have hnonempty : (P 0).Nonempty := by
    obtain ⟨f, hf0, hfs, hfK, hfA⟩ := hc
    refine ⟨f r, (hm 0 _).mpr ?_⟩
    simpa [hf0] using wl_sub hfK hfA (Nat.zero_le r) (Nat.mod_lt t hs).le
  have hk : n - 1 ≤ t / s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    simpa [Nat.mul_comm] using ht
  have he := gi_chain hn P hnonempty hmono hstab (t / s) hk
  have he0 : r + s * (t / s) = t := Nat.mod_add_div t s
  have he1 : r + s * (t / s + 1) = t + s := by nlinarith
  have := Finset.ext_iff.mp he y
  simpa only [hm, he0, he1] using this

private theorem gi_row_congr {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hn : 1 ≤ n) {v y : Fin n} {s t u : ℕ}
    (hs : 0 < s) (hc : WalkIn A Finset.univ v v s)
    (ht : s * (n - 1) ≤ t) (hu : s * (n - 1) ≤ u)
    (he : Nat.ModEq s t u) :
    WalkIn A Finset.univ v y t ↔ WalkIn A Finset.univ v y u := by
  have hadd : ∀ a, s * (n - 1) ≤ a → ∀ m,
      WalkIn A Finset.univ v y a ↔ WalkIn A Finset.univ v y (a + s * m) := by
    intro a ha m
    induction m with
    | zero => simp
    | succ m ih =>
      have hh := gi_row_step hn (y := y) hs hc (t := a + s * m) (by omega)
      convert ih.trans hh using 1 <;> ring
  have heq : t + s * (u / s) = u + s * (t / s) := by
    have h1 := Nat.mod_add_div t s
    have h2 := Nat.mod_add_div u s
    change t % s = u % s at he
    omega
  exact (hadd t ht (u / s)).trans (heq ▸ (hadd u hu (t / s)).symm)

private theorem gi_arith {n s a : ℕ} (hn : 1 ≤ n) (hs : s < n)
    (ha : a + s ≤ n) :
    a + s * (n - 1) ≤ (n - 1)^2 + 1 := by
  have hn2 : 1 ≤ n - 1 ∨ n = 1 := by omega
  rcases hn2 with hn2 | rfl
  · have hs2 : s ≤ n - 1 := by omega
    have hmul := Nat.mul_le_mul_right (n - 2) hs2
    have he : n - 1 = (n - 2) + 1 := by omega
    have hnEq : n = (n - 2) + 2 := by omega
    rw [he] at hmul ⊢
    nlinarith
  · simp_all

private theorem gi_first_cycle {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {x y : Fin n} {L : ℕ} (hL : n ≤ L) (hw : WalkIn A Finset.univ x y L) :
    ∃ (f : ℕ → Fin n) (i j : ℕ),
      f 0 = x ∧ f L = y ∧ (∀ k < L, A (f k) (f (k + 1)) = true) ∧
      i < j ∧ j ≤ n ∧ f i = f j ∧
      (∀ a b, a < j → b < j → f a = f b → a = b) := by
  obtain ⟨f, hf0, hfL, hfK, hfA⟩ := hw
  have hnot : ¬ Function.Injective (fun k : Fin (n + 1) => f k.val) := by
    intro h
    have := Fintype.card_le_of_injective _ h
    simp only [Fintype.card_fin] at this
    omega
  have hex : ∃ j, 0 < j ∧ j ≤ n ∧ ∃ i < j, f i = f j := by
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a, b, he, hne⟩ := hnot
    have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with hab | hab
    · exact ⟨b.val, by omega, by omega, a.val, hab, he⟩
    · exact ⟨a.val, by omega, by omega, b.val, hab, he.symm⟩
  obtain ⟨hj0, hjn, i, hij, he⟩ := Nat.find_spec hex
  refine ⟨f, i, Nat.find hex, hf0, hfL, hfA, hij, hjn, he, ?_⟩
  intro a b ha hb hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Nat.find_min hex hb ⟨by omega, by omega, a, h, hab⟩
  · exact Nat.find_min hex ha ⟨by omega, by omega, b, h, hab.symm⟩

private theorem gi_deterministic_congr {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {x y : Fin n} {t u : ℕ} (f : ℕ → Fin n) (hf0 : f 0 = x) (hfn : f n = x)
    (hc : WalkIn A Finset.univ x x n)
    (hd : ∀ i < n, ∀ z, A (f i) z = true → z = f (i + 1))
    (he : Nat.ModEq n t u) :
    WalkIn A Finset.univ x y t ↔ WalkIn A Finset.univ x y u := by
  have hstep : ∀ a, WalkIn A Finset.univ x y a ↔ WalkIn A Finset.univ x y (a + n) := by
    intro a
    constructor
    · intro ha
      simpa [Nat.add_comm] using walk_append hc ha
    · intro ha
      rw [Nat.add_comm] at ha
      obtain ⟨z, hz, hzy⟩ := wl_split ha
      obtain ⟨g, hg0, hgn, hgK, hgA⟩ := hz
      have hg : ∀ k ≤ n, g k = f k := by
        intro k hk
        induction k with
        | zero => exact hg0.trans hf0.symm
        | succ k ih =>
          exact hd k (by omega) _ (by rw [← ih (by omega)]; exact hgA k (by omega))
      have hzx : z = x := hgn.symm.trans ((hg n le_rfl).trans hfn)
      simpa [hzx] using hzy
  have hadd : ∀ a m, WalkIn A Finset.univ x y a ↔
      WalkIn A Finset.univ x y (a + n * m) := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      convert ih.trans (hstep (a + n * m)) using 1 <;> ring
  have heq : t + n * (u / n) = u + n * (t / n) := by
    have h1 := Nat.mod_add_div t n
    have h2 := Nat.mod_add_div u n
    change t % n = u % n at he
    omega
  exact (hadd t (u / n)).trans (heq ▸ (hadd u (t / n)).symm)

private theorem gi_hamiltonian_split {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {x : Fin n} (f : ℕ → Fin n) (hf0 : f 0 = x) (hfn : f n = x)
    (hfA : ∀ k < n, A (f k) (f (k + 1)) = true)
    (hinj : ∀ a b, a < n → b < n → f a = f b → a = b) :
    (∀ i < n, ∀ z, A (f i) z = true → z = f (i + 1)) ∨
    ∃ a s v, 0 < s ∧ s < n ∧ a + s ≤ n ∧
      WalkIn A Finset.univ x v a ∧
      WalkIn A Finset.univ v x (n - a) ∧
      WalkIn A Finset.univ v v s := by
  classical
  have hsub : ∀ a b, a ≤ b → b ≤ n →
      WalkIn A Finset.univ (f a) (f b) (b - a) :=
    fun a b hab hb => wl_sub (fun _ _ => Finset.mem_univ _) hfA hab hb
  have hcover : ∀ z, ∃ j < n, f j = z := by
    intro z
    have hg : Function.Injective (fun i : Fin n => f i.val) := by
      intro a b hab
      exact Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hg z
    exact ⟨j.val, j.isLt, hj⟩
  by_cases hd : ∀ i < n, ∀ z, A (f i) z = true → z = f (i + 1)
  · exact Or.inl hd
  · right
    push_neg at hd
    obtain ⟨i, hi, z, hiz, hne⟩ := hd
    obtain ⟨j, hj, rfl⟩ := hcover z
    by_cases hji : j ≤ i
    · have hs : i - j + 1 < n := by
        by_contra h
        have hj0 : j = 0 := by omega
        have hi1 : i + 1 = n := by omega
        apply hne
        rw [hj0, hi1, hf0, hfn]
      refine ⟨j, i - j + 1, f j, by omega, hs, by omega, ?_, ?_, ?_⟩
      · simpa [hf0] using hsub 0 j (by omega) hj.le
      · simpa [hfn] using hsub j n hj.le le_rfl
      · exact walk_succ_iff.mpr
          ⟨f i, hsub j i hji hi.le, hiz, Finset.mem_univ _⟩
    · have hji2 : i + 1 < j := by
        by_contra h
        have hj1 : j = i + 1 := by omega
        exact hne (by rw [hj1])
      refine ⟨0, i + 1 + (n - j), x, by omega, by omega, by omega,
        walk_zero_iff.mpr ⟨Finset.mem_univ _, rfl⟩, ?_, ?_⟩
      · simpa [hf0, hfn] using hsub 0 n (by omega) le_rfl
      · have hpre : WalkIn A Finset.univ x (f j) (i + 1) := by
          apply walk_succ_iff.mpr
          refine ⟨f i, ?_, hiz, Finset.mem_univ _⟩
          simpa [hf0] using hsub 0 i (by omega) hi.le
        simpa [hfn] using walk_append hpre (hsub j n hj.le le_rfl)

private theorem gi_detour {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hn : 1 ≤ n) {x y v : Fin n} {a s L t : ℕ}
    (hs : 0 < s) (hsn : s < n) (has : a + s ≤ n)
    (hpre : WalkIn A Finset.univ x v a)
    (hback : WalkIn A Finset.univ v x (n - a))
    (hcycle : WalkIn A Finset.univ x x n)
    (hc : WalkIn A Finset.univ v v s)
    (hL : (n - 1)^2 + 1 ≤ L) (ht : (n - 1)^2 + 1 ≤ t)
    (he : Nat.ModEq s L t) (hw : WalkIn A Finset.univ x y L) :
    WalkIn A Finset.univ x y t := by
  have hb := gi_arith hn hsn has
  have haL : a ≤ L := by omega
  have hat : a ≤ t := by omega
  have hp : WalkIn A Finset.univ v y (L - a + n * s) := by
    have hh := walk_append hback (walk_append (gi_repeat hcycle (s - 1)) hw)
    convert hh using 1
    have hs1 : s - 1 + 1 = s := by omega
    have ha1 : n - a + a = n := by omega
    have ha2 : L - a + a = L := by omega
    nlinarith
  have he2 : Nat.ModEq s (L - a + n * s) (t - a) := by
    have hh := he.sub_right haL hat
    simpa [Nat.ModEq, Nat.add_mod] using hh
  have ht2 := (gi_row_congr hn hs hc (y := y)
    (t := L - a + n * s) (u := t - a) (by omega) (by omega) he2).mp hp
  simpa [Nat.add_sub_of_le hat] using walk_append hpre ht2

private theorem gi_walk_transfer {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hn : 1 ≤ n) {x y : Fin n} {L t : ℕ}
    (hL : (n - 1)^2 + 1 ≤ L) (ht : (n - 1)^2 + 1 ≤ t)
    (he : Nat.ModEq n.factorial L t) (hw : WalkIn A Finset.univ x y L) :
    WalkIn A Finset.univ x y t := by
  have hnB : n ≤ (n - 1)^2 + 1 := by
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - 1 = 0 ∨ 1 ≤ n - 1 := by omega
    rcases h2 with h2 | h2
    · simp_all
    · nlinarith
  obtain ⟨f, i, j, hf0, hfL, hfA, hij, hjn, heij, hinj⟩ :=
    gi_first_cycle (le_trans hnB hL) hw
  have hsub : ∀ a b, a ≤ b → b ≤ L →
      WalkIn A Finset.univ (f a) (f b) (b - a) :=
    fun a b hab hb => wl_sub (fun _ _ => Finset.mem_univ _) hfA hab hb
  have hs : 0 < j - i := by omega
  by_cases hsn : j - i < n
  · have hb := gi_arith hn hsn (a := i) (by omega)
    have hiL : i ≤ L := by omega
    have hit : i ≤ t := by omega
    have hc : WalkIn A Finset.univ (f i) (f i) (j - i) := by
      simpa only [← heij] using hsub i j hij.le (by omega)
    have htail : WalkIn A Finset.univ (f i) y (L - i) := by
      simpa only [hfL] using hsub i L hiL le_rfl
    have hmod := (he.of_dvd (Nat.dvd_factorial hs (by omega))).sub_right hiL hit
    have htail2 := (gi_row_congr hn hs hc (y := y)
      (t := L - i) (u := t - i) (by omega) (by omega) hmod).mp htail
    have hpre : WalkIn A Finset.univ x (f i) i := by
      simpa [hf0] using hsub 0 i (by omega) hiL
    simpa [Nat.add_sub_of_le hit] using walk_append hpre htail2
  · have hi0 : i = 0 := by omega
    have hj : j = n := by omega
    subst i
    subst j
    have hfn : f n = x := heij.symm.trans hf0
    have hcycle : WalkIn A Finset.univ x x n := by
      simpa [hf0, hfn] using hsub 0 n (by omega) (by omega)
    rcases gi_hamiltonian_split f hf0 hfn (fun k hk => hfA k (by omega)) hinj with hd | hs
    · exact (gi_deterministic_congr f hf0 hfn hcycle hd
        (he.of_dvd (Nat.dvd_factorial hn le_rfl))).mp hw
    · obtain ⟨a, s, v, hs0, hsn, has, hpre, hback, hc⟩ := hs
      exact gi_detour hn hs0 hsn has hpre hback hcycle hc hL ht
        (he.of_dvd (Nat.dvd_factorial hs0 hsn.le)) hw

theorem general_index_bound (hn : 1 ≤ n) :
    index A ≤ (n - 1)^2 + 1 := by
  apply index_le (T := (n - 1)^2 + 1) (q := n.factorial) (by omega) (Nat.factorial_pos n)
  intro t ht
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [← walk_univ, ← walk_univ]
  have he : Nat.ModEq n.factorial t (t + n.factorial) := by
    simp [Nat.ModEq]
  exact ⟨gi_walk_transfer hn ht (by omega) he,
    gi_walk_transfer hn (by omega) ht he.symm⟩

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
private theorem class_eq_of_modEq {d a b : ℕ} (ha : a < d) (hb : b < d) (h : Nat.ModEq d a b) :
    a = b := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
private theorem class_card_one {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {c : Fin n → ℕ} (hc : ClassMap A K c) {i : ℕ} :
    (K.filter (fun x => c x = i)).card + (cyclicity A K - 1) ≤ K.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := K) (fun x => c x = i)
  have himg : (Finset.range (cyclicity A K)).erase i ⊆
      (K.filter (fun x => ¬ c x = i)).image c := by
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨x, hx, hxj⟩ := hc.2.1 j (Finset.mem_range.mp hj)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, hxj⟩
  have h1 := Finset.card_le_card himg
  have h2 := Finset.card_image_le (s := K.filter (fun x => ¬ c x = i)) (f := c)
  have h3 : cyclicity A K - 1 ≤ ((Finset.range (cyclicity A K)).erase i).card := by
    have := Finset.pred_card_le_card_erase (s := Finset.range (cyclicity A K)) (a := i)
    rw [Finset.card_range] at this
    omega
  omega
private theorem class_card_two {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {c : Fin n → ℕ} (hc : ClassMap A K c) {i i' : ℕ} (hne : i ≠ i') :
    (K.filter (fun x => c x = i)).card + (K.filter (fun x => c x = i')).card +
      (cyclicity A K - 2) ≤ K.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := K) (fun x => c x = i)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := K.filter (fun x => ¬ c x = i)) (fun x => c x = i')
  have he : (K.filter (fun x => ¬ c x = i)).filter (fun x => c x = i') =
      K.filter (fun x => c x = i') := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  rw [he] at hsplit2
  have himg : ((Finset.range (cyclicity A K)).erase i).erase i' ⊆
      ((K.filter (fun x => ¬ c x = i)).filter (fun x => ¬ c x = i')).image c := by
    intro j hj
    obtain ⟨hji', hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨x, hx, hxj⟩ := hc.2.1 j (Finset.mem_range.mp hj)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hx, by omega⟩, by omega⟩, hxj⟩
  have h1 := Finset.card_le_card himg
  have h2 := Finset.card_image_le
    (s := (K.filter (fun x => ¬ c x = i)).filter (fun x => ¬ c x = i')) (f := c)
  have h3 : cyclicity A K - 2 ≤ (((Finset.range (cyclicity A K)).erase i).erase i').card := by
    have e1 := Finset.pred_card_le_card_erase (s := Finset.range (cyclicity A K)) (a := i)
    have e2 := Finset.pred_card_le_card_erase
      (s := (Finset.range (cyclicity A K)).erase i) (a := i')
    rw [Finset.card_range] at e1
    omega
  omega
private theorem class_block_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {c : Fin n → ℕ} (hc : ClassMap A K c) {i : ℕ} (hi : i < cyclicity A K) {m : ℕ}
    (e : Fin m ↪ Fin n) (he : Set.range e = {x | x ∈ K ∧ c x = i}) :
    ∀ q a b, boolPow (fun a b => decide (WalkIn A K (e a) (e b) (cyclicity A K))) q a b = true ↔
      WalkIn A K (e a) (e b) (cyclicity A K * q) := by
  have hmem : ∀ a, e a ∈ K ∧ c (e a) = i := fun a => by
    have : e a ∈ Set.range e := ⟨a, rfl⟩
    rw [he] at this
    exact this
  intro q
  induction q with
  | zero =>
    intro a b
    simp only [boolPow, decide_eq_true_eq, mul_zero]
    rw [walk_zero_iff]
    constructor
    · rintro rfl; exact ⟨(hmem a).1, rfl⟩
    · rintro ⟨-, hab⟩; exact e.injective hab
  | succ q ih =>
    intro a b
    simp only [boolPow, boolMul, decide_eq_true_eq]
    constructor
    · rintro ⟨k, h1, h2⟩
      rw [ih] at h1
      have := walk_append h1 h2
      rwa [show cyclicity A K * q + cyclicity A K = cyclicity A K * (q + 1) by ring] at this
    · intro hw
      rw [show cyclicity A K * (q + 1) = cyclicity A K * q + cyclicity A K by ring] at hw
      obtain ⟨z, hz1, hz2⟩ := wl_split hw
      have hzK := walk_right_mem hz1
      have hres := walk_class_residue hc hz1
      rw [(hmem a).2] at hres
      have hcz : c z = i := by
        have h1 : Nat.ModEq (cyclicity A K) (i + cyclicity A K * q) i :=
          Nat.add_mul_mod_self_left i (cyclicity A K) q
        exact (class_eq_of_modEq hi (hc.1 z hzK) (h1.symm.trans hres)).symm
      have : z ∈ Set.range e := by rw [he]; exact ⟨hzK, hcz⟩
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, (ih a k).mpr hz1, hz2⟩
theorem primitive_class_block (hK : K ∈ components A) (h : Active A K)
    {c : Fin n → ℕ} (hc : ClassMap A K c) {i : ℕ} (hi : i < cyclicity A K) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n) (B : Matrix (Fin m) (Fin m) Bool),
      1 ≤ m ∧ m ≤ K.card - cyclicity A K + 1 ∧
      Set.range e = {x | x ∈ K ∧ c x = i} ∧ Primitive B ∧
      ∀ a b q, boolPow B q a b = true ↔
        WalkIn A K (e a) (e b) (cyclicity A K * q) := by
  set V := K.filter (fun x => c x = i) with hV
  set e : Fin V.card ↪ Fin n := (V.orderEmbOfFin rfl).toEmbedding with he_def
  have he : Set.range e = {x | x ∈ K ∧ c x = i} := by
    rw [he_def, RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
    ext x
    simp [hV]
  have hmem : ∀ a, e a ∈ K ∧ c (e a) = i := fun a => by
    have : e a ∈ Set.range e := ⟨a, rfl⟩
    rw [he] at this
    exact this
  have hd1 := (cyclicity_spec hK h).1
  set B : Matrix (Fin V.card) (Fin V.card) Bool :=
    fun a b => decide (WalkIn A K (e a) (e b) (cyclicity A K)) with hB
  have hpow := class_block_pow hc hi e he
  have hVne : 1 ≤ V.card := by
    obtain ⟨x, hx, hxi⟩ := hc.2.1 i hi
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
  -- walks between members of the class have length divisible by the cyclicity
  have hdvd : ∀ a b t, WalkIn A K (e a) (e b) t → cyclicity A K ∣ t := by
    intro a b t hw
    have := walk_class_residue hc hw
    rw [(hmem a).2, (hmem b).2] at this
    have h2 : Nat.ModEq (cyclicity A K) (i + t) (i + 0) := by simpa using this
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' i h2)
  have hconn : ∀ a b, ∃ t, WalkIn B Finset.univ a b t := by
    intro a b
    obtain ⟨t, ht⟩ := comp_reach hK (hmem a).1 (hmem b).1
    rw [component_convex hK (hmem a).1 (hmem b).1] at ht
    obtain ⟨q, rfl⟩ := hdvd a b t ht
    exact ⟨q, (walk_univ q).mpr ((hpow q a b).mpr ht)⟩
  set a0 : Fin V.card := ⟨0, hVne⟩
  have hclosedK : ∃ t, 0 < t ∧ WalkIn A K (e a0) (e a0) t := by
    obtain ⟨x0, t0, ht0, hw0⟩ := h
    have hx0 := walk_left_mem hw0
    obtain ⟨a1, ha1⟩ := comp_reach hK (hmem a0).1 hx0
    obtain ⟨b1, hb1⟩ := comp_reach hK hx0 (hmem a0).1
    rw [component_convex hK (hmem a0).1 hx0] at ha1
    rw [component_convex hK hx0 (hmem a0).1] at hb1
    exact ⟨a1 + t0 + b1, by omega, walk_append (walk_append ha1 hw0) hb1⟩
  have hact : Active B Finset.univ := by
    obtain ⟨t, ht, hw⟩ := hclosedK
    obtain ⟨q, rfl⟩ := hdvd a0 a0 _ hw
    refine ⟨a0, q, Nat.pos_of_ne_zero (fun h0 => by simp [h0] at ht),
      (walk_univ q).mpr ((hpow q a0 a0).mpr hw)⟩
  have hcomp : (Finset.univ : Finset (Fin V.card)) ∈ components B := by
    unfold components
    refine Finset.mem_image.mpr ⟨a0, Finset.mem_univ _, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨hconn a0 b, hconn b a0⟩
  have hcyc : cyclicity B Finset.univ = 1 := by
    obtain ⟨hg1, -, hgq⟩ := cyclicity_spec hcomp hact
    have hdg : cyclicity A K * cyclicity B Finset.univ ∣ cyclicity A K := by
      refine ((cyclicity_spec hK h).2.2 (e a0) (hmem a0).1 _).mpr ?_
      intro t ht hw
      obtain ⟨q, rfl⟩ := hdvd a0 a0 _ hw
      have hq : 0 < q := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at ht)
      have := ((hgq a0 (Finset.mem_univ _) (cyclicity B Finset.univ)).mp dvd_rfl) q hq
        ((walk_univ q).mpr ((hpow q a0 a0).mpr hw))
      exact Nat.mul_dvd_mul_left _ this
    have := Nat.le_of_dvd (by omega) hdg
    have : cyclicity B Finset.univ ≤ 1 := by
      by_contra hc2
      push_neg at hc2
      nlinarith
    omega
  refine ⟨V.card, e, B, hVne, ?_, he, ⟨hconn, hact, hcyc⟩, fun a b q => hpow q a b⟩
  have := class_card_one hc (i := i)
  rw [← hV] at this
  omega

-- PROOF 101-116. Induced directed cycle: an enumeration, exactly successor arcs.
-- For `K = ∅` the predicate holds vacuously; every use below has `K` nonempty.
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

-- PROOF 118-123. Least start of a full cyclicity arithmetic progression of internal walk lengths when one exists, and 0 otherwise.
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
private theorem exists_pred_in {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : Active A K) {y : Fin n} (hy : y ∈ K) :
    ∃ z ∈ K, A z y = true := by
  obtain ⟨x0, t0, ht0, hw0⟩ := h
  have hx0 := walk_left_mem hw0
  obtain ⟨a, ha⟩ := comp_reach hK hy hx0
  obtain ⟨b, hb⟩ := comp_reach hK hx0 hy
  rw [component_convex hK hy hx0] at ha
  rw [component_convex hK hx0 hy] at hb
  have hw := walk_append (walk_append ha hw0) hb
  obtain ⟨L, hL⟩ : ∃ L, a + t0 + b = L + 1 := ⟨a + t0 + b - 1, by omega⟩
  rw [hL] at hw
  obtain ⟨z, hz, hzy, -⟩ := walk_succ_iff.mp hw
  exact ⟨z, walk_right_mem hz, hzy⟩
private theorem residue_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hd : 1 ≤ cyclicity A K) {c : Fin n → ℕ} (hc : ClassMap A K c)
    {x y : Fin n} (hx : x ∈ K) :
    ∃ r < cyclicity A K, Nat.ModEq (cyclicity A K) (c x + r) (c y) := by
  have hcx := hc.1 x hx
  refine ⟨(c y + cyclicity A K - c x) % cyclicity A K, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : Nat.ModEq (cyclicity A K) (c x + (c y + cyclicity A K - c x) % cyclicity A K)
      (c x + (c y + cyclicity A K - c x)) := Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
  rw [show c x + (c y + cyclicity A K - c x) = c y + cyclicity A K by omega] at h1
  exact h1.trans (Nat.add_mod_right _ _)
theorem alpha_defect_one (hK : K ∈ components A) (h : Active A K)
    (hj : K.card = cyclicity A K + 1) (hd : 2 ≤ cyclicity A K)
    (hx : x ∈ K) (hy : y ∈ K) : alpha A K x y ≤ K.card - 1 := by
  obtain ⟨c, hc⟩ := cyclic_classes hK h
  obtain ⟨r, hr, hres⟩ := residue_exists (by omega) hc (y := y) hx
  suffices hsuff : ∀ ℓ, 1 ≤ ℓ → Nat.ModEq (cyclicity A K) ℓ r → WalkIn A K x y ℓ by
    have key : ∀ q, WalkIn A K x y
        ((if r = 0 then cyclicity A K else r) + cyclicity A K * q) := by
      intro q
      apply hsuff
      · split_ifs <;> omega
      · split_ifs with hr0
        · rw [hr0]
          show (cyclicity A K + cyclicity A K * q) % cyclicity A K = 0 % cyclicity A K
          rw [Nat.add_mul_mod_self_left, Nat.mod_self, Nat.zero_mod]
        · exact Nat.add_mul_mod_self_left r _ q
    have := (alpha_spec hK h hx hy).2.1 _ key
    split_ifs at this <;> omega
  intro ℓ hℓ hmod
  have hxℓ : Nat.ModEq (cyclicity A K) (c x + ℓ) (c y) := (hmod.add_left (c x)).trans hres
  by_cases hsing : (K.filter (fun z => c z = c y)).card ≤ 1
  · obtain ⟨z, hz⟩ := walk_any_length hK h hx ℓ
    have hzK := walk_right_mem hz
    have hcz : c z = c y := class_eq_of_modEq (hc.1 z hzK) (hc.1 y hy)
      ((walk_class_residue hc hz).symm.trans hxℓ)
    have : z = y := Finset.card_le_one.mp hsing z (Finset.mem_filter.mpr ⟨hzK, hcz⟩) y
      (Finset.mem_filter.mpr ⟨hy, rfl⟩)
    rwa [this] at hz
  · obtain ⟨p, hpK, hpy⟩ := exists_pred_in hK h hy
    have hcp := hc.2.2 p hpK y hy hpy
    have hne : c y ≠ c p := by
      intro heq
      rw [← heq] at hcp
      have h1 : Nat.ModEq (cyclicity A K) (c y + 1) (c y + 0) := by simpa using hcp
      have h2 := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h1)
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hcard := class_card_two hc hne
    have hpsing : (K.filter (fun z => c z = c p)).card ≤ 1 := by omega
    obtain ⟨z, hz⟩ := walk_any_length hK h hx (ℓ - 1)
    have hzK := walk_right_mem hz
    have hcz : c z = c p := by
      have h1 := walk_class_residue hc hz
      have h2 : Nat.ModEq (cyclicity A K) (c z + 1) (c p + 1) := by
        have := (h1.add_right 1).symm.trans
          (show Nat.ModEq (cyclicity A K) (c x + (ℓ - 1) + 1) (c x + ℓ) by
            rw [show c x + (ℓ - 1) + 1 = c x + ℓ by omega])
        exact this.trans (hxℓ.trans hcp.symm)
      exact class_eq_of_modEq (hc.1 z hzK) (hc.1 p hpK) (Nat.ModEq.add_right_cancel' 1 h2)
    have hzp : z = p := Finset.card_le_one.mp hpsing z (Finset.mem_filter.mpr ⟨hzK, hcz⟩) p
      (Finset.mem_filter.mpr ⟨hpK, rfl⟩)
    have := walk_succ_iff.mpr ⟨z, hz, hzp ▸ hpy, hy⟩
    rwa [show ℓ - 1 + 1 = ℓ by omega] at this
theorem alpha_general (hK : K ∈ components A) (h : Active A K)
    (hj : cyclicity A K < K.card) (hx : x ∈ K) (hy : y ∈ K) :
    alpha A K x y ≤ cyclicity A K - 1 +
      cyclicity A K * ((K.card - cyclicity A K)^2 + 1) := by
  obtain ⟨c, hc⟩ := cyclic_classes hK h
  have hd1 := (cyclicity_spec hK h).1
  obtain ⟨r, hr, hres⟩ := residue_exists hd1 hc (y := y) hx
  obtain ⟨x', hx'⟩ := walk_any_length hK h hx r
  have hx'K := walk_right_mem hx'
  have hcx' : c x' = c y := class_eq_of_modEq (hc.1 x' hx'K) (hc.1 y hy)
    ((walk_class_residue hc hx').symm.trans hres)
  obtain ⟨m, e, B, hm1, hm2, he, hB, hpow⟩ := primitive_class_block hK h hc (hc.1 y hy)
  have hx'r : x' ∈ Set.range e := by rw [he]; exact ⟨hx'K, hcx'⟩
  have hyr : y ∈ Set.range e := by rw [he]; exact ⟨hy, rfl⟩
  obtain ⟨a, rfl⟩ := hx'r
  obtain ⟨b, rfl⟩ := hyr
  have key : ∀ q, WalkIn A K x (e b)
      (r + cyclicity A K * ((K.card - cyclicity A K)^2 + 1) + cyclicity A K * q) := by
    intro q
    have hq : (m - 1)^2 + 1 ≤ (K.card - cyclicity A K)^2 + 1 + q := by
      have h1 : m - 1 ≤ K.card - cyclicity A K := by omega
      have := Nat.pow_le_pow_left h1 2
      omega
    have hw := (hpow a b _).mp (wielandt hm1 hB hq a b)
    have := walk_append hx' hw
    rwa [show r + cyclicity A K * ((K.card - cyclicity A K)^2 + 1 + q) =
      r + cyclicity A K * ((K.card - cyclicity A K)^2 + 1) + cyclicity A K * q by ring] at this
  have := (alpha_spec hK h hx hy).2.1 _ key
  omega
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

-- PROOF 177-192. Eleven upper bounds in table order, the value −1 whenever 1 ∈ S, and the gaps 4, 13 and 23 for generators 5 and 7.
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

-- PROOF 231-244; also the skeleton-specific form used in 465-478.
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
private theorem beta_le_cost {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (h : Active A K) {x y : Fin n} (hx : x ∈ K) (hy : y ∈ K) :
    beta A K x y ≤ ((if cyclicity A K < K.card then
      cyclicity A K * ((K.card - cyclicity A K)^2 + 1) else 0 : ℕ) : ℤ) := by
  obtain ⟨hd1, hds, -⟩ := cyclicity_spec hK h
  unfold beta
  split_ifs with hlt
  · have := alpha_general hK h hlt hx hy
    generalize cyclicity A K * ((K.card - cyclicity A K)^2 + 1) = M at this ⊢
    omega
  · have hj : K.card = cyclicity A K := by omega
    have := (alpha_cycle hK h hj hx hy).1
    push_cast
    omega
private theorem mem_skelGenerators {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {s : List (Segment n)} {a : ℕ} :
    a ∈ skelGenerators A s ↔ ∃ z ∈ s, Active A z.1 ∧ cyclicity A z.1 = a := by
  unfold skelGenerators
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨z, ⟨hz, hact⟩, rfl⟩; exact ⟨z, hz, hact, rfl⟩
  · rintro ⟨z, hz, hact, rfl⟩; exact ⟨z, ⟨hz, hact⟩, rfl⟩
private theorem frob_skel_le {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {s : List (Segment n)}
    (hs : Skeleton A s) (hS : (skelGenerators A s).Nonempty) :
    max (frobenius (skelGenerators A s)) 0 ≤ ((n ^ 2 / 4 : ℕ) : ℤ) := by
  set G := skelGenerators A s with hG
  have hmemG : ∀ a ∈ G, ∃ K ∈ components A, Active A K ∧ cyclicity A K = a := by
    intro a ha
    obtain ⟨z, hz, hact, rfl⟩ := mem_skelGenerators.mp ha
    exact ⟨z.1, (hs.2.1 z hz).1, hact, rfl⟩
  have hp : ∀ a ∈ G, 0 < a := by
    intro a ha
    obtain ⟨K, hK, hact, rfl⟩ := hmemG a ha
    exact (cyclicity_spec hK hact).1
  by_cases hc : G.card ≤ 1
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hS))
    have hd0 : 0 < d := hp d (by rw [hd]; exact Finset.mem_singleton_self d)
    rw [hd, frobenius_singleton hd0]
    have : (0 : ℤ) ≤ ((n ^ 2 / 4 : ℕ) : ℤ) := by positivity
    omega
  · push_neg at hc
    have hlt := Finset.min'_lt_max'_of_card G hc
    have hF := frobenius_product_bound hS hp (Finset.min'_mem G hS) (Finset.max'_mem G hS)
      (fun s hs => Finset.min'_le G s hs) (fun s hs => Finset.le_max' G s hs)
    obtain ⟨Ka, hKa, hacta, ha⟩ := hmemG _ (Finset.min'_mem G hS)
    obtain ⟨Kb, hKb, hactb, hb⟩ := hmemG _ (Finset.max'_mem G hS)
    have hne : Ka ≠ Kb := by
      rintro rfl
      rw [ha] at hb
      omega
    have hdisj := (components_partition (A := A)).2.1 Ka hKa Kb hKb hne
    have hcard : Ka.card + Kb.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using Finset.card_le_univ (Ka ∪ Kb)
    have h1 := (cyclicity_spec hKa hacta).2.1
    have h2 := (cyclicity_spec hKb hactb).2.1
    rw [ha] at h1
    rw [hb] at h2
    set a := G.min' hS
    set b := G.max' hS
    have hab : a * b ≤ n ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : a + b ≤ n := by omega
      nlinarith
    have : (a : ℤ) * b ≤ ((n ^ 2 / 4 : ℕ) : ℤ) := by exact_mod_cast hab
    have : (0 : ℤ) ≤ (a : ℤ) * b := by positivity
    omega
theorem crude_threshold (hn : 1 ≤ n) :
    threshold A ≤ n + defectCost (profile A) + n^2 / 4 := by
  classical
  unfold threshold
  apply csSup_le ⟨n, Or.inl rfl⟩
  rintro b (hb | ⟨s, hs, hS, rfl⟩)
  · rw [Set.mem_singleton_iff] at hb; omega
  · have hid := skeleton_bound_identity hs
    have hsize := skeleton_size hs
    set costK : Finset (Fin n) → ℕ := fun K => if cyclicity A K < K.card then
      cyclicity A K * ((K.card - cyclicity A K)^2 + 1) else 0 with hcostK
    have hβ : ((s.filter (fun z => decide (Active A z.1))).map
        (fun z => beta A z.1 z.2.1 z.2.2)).sum ≤
        ((s.filter (fun z => decide (Active A z.1))).map (fun z => ((costK z.1 : ℕ) : ℤ))).sum := by
      apply List.sum_le_sum
      intro z hz
      obtain ⟨hzs, hact⟩ := List.mem_filter.mp hz
      have hm := hs.2.1 z hzs
      exact beta_le_cost hm.1 (by simpa using hact) hm.2.1 hm.2.2
    have hnd : ((s.filter (fun z => decide (Active A z.1))).map Prod.fst).Nodup :=
      hs.2.2.1.sublist ((List.filter_sublist).map _)
    have hcost : ((s.filter (fun z => decide (Active A z.1))).map (fun z => costK z.1)).sum ≤
        defectCost (profile A) := by
      have e1 : ((s.filter (fun z => decide (Active A z.1))).map (fun z => costK z.1)).sum =
          ∑ K ∈ ((s.filter (fun z => decide (Active A z.1))).map Prod.fst).toFinset, costK K := by
        rw [List.sum_toFinset _ hnd, List.map_map]
        rfl
      have e2 : defectCost (profile A) = ∑ K ∈ (components A).filter (fun K => Active A K),
          costK K := by
        unfold defectCost profile
        rw [List.map_map, Finset.sum_map_toList]
        rfl
      rw [e1, e2]
      apply Finset.sum_le_sum_of_subset
      intro K hK
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hK)
      obtain ⟨hzs, hact⟩ := List.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(hs.2.1 z hzs).1, by simpa using hact⟩
    have hcostZ : ((s.filter (fun z => decide (Active A z.1))).map
        (fun z => ((costK z.1 : ℕ) : ℤ))).sum =
        (((s.filter (fun z => decide (Active A z.1))).map (fun z => costK z.1)).sum : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    have hF := frob_skel_le hs hS
    have hsz0 : (s.map (fun z => z.1.card)).sum ≤ n := by omega
    have hsz : (s.map (fun z => (z.1.card : ℤ))).sum ≤ n := by
      have e : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) =
          (s.map (fun z => (z.1.card : ℤ))).sum := by
        rw [Nat.cast_list_sum, List.map_map]
        rfl
      rw [← e]
      exact_mod_cast hsz0
    have hfin : (skelBound A s : ℤ) ≤ ((n + defectCost (profile A) + n ^ 2 / 4 : ℕ) : ℤ) := by
      rw [hid]
      push_cast
      have := hcostZ ▸ hβ
      have hc' : (((s.filter (fun z => decide (Active A z.1))).map
          (fun z => costK z.1)).sum : ℤ) ≤ (defectCost (profile A) : ℤ) := by exact_mod_cast hcost
      have hF' : max (frobenius (skelGenerators A s)) 0 ≤ ((n ^ 2 / 4 : ℕ) : ℤ) := hF
      push_cast at hF'
      linarith
    exact_mod_cast hfin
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
private theorem periods_aux {p : ℕ} (hp0 : p ≠ 0) (hw : primeWeight p ≤ 20) :
    ∃ a b c d e f g h : ℕ, a < 5 ∧ b < 3 ∧ c < 2 ∧ d < 2 ∧ e < 2 ∧ f < 2 ∧ g < 2 ∧ h < 2 ∧
      p = 2^a*3^b*5^c*7^d*11^e*13^f*17^g*19^h ∧
      primeWeight p = (if a = 0 then 0 else 2 ^ a) +
        (if b = 0 then 0 else 3 ^ b) + (if c = 0 then 0 else 5 ^ c) + (if d = 0 then 0 else 7 ^ d) + (if e = 0 then 0 else 11 ^ e) + (if f = 0 then 0 else 13 ^ f) + (if g = 0 then 0 else 17 ^ g) +
        (if h = 0 then 0 else 19 ^ h) := by
  have hterm : ∀ q ∈ p.factorization.support, q ^ p.factorization q ≤ 20 := by
    intro q hq
    refine le_trans ?_ hw
    unfold primeWeight Finsupp.sum
    exact Finset.single_le_sum (f := fun q => q ^ p.factorization q) (fun _ _ => Nat.zero_le _) hq
  set P : Finset ℕ := {2,3,5,7,11,13,17,19} with hP
  have hsupp : p.factorization.support ⊆ P := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hq)
    have hv : 1 ≤ p.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    have h1 : q ≤ q ^ p.factorization q := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ _ := Nat.pow_le_pow_right hqp.pos hv
    have h2 := hterm q hq
    have hq20 : q ≤ 20 := by omega
    interval_cases q <;> first | (exfalso; revert hqp; decide) | simp [hP]
  have hprod : p = ∏ q ∈ P, q ^ p.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hp0]
    rw [Finsupp.prod]
    exact Finset.prod_subset hsupp (fun q _ hq => by
      rw [Finsupp.notMem_support_iff.mp hq, pow_zero])
  have hsum : primeWeight p = ∑ q ∈ P, (if (p.factorization q) = 0 then 0 else q ^ (p.factorization q)) := by
    unfold primeWeight Finsupp.sum
    rw [← Finset.sum_subset hsupp (f := fun q => (if (p.factorization q) = 0 then 0 else q ^ (p.factorization q))) (fun q _ hq => by
      simp [Finsupp.notMem_support_iff.mp hq])]
    exact Finset.sum_congr rfl (fun q hq => by
      simp [Finsupp.mem_support_iff.mp hq])
  have hbound : ∀ q ∈ P, ∀ k, 20 < q ^ k → p.factorization q < k := by
    intro q hqP k hk
    by_contra hge
    push_neg at hge
    have hq0 : p.factorization q ≠ 0 := by
      intro h0; rw [h0] at hge
      have : k = 0 := by omega
      subst this; simp at hk
    have h2 := hterm q (Finsupp.mem_support_iff.mpr hq0)
    have hq1 : 1 ≤ q := by simp [hP] at hqP; omega
    have := Nat.pow_le_pow_right hq1 hge
    omega
  refine ⟨p.factorization 2, p.factorization 3, p.factorization 5, p.factorization 7,
    p.factorization 11, p.factorization 13, p.factorization 17, p.factorization 19,
    hbound 2 (by simp [hP]) 5 (by norm_num), hbound 3 (by simp [hP]) 3 (by norm_num),
    hbound 5 (by simp [hP]) 2 (by norm_num), hbound 7 (by simp [hP]) 2 (by norm_num),
    hbound 11 (by simp [hP]) 2 (by norm_num), hbound 13 (by simp [hP]) 2 (by norm_num),
    hbound 17 (by simp [hP]) 2 (by norm_num), hbound 19 (by simp [hP]) 2 (by norm_num), ?_, ?_⟩
  · exact hprod.trans (by simp [hP, Finset.prod_insert, mul_assoc])
  · exact hsum.trans (by simp [hP, Finset.sum_insert, add_assoc])

private theorem periods_table20 : ∀ a : Fin 5, ∀ b : Fin 3, ∀ c : Fin 2, ∀ d : Fin 2,
    ∀ e : Fin 2, ∀ f : Fin 2, ∀ g : Fin 2, ∀ h : Fin 2,
    95 ≤ 2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ)*7^(d:ℕ)*11^(e:ℕ)*13^(f:ℕ)*17^(g:ℕ)*19^(h:ℕ) →
    (if (a:ℕ) = 0 then 0 else 2 ^ (a:ℕ)) +
    (if (b:ℕ) = 0 then 0 else 3 ^ (b:ℕ)) +
    (if (c:ℕ) = 0 then 0 else 5 ^ (c:ℕ)) +
    (if (d:ℕ) = 0 then 0 else 7 ^ (d:ℕ)) +
    (if (e:ℕ) = 0 then 0 else 11 ^ (e:ℕ)) +
    (if (f:ℕ) = 0 then 0 else 13 ^ (f:ℕ)) +
    (if (g:ℕ) = 0 then 0 else 17 ^ (g:ℕ)) +
    (if (h:ℕ) = 0 then 0 else 19 ^ (h:ℕ)) ≤ 20 →
    2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ)*7^(d:ℕ)*11^(e:ℕ)*13^(f:ℕ)*17^(g:ℕ)*19^(h:ℕ) ∈ ({99,105,110,120,126,130,132,140,154,156,165,168,180,210,220,252,280,420} : Finset ℕ) := by
  decide +kernel

theorem possible_periods_20 {p : ℕ} (hp : 95 ≤ p) (hw : primeWeight p ≤ 20) :
    p ∈ ({99,105,110,120,126,130,132,140,154,156,165,168,180,210,220,252,280,420} : Finset ℕ) := by
  obtain ⟨a, b, c, d, e, f, g, h, ha, hb, hc, hd, he, hf, hg, hh, hpe, hwe⟩ :=
    periods_aux (by omega) hw
  rw [hpe] at hp ⊢
  rw [hwe] at hw
  exact periods_table20 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩ ⟨g, hg⟩ ⟨h, hh⟩ hp hw

private theorem periods_table19 : ∀ a : Fin 5, ∀ b : Fin 3, ∀ c : Fin 2, ∀ d : Fin 2,
    ∀ e : Fin 2, ∀ f : Fin 2, ∀ g : Fin 2, ∀ h : Fin 2,
    130 < 2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ)*7^(d:ℕ)*11^(e:ℕ)*13^(f:ℕ)*17^(g:ℕ)*19^(h:ℕ) →
    (if (a:ℕ) = 0 then 0 else 2 ^ (a:ℕ)) +
    (if (b:ℕ) = 0 then 0 else 3 ^ (b:ℕ)) +
    (if (c:ℕ) = 0 then 0 else 5 ^ (c:ℕ)) +
    (if (d:ℕ) = 0 then 0 else 7 ^ (d:ℕ)) +
    (if (e:ℕ) = 0 then 0 else 11 ^ (e:ℕ)) +
    (if (f:ℕ) = 0 then 0 else 13 ^ (f:ℕ)) +
    (if (g:ℕ) = 0 then 0 else 17 ^ (g:ℕ)) +
    (if (h:ℕ) = 0 then 0 else 19 ^ (h:ℕ)) ≤ 19 →
    2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ)*7^(d:ℕ)*11^(e:ℕ)*13^(f:ℕ)*17^(g:ℕ)*19^(h:ℕ) ∈ ({132,140,165,168,180,210,420} : Finset ℕ) := by
  decide +kernel

theorem possible_periods_19 {p : ℕ} (hp : 130 < p) (hw : primeWeight p ≤ 19) :
    p ∈ ({132,140,165,168,180,210,420} : Finset ℕ) := by
  obtain ⟨a, b, c, d, e, f, g, h, ha, hb, hc, hd, he, hf, hg, hh, hpe, hwe⟩ :=
    periods_aux (p := p) (by omega) (by omega)
  rw [hpe] at hp ⊢
  rw [hwe] at hw
  exact periods_table19 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩ ⟨g, hg⟩ ⟨h, hh⟩ hp hw

-- PROOF 292-302. All possible active-component profiles, up to permutation.
private theorem pp_dvd_lcm {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    ∀ (s : Finset (ℕ × ℕ)), (∀ x ∈ s, x.2 ≠ 0) → q ^ k ∣ s.lcm Prod.snd →
      ∃ x ∈ s, q ^ k ∣ x.2 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    simp only [Finset.lcm_empty] at h
    have := Nat.le_of_dvd one_pos h
    have h2 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
    have := hq.two_le
    simp at h2
    omega
  | insert a s ha ih =>
    intro hnz h
    rw [Finset.lcm_insert] at h
    have ha0 : a.2 ≠ 0 := hnz a (Finset.mem_insert_self a s)
    have hs0 : s.lcm Prod.snd ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨y, hy, hy0⟩ := h0
      exact hnz y (Finset.mem_insert_of_mem hy) hy0
    have hl0 : Nat.lcm a.2 (s.lcm Prod.snd) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
    have h' : q ^ k ∣ Nat.lcm a.2 (s.lcm Prod.snd) := h
    rw [hq.pow_dvd_iff_le_factorization hl0, Nat.factorization_lcm ha0 hs0,
      Finsupp.sup_apply] at h'
    rcases le_max_iff.mp h' with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, (hq.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · obtain ⟨x, hx, hxd⟩ := ih (fun x hx => hnz x (Finset.mem_insert_of_mem hx))
        ((hq.pow_dvd_iff_le_factorization hs0).mpr h1)
      exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
private theorem list_witness {L : List (ℕ × ℕ)} (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1)
    (hl : L.toFinset.lcm Prod.snd = 420) {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hd : q ^ k ∣ 420) : ∃ x ∈ L, q ^ k ∣ x.2 := by
  obtain ⟨x, hx, hxd⟩ := pp_dvd_lcm hq hk L.toFinset (fun x hx => by
    have := (hv x (List.mem_toFinset.mp hx)).1; omega) (hl ▸ hd)
  exact ⟨x, List.mem_toFinset.mp hx, hxd⟩
private theorem list_erase_sum {L : List (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ L) :
    L.Perm (x :: L.erase x) ∧ (L.map Prod.fst).sum = x.1 + ((L.erase x).map Prod.fst).sum := by
  have hperm := List.perm_cons_erase hx
  refine ⟨hperm, ?_⟩
  rw [(hperm.map Prod.fst).sum_eq]
  simp
private theorem list_profile_420 {N : ℕ} {L : List (ℕ × ℕ)}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1) (hs : (L.map Prod.fst).sum ≤ N) (hN : N ≤ 20)
    (hl : L.toFinset.lcm Prod.snd = 420) :
    19 ≤ N ∧
    (L.Perm [(3,3),(4,4),(5,5),(7,7)] ∨
      (N = 20 ∧ L.Perm [(1,1),(3,3),(4,4),(5,5),(7,7)]) ∨
      (N = 20 ∧ ∃ q ∈ ({3,4,5,7} : Finset ℕ),
        L.Perm ([(3,3),(4,4),(5,5),(7,7)].map
          (fun sd : ℕ × ℕ => (sd.1 + if sd.2 = q then 1 else 0, sd.2))))) := by
  obtain ⟨x7, hx7, h7⟩ := list_witness hv hl (q := 7) (k := 1) (by norm_num) le_rfl (by norm_num)
  obtain ⟨x5, hx5, h5⟩ := list_witness hv hl (q := 5) (k := 1) (by norm_num) le_rfl (by norm_num)
  obtain ⟨x4, hx4, h4⟩ := list_witness hv hl (q := 2) (k := 2) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨x3, hx3, h3⟩ := list_witness hv hl (q := 3) (k := 1) (by norm_num) le_rfl (by norm_num)
  simp only [pow_one] at h7 h5 h3
  norm_num at h4
  have v7 := hv x7 hx7
  have v5 := hv x5 hx5
  have v4 := hv x4 hx4
  have v3 := hv x3 hx3
  obtain ⟨p1, s1⟩ := list_erase_sum hx7
  have hx7le : x7.1 ≤ N := by omega
  have hx5ne : x5 ≠ x7 := by rintro rfl; omega
  have hx5' : x5 ∈ L.erase x7 := (List.mem_erase_of_ne hx5ne).mpr hx5
  obtain ⟨p2, s2⟩ := list_erase_sum hx5'
  have hx4ne7 : x4 ≠ x7 := by rintro rfl; omega
  have hx4ne5 : x4 ≠ x5 := by rintro rfl; omega
  have hx4' : x4 ∈ (L.erase x7).erase x5 :=
    (List.mem_erase_of_ne hx4ne5).mpr ((List.mem_erase_of_ne hx4ne7).mpr hx4)
  obtain ⟨p3, s3⟩ := list_erase_sum hx4'
  have hx3ne7 : x3 ≠ x7 := by rintro rfl; omega
  have hx3ne5 : x3 ≠ x5 := by rintro rfl; omega
  have hx3ne4 : x3 ≠ x4 := by rintro rfl; omega
  have hx3' : x3 ∈ ((L.erase x7).erase x5).erase x4 :=
    (List.mem_erase_of_ne hx3ne4).mpr ((List.mem_erase_of_ne hx3ne5).mpr
      ((List.mem_erase_of_ne hx3ne7).mpr hx3))
  obtain ⟨p4, s4⟩ := list_erase_sum hx3'
  set L4 := (((L.erase x7).erase x5).erase x4).erase x3 with hL4
  have hperm : L.Perm (x7 :: x5 :: x4 :: x3 :: L4) :=
    p1.trans ((p2.trans ((p3.trans (p4.cons _)).cons _)).cons _)
  have hv4 : ∀ y ∈ L4, 1 ≤ y.2 ∧ y.2 ≤ y.1 := fun y hy =>
    hv y (hperm.symm.subset (by simp [hy]))
  obtain ⟨a7, b7⟩ := x7
  obtain ⟨a5, b5⟩ := x5
  obtain ⟨a4, b4⟩ := x4
  obtain ⟨a3, b3⟩ := x3
  simp only at h7 h5 h4 h3 v7 v5 v4 v3 s1 s2 s3 s4 hperm
  have hb7 : b7 = 7 := by omega
  have hb5 : b5 = 5 := by omega
  have hb4 : b4 = 4 := by omega
  have hb3 : b3 = 3 := by omega
  subst hb7 hb5 hb4 hb3
  have hN19 : 19 ≤ N := by omega
  refine ⟨hN19, ?_⟩
  rcases hL : L4 with _ | ⟨y, _ | ⟨z, L5⟩⟩
  · rw [hL] at hperm s4
    simp only [List.map_nil, List.sum_nil] at s4
    have e7 : a7 = 7 ∨ a7 = 8 := by omega
    have e5 : a5 = 5 ∨ a5 = 6 := by omega
    have e4 : a4 = 4 ∨ a4 = 5 := by omega
    have e3 : a3 = 3 ∨ a3 = 4 := by omega
    rcases e7 with rfl | rfl <;> rcases e5 with rfl | rfl <;> rcases e4 with rfl | rfl <;>
      rcases e3 with rfl | rfl <;>
      first
      | (exfalso; omega)
      | exact Or.inl (hperm.trans (by decide))
      | (refine Or.inr (Or.inr ⟨by omega, 7, by simp, ?_⟩)
         simp only [List.map_cons, List.map_nil]; norm_num
         exact hperm.trans (by decide))
      | (refine Or.inr (Or.inr ⟨by omega, 5, by simp, ?_⟩)
         simp only [List.map_cons, List.map_nil]; norm_num
         exact hperm.trans (by decide))
      | (refine Or.inr (Or.inr ⟨by omega, 4, by simp, ?_⟩)
         simp only [List.map_cons, List.map_nil]; norm_num
         exact hperm.trans (by decide))
      | (refine Or.inr (Or.inr ⟨by omega, 3, by simp, ?_⟩)
         simp only [List.map_cons, List.map_nil]; norm_num
         exact hperm.trans (by decide))
  · rw [hL] at hperm s4 hv4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at s4
    have hy := hv4 y (List.mem_singleton_self y)
    obtain ⟨c, e⟩ := y
    simp only at hy s4
    have hc : c = 1 := by omega
    have he : e = 1 := by omega
    subst hc he
    have : a7 = 7 := by omega
    subst this
    have : a5 = 5 := by omega
    subst this
    have : a4 = 4 := by omega
    subst this
    have : a3 = 3 := by omega
    subst this
    exact Or.inr (Or.inl ⟨by omega, hperm.trans (by decide)⟩)
  · rw [hL] at hperm s4 hv4
    simp only [List.map_cons, List.sum_cons] at s4
    have hy := hv4 y (by simp)
    have hz := hv4 z (by simp)
    omega
theorem profile_420 (hn : n ≤ 20) (hp : cyclePeriod A = 420) :
    19 ≤ n ∧
    ((profile A).Perm [(3,3),(4,4),(5,5),(7,7)] ∨
      (n = 20 ∧ (profile A).Perm [(1,1),(3,3),(4,4),(5,5),(7,7)]) ∨
      (n = 20 ∧ ∃ q ∈ ({3,4,5,7} : Finset ℕ),
        (profile A).Perm ([(3,3),(4,4),(5,5),(7,7)].map
          (fun sd : ℕ × ℕ => (sd.1 + if sd.2 = q then 1 else 0, sd.2))))) := by
  obtain ⟨hv, hs, hl⟩ := profile_spec (A := A)
  exact list_profile_420 hv hs hn (hl.trans hp)

-- PROOF 304-328. Components outside a skeleton must still be charged.
private theorem profile420_facts {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (hn : n ≤ 20)
    (hp : cyclePeriod A = 420) :
    (∀ x ∈ profile A, (x.1 = x.2 ∨ (x.1 = x.2 + 1 ∧ 3 ≤ x.2)) ∧
      (x.2 = 1 ∨ x.2 = 3 ∨ x.2 = 4 ∨ x.2 = 5 ∨ x.2 = 7)) ∧
    (∀ q ∈ ({3,4,5,7} : Finset ℕ), ∃ x ∈ profile A, x.2 = q) := by
  obtain ⟨-, h1 | ⟨-, h2⟩ | ⟨-, q, hq, h3⟩⟩ := profile_420 hn hp
  · refine ⟨fun x hx => ?_, fun q hq => ?_⟩
    · rw [h1.mem_iff] at hx
      obtain ⟨a, b⟩ := x
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      dsimp only
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      refine ⟨(q, q), h1.mem_iff.mpr ?_, rfl⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      omega
  · refine ⟨fun x hx => ?_, fun q hq => ?_⟩
    · rw [h2.mem_iff] at hx
      obtain ⟨a, b⟩ := x
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      dsimp only
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      refine ⟨(q, q), h2.mem_iff.mpr ?_, rfl⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    refine ⟨fun x hx => ?_, fun q' hq' => ?_⟩
    · rw [h3.mem_iff] at hx
      obtain ⟨⟨c, c'⟩, hy, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
      dsimp only
      split_ifs <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      refine ⟨((q', q').1 + if (q', q').2 = q then 1 else 0, (q', q').2),
        h3.mem_iff.mpr (List.mem_map.mpr ⟨(q', q'), ?_, rfl⟩), rfl⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      omega
private theorem frob_case420 {G : Finset ℕ} (hsub : ∀ a ∈ G, a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 7)
    (hne : G.Nonempty) :
    max (frobenius G) 0 ≤
      16 + ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) := by
  have hG : G = ({3,4,5,7} : Finset ℕ).filter (· ∈ G) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ha => ⟨hsub a ha, ha⟩, fun h => h.2⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := frobenius_table
  have s3 := frobenius_singleton (d := 3) (by norm_num)
  have s4 := frobenius_singleton (d := 4) (by norm_num)
  have s5 := frobenius_singleton (d := 5) (by norm_num)
  have s7 := frobenius_singleton (d := 7) (by norm_num)
  by_cases h3 : 3 ∈ G <;> by_cases h4 : 4 ∈ G <;> by_cases h5 : 5 ∈ G <;>
    by_cases h7 : 7 ∈ G
  all_goals first
    | (exfalso; obtain ⟨a, ha⟩ := hne; rcases hsub a ha with rfl | rfl | rfl | rfl <;>
        contradiction)
    | (rw [hG]
       simp only [Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert,
         Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
         h3, h4, h5, h7, if_true, if_false, and_true, and_false, true_or, or_true,
         Finset.insert_empty, OfNat.ofNat_ne_one]
       norm_num
       omega)
theorem threshold_420 (hn : n = 19 ∨ n = 20) (hp : cyclePeriod A = 420) :
    threshold A ≤ n + 16 := by
  classical
  obtain ⟨hall, hex⟩ := profile420_facts (A := A) (by omega) hp
  have hprof : ∀ K ∈ components A, Active A K → (K.card, cyclicity A K) ∈ profile A := by
    intro K hK h
    unfold profile
    exact List.mem_map.mpr ⟨K, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hK, h⟩), rfl⟩
  have hβ : ∀ K ∈ components A, Active A K → ∀ x ∈ K, ∀ y ∈ K, beta A K x y ≤ 0 := by
    intro K hK h x hx y hy
    obtain ⟨h1, -⟩ := hall _ (hprof K hK h)
    simp only at h1
    unfold beta
    rcases h1 with h1 | ⟨h1, h2⟩
    · have := (alpha_cycle hK h h1 hx hy).1
      have := (cyclicity_spec hK h).1
      omega
    · have := alpha_defect_one hK h h1 (by omega) hx hy
      omega
  have hcyc : ∀ K ∈ components A, Active A K → cyclicity A K = 1 ∨ cyclicity A K = 3 ∨
      cyclicity A K = 4 ∨ cyclicity A K = 5 ∨ cyclicity A K = 7 :=
    fun K hK h => (hall _ (hprof K hK h)).2
  have hKq : ∀ q ∈ ({3,4,5,7} : Finset ℕ), ∃ K ∈ components A, Active A K ∧
      cyclicity A K = q := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := hex q hq
    unfold profile at hx
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hK)
    exact ⟨K, hK1, hK2, hxq⟩
  choose! Kq hKq1 hKq2 hKq3 using hKq
  unfold threshold
  apply csSup_le ⟨n, Or.inl rfl⟩
  rintro b (hb | ⟨s, hs, hS, rfl⟩)
  · rw [Set.mem_singleton_iff] at hb; omega
  · have hid := skeleton_bound_identity hs
    have hsize := skeleton_size hs
    set G := skelGenerators A s with hG
    have hβs : ((s.filter (fun z => decide (Active A z.1))).map
        (fun z => beta A z.1 z.2.1 z.2.2)).sum ≤ 0 := by
      have := List.sum_le_sum (l := s.filter (fun z => decide (Active A z.1)))
        (f := fun z => beta A z.1 z.2.1 z.2.2) (g := fun _ => (0 : ℤ)) (by
          intro z hz
          obtain ⟨hzs, hact⟩ := List.mem_filter.mp hz
          have hm := hs.2.1 z hzs
          exact hβ z.1 hm.1 (by simpa using hact) _ hm.2.1 _ hm.2.2)
      simpa using this
    have hGsub : ∀ a ∈ G, a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 7 := by
      intro a ha
      obtain ⟨z, hz, hact, rfl⟩ := mem_skelGenerators.mp ha
      exact hcyc z.1 (hs.2.1 z hz).1 hact
    have hnot : ∀ q ∈ ({3,4,5,7} : Finset ℕ), q ∉ G → Kq q ∉ s.map Prod.fst := by
      intro q hq hqG hin
      obtain ⟨z, hz, hzK⟩ := List.mem_map.mp hin
      apply hqG
      exact mem_skelGenerators.mpr ⟨z, hz, hzK ▸ hKq2 q hq, by rw [hzK]; exact hKq3 q hq⟩
    have hR : ∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) ≤
        ∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card := by
      calc ∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q)
          = ∑ q ∈ ({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G), q := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl (fun q _ => by split_ifs <;> rfl)
        _ ≤ ∑ q ∈ ({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G), (Kq q).card := by
            apply Finset.sum_le_sum
            intro q hq
            obtain ⟨hq1, -⟩ := Finset.mem_filter.mp hq
            have := (cyclicity_spec (hKq1 q hq1) (hKq2 q hq1)).2.1
            rw [hKq3 q hq1] at this
            exact this
        _ = ∑ K ∈ (({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G)).image Kq, K.card := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            have h1 := hKq3 a (Finset.mem_filter.mp ha).1
            have h2 := hKq3 b (Finset.mem_filter.mp hb).1
            rw [← h1, ← h2, hab]
        _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset
            intro K hK
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hK
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨hKq1 q hq1, hnot q hq1 hq2⟩
    have hF : max (frobenius G) 0 ≤
        16 + ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) := by
      by_cases h1 : 1 ∈ G
      · rw [frobenius_one h1]
        have : (0 : ℤ) ≤ ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) :=
          by positivity
        omega
      · exact frob_case420 (fun a ha => by
          rcases hGsub a ha with rfl | h | h | h | h
          · exact absurd ha h1
          all_goals omega) hS
    have e : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) =
        (s.map (fun z => (z.1.card : ℤ))).sum := by
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    have hsize' : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) +
        ((∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card : ℕ) : ℤ) = n := by
      exact_mod_cast hsize
    have hR' : ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) ≤
        ((∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card : ℕ) : ℤ) := by
      exact_mod_cast hR
    have hfin : (skelBound A s : ℤ) ≤ ((n + 16 : ℕ) : ℤ) := by
      rw [hid, ← e, Nat.cast_add, Nat.cast_ofNat]
      linarith
    exact_mod_cast hfin

-- PROOF 337-346. Missing full prime powers must be supplied elsewhere.
theorem component_budget {L : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1)
    (hs : (L.map Prod.fst).sum ≤ n) (hl : L.toFinset.lcm Prod.snd = p)
    {sd : ℕ × ℕ} (hm : sd ∈ L) (hj : sd.2 < sd.1) :
    sd.2 + 1 +
      ∑ q ∈ p.factorization.support.filter
        (fun q => ¬ q ^ p.factorization q ∣ sd.2),
        q ^ p.factorization q ≤ n := by
  classical
  set L' := L.erase sd with hL'
  have hperm : L.Perm (sd :: L') := List.perm_cons_erase hm
  have hv' : ∀ x ∈ L', 1 ≤ x.2 ∧ x.2 ≤ x.1 := fun x hx => hv x (List.mem_of_mem_erase hx)
  have hsum : (L.map Prod.fst).sum = sd.1 + (L'.map Prod.fst).sum := by
    rw [(hperm.map Prod.fst).sum_eq]
    simp
  have htf : L.toFinset = insert sd L'.toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hperm, List.toFinset_cons]
  set m := L'.toFinset.lcm Prod.snd with hmdef
  have hm0 : m ≠ 0 := by
    intro h0
    rw [hmdef, Finset.lcm_eq_zero_iff] at h0
    obtain ⟨y, hy, hy0⟩ := h0
    have := (hv' y (List.mem_toFinset.mp hy)).1
    omega
  have hd0 : sd.2 ≠ 0 := by have := hv sd hm; omega
  have hp : p = Nat.lcm sd.2 m := by
    rw [← hl, htf, Finset.lcm_insert]
    rfl
  have hw : primeWeight m ≤ (L'.map Prod.snd).sum := weight_budget hv'
  have hsf : (L'.map Prod.snd).sum ≤ (L'.map Prod.fst).sum :=
    List.sum_le_sum (fun x hx => (hv' x hx).2)
  have hfac : p.factorization = sd.2.factorization ⊔ m.factorization := by
    rw [hp]; exact Nat.factorization_lcm hd0 hm0
  have hkey : ∑ q ∈ p.factorization.support.filter (fun q => ¬ q ^ p.factorization q ∣ sd.2),
      q ^ p.factorization q ≤ primeWeight m := by
    rw [primeWeight_eq]
    have hval : ∀ q ∈ p.factorization.support.filter (fun q => ¬ q ^ p.factorization q ∣ sd.2),
        p.factorization q = m.factorization q ∧ q ∈ m.primeFactors := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hq1)
      have hlt : sd.2.factorization q < p.factorization q := by
        by_contra hge
        push_neg at hge
        exact hq2 ((hqp.pow_dvd_iff_le_factorization hd0).mpr hge)
      have hmax : p.factorization q = max (sd.2.factorization q) (m.factorization q) := by
        rw [hfac, Finsupp.sup_apply]
      have heq : p.factorization q = m.factorization q := by omega
      refine ⟨heq, ?_⟩
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    calc ∑ q ∈ p.factorization.support.filter (fun q => ¬ q ^ p.factorization q ∣ sd.2),
          q ^ p.factorization q
        = ∑ q ∈ p.factorization.support.filter (fun q => ¬ q ^ p.factorization q ∣ sd.2),
          q ^ m.factorization q := Finset.sum_congr rfl (fun q hq => by rw [(hval q hq).1])
      _ ≤ ∑ q ∈ m.primeFactors, q ^ m.factorization q :=
          Finset.sum_le_sum_of_subset (fun q hq => (hval q hq).2)
  omega

-- PROOF 334-364. Arithmetic table after the structural estimates.
private theorem defect_le_aux {D : ℕ} : ∀ L : List (ℕ × ℕ), (∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ D) →
    defectCost L ≤ D * ((L.map (fun sd => sd.1 - sd.2)).sum ^ 2 +
      min (L.map (fun sd => sd.1 - sd.2)).sum 1)
  | [], _ => by simp [defectCost]
  | x :: L, h => by
    have ih := defect_le_aux L (fun sd hsd => h sd (List.mem_cons_of_mem _ hsd))
    unfold defectCost at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    generalize (L.map (fun sd => sd.1 - sd.2)).sum = J at ih ⊢
    generalize (L.map (fun sd => if sd.2 < sd.1 then sd.2 * ((sd.1 - sd.2) ^ 2 + 1)
      else 0)).sum = C at ih ⊢
    split_ifs with hx
    · have hd := h x (List.mem_cons_self ..) hx
      have hj : 1 ≤ x.1 - x.2 := by omega
      generalize x.1 - x.2 = j at hj ⊢
      have h1 : x.2 * (j ^ 2 + 1) ≤ D * (j ^ 2 + 1) := Nat.mul_le_mul_right _ hd
      have hm : min (j + J) 1 = 1 := by omega
      rw [hm]
      rcases Nat.eq_zero_or_pos J with hJ | hJ
      · subst hJ
        simp at ih
        subst ih
        simpa using h1
      · have hm' : min J 1 = 1 := by omega
        rw [hm'] at ih
        have : D * (j ^ 2 + 1) + D * (J ^ 2 + 1) ≤ D * ((j + J) ^ 2 + 1) := by
          rw [← Nat.mul_add]
          apply Nat.mul_le_mul_left
          nlinarith
        omega
    · have : x.1 - x.2 = 0 := by omega
      rw [this, zero_add, zero_add]
      exact ih
private theorem budget_lower {p d : ℕ} (hp : p ≠ 0) (Q : Finset ℕ) (e : ℕ → ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 1 ≤ e q ∧ q ^ e q ∣ p ∧ ¬ q ^ e q ∣ d) :
    ∑ q ∈ Q, q ^ e q ≤ ∑ q ∈ p.factorization.support.filter
        (fun q => ¬ q ^ p.factorization q ∣ d), q ^ p.factorization q := by
  have hle : ∀ q ∈ Q, e q ≤ p.factorization q := fun q hq =>
    ((hQ q hq).1.pow_dvd_iff_le_factorization hp).mp (hQ q hq).2.2.1
  calc ∑ q ∈ Q, q ^ e q ≤ ∑ q ∈ Q, q ^ p.factorization q :=
        Finset.sum_le_sum (fun q hq => Nat.pow_le_pow_right (hQ q hq).1.pos (hle q hq))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro q hq
      obtain ⟨hqp, he1, -, hnd⟩ := hQ q hq
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by have := hle q hq; omega), ?_⟩
      intro hdv
      exact hnd (dvd_trans (pow_dvd_pow q (hle q hq)) hdv)
private theorem pw_lower {p : ℕ} (hp : p ≠ 0) (Q : Finset ℕ) (e : ℕ → ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 1 ≤ e q ∧ q ^ e q ∣ p) :
    ∑ q ∈ Q, q ^ e q ≤ primeWeight p := by
  have h := budget_lower (d := 1) hp Q e (fun q hq => by
    obtain ⟨hqp, he, hd⟩ := hQ q hq
    refine ⟨hqp, he, hd, fun h1 => ?_⟩
    have := Nat.le_of_dvd one_pos h1
    have h2 : q ^ 1 ≤ q ^ e q := Nat.pow_le_pow_right hqp.pos he
    have := hqp.two_le
    simp at h2
    omega)
  refine h.trans ?_
  rw [primeWeight_eq, ← Nat.support_factorization]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
theorem other_period_arithmetic {L : List (ℕ × ℕ)} {p : ℕ}
    (hv : ∀ sd ∈ L, 1 ≤ sd.2 ∧ sd.2 ≤ sd.1)
    (hs : (L.map Prod.fst).sum ≤ n) (hl : L.toFinset.lcm Prod.snd = p)
    (hr : (n = 20 ∧ 95 ≤ p ∧ p ≠ 420) ∨
      (n = 19 ∧ 130 < p ∧ p ≠ 420)) :
    n + defectCost L + n^2 / 4 + p - 1 ≤ 443 := by
  have hw := weight_budget hv
  rw [hl] at hw
  have hsub := list_sub_sum L (fun sd h => (hv sd h).2)
  have hp0 : p ≠ 0 := by rcases hr with h | h <;> omega
  have hdvd : ∀ sd ∈ L, sd.2 ∣ p := fun sd h => hl ▸ Finset.dvd_lcm (List.mem_toFinset.mpr h)
  have hfst : ∀ sd ∈ L, sd.1 ≤ n := fun sd h =>
    le_trans (List.le_sum_of_mem (List.mem_map.mpr ⟨sd, h, rfl⟩)) hs
  have hdef := fun D hD => defect_le_aux (D := D) L hD
  have hgen : ∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ n - 1 := fun sd h hlt => by
    have := hfst sd h; omega
  -- the budget for a component whose cyclicity misses prime powers of `p`
  have hbud : ∀ sd ∈ L, sd.2 < sd.1 → ∀ (Q : Finset ℕ) (e : ℕ → ℕ),
      (∀ q ∈ Q, q.Prime ∧ 1 ≤ e q ∧ q ^ e q ∣ p ∧ ¬ q ^ e q ∣ sd.2) →
      sd.2 + 1 + ∑ q ∈ Q, q ^ e q ≤ n := fun sd h hlt Q e hQ =>
    le_trans (Nat.add_le_add_left (budget_lower hp0 Q e hQ) _)
      (component_budget hv hs hl h hlt)
  generalize hJ : (L.map (fun sd => sd.1 - sd.2)).sum = J at hsub hdef
  have hfin : ∀ D Δ, (∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ D) → J ≤ Δ →
      defectCost L ≤ D * (Δ ^ 2 + min Δ 1) := by
    intro D Δ hD hJΔ
    refine (hdef D hD).trans (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_))
    · exact Nat.pow_le_pow_left hJΔ 2
    · omega
  rcases hr with ⟨rfl, hp1, hp2⟩ | ⟨rfl, hp1, hp2⟩
  · have hmem := possible_periods_20 hp1 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · -- 99
      have hπ := pw_lower hp0 {3, 11} (fun q => if q = 3 then 2 else 1) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 105
      have hπ := pw_lower hp0 {3, 5, 7} (fun _ => 1) (by decide)
      have hD : ∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ 7 := by
        intro sd h hlt
        have h1 := hgen sd h hlt
        have h2 := hdvd sd h
        by_contra hc
        have h15 : sd.2 = 15 := by
          interval_cases hx : sd.2 <;> first | omega | (exfalso; revert h2; decide)
        have := hbud sd h hlt {7} (fun _ => 1) (by rw [h15]; decide)
        simp at this; omega
      have := hfin 7 5 hD (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 110
      have hπ := pw_lower hp0 {2, 5, 11} (fun _ => 1) (by decide)
      have := hfin 19 2 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 120
      have hπ := pw_lower hp0 {2, 3, 5} (fun q => if q = 2 then 3 else 1) (by decide)
      have hD : ∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ 12 := by
        intro sd h hlt
        have h1 := hgen sd h hlt
        have h2 := hdvd sd h
        by_contra hc
        have h15 : sd.2 = 15 := by
          interval_cases hx : sd.2 <;> first | omega | (exfalso; revert h2; decide)
        have := hbud sd h hlt {2} (fun _ => 3) (by rw [h15]; decide)
        simp at this; omega
      have := hfin 12 4 hD (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 126
      have hπ := pw_lower hp0 {2, 3, 7} (fun q => if q = 3 then 2 else 1) (by decide)
      have := hfin 19 2 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 130
      have hπ := pw_lower hp0 {2, 5, 13} (fun _ => 1) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 132
      have hπ := pw_lower hp0 {2, 3, 11} (fun q => if q = 2 then 2 else 1) (by decide)
      have := hfin 19 2 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 140
      have hπ := pw_lower hp0 {2, 5, 7} (fun q => if q = 2 then 2 else 1) (by decide)
      have hD : ∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ 10 := by
        intro sd h hlt
        have h1 := hgen sd h hlt
        have h2 := hdvd sd h
        by_contra hc
        have h14 : sd.2 = 14 := by
          interval_cases hx : sd.2 <;> first | omega | (exfalso; revert h2; decide)
        have := hbud sd h hlt {2, 5} (fun q => if q = 2 then 2 else 1) (by rw [h14]; decide)
        simp at this; omega
      have := hfin 10 4 hD (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 154
      have hπ := pw_lower hp0 {2, 7, 11} (fun _ => 1) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 156
      have hπ := pw_lower hp0 {2, 3, 13} (fun q => if q = 2 then 2 else 1) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 165
      have hπ := pw_lower hp0 {3, 5, 11} (fun _ => 1) (by decide)
      have := hfin 19 1 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 168
      have hπ := pw_lower hp0 {2, 3, 7} (fun q => if q = 2 then 3 else 1) (by decide)
      have := hfin 19 2 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 180
      have hπ := pw_lower hp0 {2, 3, 5} (fun q => if q = 5 then 1 else 2) (by decide)
      have := hfin 19 2 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 210
      have hπ := pw_lower hp0 {2, 3, 5, 7} (fun _ => 1) (by decide)
      have hD : ∀ sd ∈ L, sd.2 < sd.1 → sd.2 ≤ 10 := by
        intro sd h hlt
        have h1 := hgen sd h hlt
        have h2 := hdvd sd h
        by_contra hc
        have h1415 : sd.2 = 14 ∨ sd.2 = 15 := by
          interval_cases hx : sd.2 <;> first | omega | (exfalso; revert h2; decide)
        rcases h1415 with h14 | h15
        · have := hbud sd h hlt {3, 5} (fun _ => 1) (by rw [h14]; decide)
          simp at this; omega
        · have := hbud sd h hlt {2, 7} (fun _ => 1) (by rw [h15]; decide)
          simp at this; omega
      have := hfin 10 3 hD (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 220
      have hπ := pw_lower hp0 {2, 5, 11} (fun q => if q = 2 then 2 else 1) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 252
      have hπ := pw_lower hp0 {2, 3, 7} (fun q => if q = 7 then 1 else 2) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 280
      have hπ := pw_lower hp0 {2, 5, 7} (fun q => if q = 2 then 3 else 1) (by decide)
      have := hfin 19 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · exact absurd rfl hp2
  · have hmem := possible_periods_19 hp1 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- 132
      have hπ := pw_lower hp0 {2, 3, 11} (fun q => if q = 2 then 2 else 1) (by decide)
      have := hfin 18 1 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 140
      have hπ := pw_lower hp0 {2, 5, 7} (fun q => if q = 2 then 2 else 1) (by decide)
      have := hfin 18 3 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 165
      have hπ := pw_lower hp0 {3, 5, 11} (fun _ => 1) (by decide)
      have := hfin 18 0 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 168
      have hπ := pw_lower hp0 {2, 3, 7} (fun q => if q = 2 then 3 else 1) (by decide)
      have := hfin 18 1 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 180
      have hπ := pw_lower hp0 {2, 3, 5} (fun q => if q = 5 then 1 else 2) (by decide)
      have := hfin 18 1 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · -- 210
      have hπ := pw_lower hp0 {2, 3, 5, 7} (fun _ => 1) (by decide)
      have := hfin 18 2 hgen (by simp at hπ; omega)
      norm_num at this ⊢; omega
    · exact absurd rfl hp2
theorem other_period_count
    (hr : (n = 20 ∧ 95 ≤ cyclePeriod A ∧ cyclePeriod A ≠ 420) ∨
      (n = 19 ∧ 130 < cyclePeriod A ∧ cyclePeriod A ≠ 420)) :
    numPowers A ≤ 443 := by
  have hn : 1 ≤ n := by rcases hr with h | h <;> omega
  have h1 := (structural_count (A := A) hn).1
  have h2 := crude_threshold (A := A) hn
  obtain ⟨hv, hs, hl⟩ := profile_spec (A := A)
  have h3 := other_period_arithmetic hv hs hl hr
  omega
theorem small_period_count
    (hr : (n = 20 ∧ cyclePeriod A ≤ 94) ∨ (n = 19 ∧ cyclePeriod A ≤ 130)) :
    numPowers A ≤ n + 435 := by
  have hn : 1 ≤ n := by rcases hr with h | h <;> omega
  obtain ⟨-, -, -, -, he, -⟩ := orbit_spec A
  have hk := general_index_bound (A := A) hn
  have hd := (structural_count (A := A) hn).2
  have hp := (cyclePeriod_spec (A := A)).1
  have hle := Nat.le_of_dvd (by omega) hd
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · norm_num at hk; omega
  · norm_num at hk; omega
theorem upper_bound (hn : n = 19 ∨ n = 20) :
    numPowers A ≤ n + 435 := by
  have hn1 : 1 ≤ n := by omega
  by_cases h420 : cyclePeriod A = 420
  · have h1 := (structural_count (A := A) hn1).1
    have h2 := threshold_420 hn h420
    omega
  · rcases hn with rfl | rfl
    · by_cases hs : cyclePeriod A ≤ 130
      · exact small_period_count (Or.inr ⟨rfl, hs⟩)
      · have := other_period_count (A := A) (Or.inr ⟨rfl, by omega, h420⟩)
        omega
    · by_cases hs : cyclePeriod A ≤ 94
      · exact small_period_count (Or.inl ⟨rfl, hs⟩)
      · have := other_period_count (A := A) (Or.inl ⟨rfl, by omega, h420⟩)
        omega

-- PROOF 383-410. Shifted diagonal entries give the exponent residues. Bit-row checks establish the offset formulas and separate powers 420 steps apart.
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

-- PROOF 437-442. A finite set of positive closed-walk lengths witnesses the cyclicity as its gcd. Eventual occurrence of all sufficiently large multiples gives the period identity.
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

-- PROOF 489-502. Labels 0..18 as D19; tail 19,20,..,18+l leading to 7.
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
private theorem d19Arcs_lt : ∀ x ∈ d19Arcs, x.1 < 19 ∧ x.2 < 19 := by decide
private theorem tm_low {l : ℕ} {i : ℕ} (hi : i < 19) (j : Fin (19 + l)) :
    tailMatrix l ⟨i, by omega⟩ j = true ↔ ∃ hj : j.val < 19, D19 ⟨i, hi⟩ ⟨j.val, hj⟩ = true := by
  unfold tailMatrix D19
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · exact ⟨(d19Arcs_lt _ h).2, h⟩
    · omega
    · omega
  · rintro ⟨-, h⟩
    exact Or.inl h
private theorem tp_low {l : ℕ} (t : ℕ) : ∀ {i : ℕ} (hi : i < 19) (j : Fin (19 + l)),
    boolPow (tailMatrix l) t ⟨i, by omega⟩ j = true ↔
      ∃ hj : j.val < 19, boolPow D19 t ⟨i, hi⟩ ⟨j.val, hj⟩ = true := by
  induction t with
  | zero =>
    intro i hi j
    simp only [boolPow, decide_eq_true_eq, Fin.ext_iff]
    constructor
    · rintro h; exact ⟨by omega, h⟩
    · rintro ⟨-, h⟩; exact h
  | succ t ih =>
    intro i hi j
    simp only [boolPow, boolMul, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      obtain ⟨hk, hk1'⟩ := (ih hi k).mp hk1
      have := (tm_low hk j).mp (by simpa using hk2)
      obtain ⟨hj, hj'⟩ := this
      exact ⟨hj, ⟨k.val, hk⟩, hk1', hj'⟩
    · rintro ⟨hj, k, hk1, hk2⟩
      refine ⟨⟨k.val, by omega⟩, (ih hi _).mpr ⟨k.isLt, hk1⟩, ?_⟩
      exact (tm_low k.isLt j).mpr ⟨hj, hk2⟩
private theorem tm_path {l a : ℕ} (ha : a < l) (j : Fin (19 + l)) :
    tailMatrix l ⟨19 + a, by omega⟩ j = true ↔
      (a + 1 < l ∧ j.val = 20 + a) ∨ (a + 1 = l ∧ j.val = 7) := by
  unfold tailMatrix
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · have := (d19Arcs_lt _ h).1; simp at this
    · omega
    · omega
  · rintro (h | h)
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, h.2⟩)
private theorem tp_path {l : ℕ} : ∀ s a (_ : a + s < l) (j : Fin (19 + l)),
    (boolPow (tailMatrix l) s ⟨19 + a, by omega⟩ j = true ↔ j.val = 19 + a + s) := by
  intro s
  induction s with
  | zero =>
    intro a ha j
    simp only [boolPow, decide_eq_true_eq, Fin.ext_iff]
    omega
  | succ s ih =>
    intro a ha j
    simp only [boolPow, boolMul, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      have hk := (ih a (by omega) k).mp hk1
      have hk' : k = ⟨19 + (a + s), by omega⟩ := Fin.ext (by simp; omega)
      rw [hk'] at hk2
      rcases (tm_path (by omega) j).mp hk2 with h | h <;> omega
    · intro hj
      refine ⟨⟨19 + (a + s), by omega⟩, (ih a (by omega) _).mpr (by simp; omega), ?_⟩
      exact (tm_path (by omega) j).mpr (Or.inl ⟨by omega, by omega⟩)
private theorem tp_exit {l a : ℕ} (ha : a < l) (u : ℕ) (j : Fin (19 + l)) :
    boolPow (tailMatrix l) (l - a + u) ⟨19 + a, by omega⟩ j =
      boolPow (tailMatrix l) u ⟨7, by omega⟩ j := by
  have hrow : ∀ k : Fin (19 + l),
      boolPow (tailMatrix l) (l - a) ⟨19 + a, by omega⟩ k = true ↔ k.val = 7 := by
    intro k
    rw [show l - a = (l - a - 1) + 1 by omega]
    simp only [boolPow, boolMul, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm1, hm2⟩
      have hm := (tp_path (l - a - 1) a (by omega) m).mp hm1
      have hm' : m = ⟨19 + (l - 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hm'] at hm2
      rcases (tm_path (by omega) k).mp hm2 with h | h <;> omega
    · intro hk
      refine ⟨⟨19 + (l - 1), by omega⟩, (tp_path (l - a - 1) a (by omega) _).mpr (by simp; omega),
        ?_⟩
      exact (tm_path (by omega) k).mpr (Or.inr ⟨by omega, hk⟩)
  rw [boolPow_add]
  simp only [boolMul]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have : k = ⟨7, by omega⟩ := Fin.ext ((hrow k).mp hk1)
    rwa [this] at hk2
  · intro h
    exact ⟨⟨7, by omega⟩, (hrow _).mpr rfl, h⟩
private theorem tail_periodFrom (l : ℕ) : PeriodFrom (tailMatrix l) (l + 35) 420 := by
  intro t ht
  funext x j
  rw [Bool.eq_iff_iff]
  by_cases hx : x.val < 19
  · have e : x = ⟨x.val, by omega⟩ := rfl
    rw [e, tp_low t hx, tp_low (t + 420) hx, periodFrom19 t (by omega)]
  · obtain ⟨a, ha⟩ : ∃ a, x.val = 19 + a := ⟨x.val - 19, by omega⟩
    have hal : a < l := by have := x.isLt; omega
    have e : x = ⟨19 + a, by omega⟩ := Fin.ext ha
    rw [e, show t = l - a + (t - (l - a)) by omega, tp_exit hal,
      show l - a + (t - (l - a)) + 420 = l - a + (t - (l - a) + 420) by omega, tp_exit hal,
      tp_low _ (by norm_num : 7 < 19), tp_low _ (by norm_num : 7 < 19),
      periodFrom19 (t - (l - a)) (by omega)]
private theorem tail_diag (l s : ℕ) :
    boolPow (tailMatrix l) s ⟨0, by omega⟩ ⟨0, by omega⟩ = decide (3 ∣ s) ∧
    boolPow (tailMatrix l) s ⟨3, by omega⟩ ⟨3, by omega⟩ = decide (4 ∣ s) ∧
    boolPow (tailMatrix l) s ⟨7, by omega⟩ ⟨7, by omega⟩ = decide (5 ∣ s) ∧
    boolPow (tailMatrix l) s ⟨12, by omega⟩ ⟨12, by omega⟩ = decide (7 ∣ s) := by
  obtain ⟨d3, d4, d5, d7⟩ := diag19 s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← d3, Bool.eq_iff_iff, tp_low s (by norm_num : 0 < 19)]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp, h⟩⟩
  · rw [← d4, Bool.eq_iff_iff, tp_low s (by norm_num : 3 < 19)]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp, h⟩⟩
  · rw [← d5, Bool.eq_iff_iff, tp_low s (by norm_num : 7 < 19)]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp, h⟩⟩
  · rw [← d7, Bool.eq_iff_iff, tp_low s (by norm_num : 12 < 19)]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp, h⟩⟩
private theorem tail_period (l : ℕ) : period (tailMatrix l) = 420 := by
  obtain ⟨hk, hp, hkp, -, -, hmin⟩ := orbit_spec (tailMatrix l)
  have hdvd := (hmin _ _ (by omega) (by norm_num) (tail_periodFrom l)).2
  have heq := hkp (index (tailMatrix l)) le_rfl
  have hmod := modEq420_of_diag heq _ _ _ _ (tail_diag l)
  have h420 : 420 ∣ period (tailMatrix l) := by
    have := (Nat.modEq_iff_dvd' (by omega)).mp hmod
    simpa using this
  exact Nat.dvd_antisymm hdvd h420
theorem tail_cycle_period (l : ℕ) : cyclePeriod (tailMatrix l) = 420 := by
  rw [← exact_period (by omega)]
  exact tail_period l
private theorem d19_7_18 (t : ℕ) :
    boolPow D19 t 7 18 = true ↔ ∃ r ∈ Generated {5,7}, t = 11 + r := by
  have h := offsets_all (A := D19) (R := rows19) rfl rows19_spec periodFrom19 (c := 11)
    (by norm_num) ⟨offX 11, by decide⟩ ⟨offY 11, by decide⟩
    (off19_check 11 (by norm_num) (by norm_num)) t
  exact h
private theorem d19_blk_arc : ∀ i j : Fin 19, D19 i j = true →
    min 1 ((i : ℕ) / 3) + min 1 ((i : ℕ) / 7) + min 1 ((i : ℕ) / 12) ≤
      min 1 ((j : ℕ) / 3) + min 1 ((j : ℕ) / 7) + min 1 ((j : ℕ) / 12) := by
  unfold D19
  decide +kernel
private theorem d19_blk_walk (t : ℕ) : ∀ i j : Fin 19, boolPow D19 t i j = true →
    min 1 ((i : ℕ) / 3) + min 1 ((i : ℕ) / 7) + min 1 ((i : ℕ) / 12) ≤
      min 1 ((j : ℕ) / 3) + min 1 ((j : ℕ) / 7) + min 1 ((j : ℕ) / 12) := by
  induction t with
  | zero =>
    intro i j h
    simp only [boolPow, decide_eq_true_eq] at h
    subst h
    exact le_rfl
  | succ t ih =>
    intro i j h
    simp only [boolPow, boolMul, decide_eq_true_eq] at h
    obtain ⟨k, h1, h2⟩ := h
    exact le_trans (ih i k h1) (d19_blk_arc k j h2)
private theorem d19_conn : ∀ i j : Fin 19,
    min 1 ((i : ℕ) / 3) + min 1 ((i : ℕ) / 7) + min 1 ((i : ℕ) / 12) =
      min 1 ((j : ℕ) / 3) + min 1 ((j : ℕ) / 7) + min 1 ((j : ℕ) / 12) →
    ∃ t : Fin 7, ((stepR rows19)^[(t : ℕ)] (2 ^ (i : ℕ))).testBit j = true := by
  decide +kernel
private theorem tail_no_loop (l : ℕ) (v : Fin (19 + l)) (hv : 19 ≤ v.val) (t : ℕ)
    (ht : 0 < t) : boolPow (tailMatrix l) t v v = false := by
  obtain ⟨a, ha⟩ : ∃ a, v.val = 19 + a := ⟨v.val - 19, by omega⟩
  have hal : a < l := by have := v.isLt; omega
  have e : v = ⟨19 + a, by omega⟩ := Fin.ext ha
  rw [e, ← Bool.not_eq_true]
  intro h
  by_cases hs : a + t < l
  · have h2 := (tp_path t a hs _).mp h
    have h3 : (19 + a : ℕ) = 19 + a + t := h2
    omega
  · rw [show t = l - a + (t - (l - a)) by omega, tp_exit hal,
      tp_low _ (by norm_num : 7 < 19)] at h
    obtain ⟨hj, -⟩ := h
    have : (19 + a : ℕ) < 19 := hj
    omega
private theorem tail_conn (l : ℕ) (u v : Fin (19 + l)) (hu : u.val < 19) (hv : v.val < 19)
    (hB : min 1 (u.val / 3) + min 1 (u.val / 7) + min 1 (u.val / 12) =
      min 1 (v.val / 3) + min 1 (v.val / 7) + min 1 (v.val / 12)) :
    ∃ t, WalkIn (tailMatrix l) Finset.univ u v t := by
  obtain ⟨t, ht⟩ := d19_conn ⟨u.val, hu⟩ ⟨v.val, hv⟩ hB
  refine ⟨t, (walk_univ _).mpr ?_⟩
  have e : u = ⟨u.val, by omega⟩ := rfl
  rw [e, tp_low _ hu]
  refine ⟨hv, ?_⟩
  rw [boolPow_eq_testBit D19 rows19 rfl rows19_spec]
  exact ht
private theorem tail_blk_walk (l : ℕ) (u v : Fin (19 + l)) (hu : u.val < 19) (t : ℕ)
    (h : WalkIn (tailMatrix l) Finset.univ u v t) :
    v.val < 19 ∧ min 1 (u.val / 3) + min 1 (u.val / 7) + min 1 (u.val / 12) ≤
      min 1 (v.val / 3) + min 1 (v.val / 7) + min 1 (v.val / 12) := by
  rw [walk_univ] at h
  have e : u = ⟨u.val, by omega⟩ := rfl
  rw [e, tp_low _ hu] at h
  obtain ⟨hv, h⟩ := h
  exact ⟨hv, d19_blk_walk t ⟨u.val, hu⟩ ⟨v.val, hv⟩ h⟩
private theorem comp_cyc {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) {r : Fin n} (hr : r ∈ K) {q : ℕ} (hq : 0 < q)
    (hd : ∀ s, boolPow A s r r = decide (q ∣ s)) :
    Active A K ∧ cyclicity A K = q := by
  have hwq : WalkIn A K r r q :=
    (component_convex hK hr hr q).mp ((walk_univ q).mpr (by rw [hd]; simp))
  have h : Active A K := ⟨r, q, hq, hwq⟩
  obtain ⟨-, -, hspec⟩ := cyclicity_spec hK h
  refine ⟨h, Nat.dvd_antisymm ((hspec r hr _).mp dvd_rfl q hq hwq) ?_⟩
  apply (hspec r hr q).mpr
  intro t ht hw
  have := (walk_univ t).mp ((component_convex hK hr hr t).mpr hw)
  rw [hd] at this
  simpa using this
private theorem tail_active (l : ℕ) (K : Finset (Fin (19 + l)))
    (hK : K ∈ components (tailMatrix l)) (h : Active (tailMatrix l) K) :
    ∃ q, (q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7) ∧ K.card = q ∧ cyclicity (tailMatrix l) K = q := by
  have h' := h
  obtain ⟨z, t0, ht0, hzw⟩ := h'
  have hzK := walk_left_mem hzw
  have hlow : ∀ y ∈ K, y.val < 19 := by
    intro y hy
    by_contra hc
    obtain ⟨a, ha⟩ := comp_reach hK hy hzK
    obtain ⟨b, hb⟩ := comp_reach hK hzK hy
    have hw := walk_append (walk_append ha (walk_mono (Finset.subset_univ _) hzw)) hb
    rw [walk_univ, tail_no_loop l y (by omega) _ (by omega)] at hw
    exact Bool.false_ne_true hw
  have hz19 := hlow z hzK
  have hblk : ∀ y ∈ K, min 1 (y.val / 3) + min 1 (y.val / 7) + min 1 (y.val / 12) =
      min 1 (z.val / 3) + min 1 (z.val / 7) + min 1 (z.val / 12) := by
    intro y hy
    obtain ⟨a, ha⟩ := comp_reach hK hy hzK
    obtain ⟨b, hb⟩ := comp_reach hK hzK hy
    have h1 := (tail_blk_walk l y z (hlow y hy) a ha).2
    have h2 := (tail_blk_walk l z y hz19 b hb).2
    omega
  have key : ∀ (r : ℕ) (hr : r < 19),
      min 1 (r / 3) + min 1 (r / 7) + min 1 (r / 12) =
        min 1 (z.val / 3) + min 1 (z.val / 7) + min 1 (z.val / 12) →
      (⟨r, by omega⟩ : Fin (19 + l)) ∈ K := by
    intro r hr hrB
    exact comp_closed hK hzK (tail_conn l z ⟨r, by omega⟩ hz19 hr hrB.symm)
      (tail_conn l ⟨r, by omega⟩ z hr hz19 hrB)
  have hcardle : ∀ lo hi, (∀ y ∈ K, lo ≤ y.val ∧ y.val < hi) → K.card ≤ hi - lo := by
    intro lo hi hrange
    have := Finset.card_le_card_of_injOn (s := K) (t := Finset.Ico lo hi) (fun v => v.val)
      (by
        intro v hv
        have := hrange v hv
        simp only [Finset.mem_coe, Finset.mem_Ico]
        omega)
      (by
        intro a _ b _ hab
        exact Fin.ext hab)
    simpa using this
  have h2 := (cyclicity_spec hK h).2.1
  rcases (show z.val < 3 ∨ (3 ≤ z.val ∧ z.val < 7) ∨ (7 ≤ z.val ∧ z.val < 12) ∨
      12 ≤ z.val by omega) with hz | hz | hz | hz
  · obtain ⟨-, hcy⟩ := comp_cyc hK (key 0 (by norm_num) (by omega)) (q := 3) (by norm_num)
      (fun s => (tail_diag l s).1)
    have h1 := hcardle 0 3 (fun y hy => by have := hblk y hy; have := hlow y hy; omega)
    exact ⟨3, by norm_num, by omega, hcy⟩
  · obtain ⟨-, hcy⟩ := comp_cyc hK (key 3 (by norm_num) (by omega)) (q := 4) (by norm_num)
      (fun s => (tail_diag l s).2.1)
    have h1 := hcardle 3 7 (fun y hy => by have := hblk y hy; have := hlow y hy; omega)
    exact ⟨4, by norm_num, by omega, hcy⟩
  · obtain ⟨-, hcy⟩ := comp_cyc hK (key 7 (by norm_num) (by omega)) (q := 5) (by norm_num)
      (fun s => (tail_diag l s).2.2.1)
    have h1 := hcardle 7 12 (fun y hy => by have := hblk y hy; have := hlow y hy; omega)
    exact ⟨5, by norm_num, by omega, hcy⟩
  · obtain ⟨-, hcy⟩ := comp_cyc hK (key 12 (by norm_num) (by omega)) (q := 7) (by norm_num)
      (fun s => (tail_diag l s).2.2.2)
    have h1 := hcardle 12 19 (fun y hy => by have := hblk y hy; have := hlow y hy; omega)
    exact ⟨7, by norm_num, by omega, hcy⟩
private theorem thr16 {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hβ : ∀ K ∈ components A, Active A K → ∀ x ∈ K, ∀ y ∈ K, beta A K x y ≤ 0)
    (hcyc : ∀ K ∈ components A, Active A K → cyclicity A K = 1 ∨ cyclicity A K = 3 ∨
      cyclicity A K = 4 ∨ cyclicity A K = 5 ∨ cyclicity A K = 7)
    (hKq : ∀ q ∈ ({3,4,5,7} : Finset ℕ), ∃ K ∈ components A, Active A K ∧
      cyclicity A K = q) :
    threshold A ≤ n + 16 := by
  classical
  choose! Kq hKq1 hKq2 hKq3 using hKq
  unfold threshold
  apply csSup_le ⟨n, Or.inl rfl⟩
  rintro b (hb | ⟨s, hs, hS, rfl⟩)
  · rw [Set.mem_singleton_iff] at hb; omega
  · have hid := skeleton_bound_identity hs
    have hsize := skeleton_size hs
    set G := skelGenerators A s with hG
    have hβs : ((s.filter (fun z => decide (Active A z.1))).map
        (fun z => beta A z.1 z.2.1 z.2.2)).sum ≤ 0 := by
      have := List.sum_le_sum (l := s.filter (fun z => decide (Active A z.1)))
        (f := fun z => beta A z.1 z.2.1 z.2.2) (g := fun _ => (0 : ℤ)) (by
          intro z hz
          obtain ⟨hzs, hact⟩ := List.mem_filter.mp hz
          have hm := hs.2.1 z hzs
          exact hβ z.1 hm.1 (by simpa using hact) _ hm.2.1 _ hm.2.2)
      simpa using this
    have hGsub : ∀ a ∈ G, a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 7 := by
      intro a ha
      obtain ⟨z, hz, hact, rfl⟩ := mem_skelGenerators.mp ha
      exact hcyc z.1 (hs.2.1 z hz).1 hact
    have hnot : ∀ q ∈ ({3,4,5,7} : Finset ℕ), q ∉ G → Kq q ∉ s.map Prod.fst := by
      intro q hq hqG hin
      obtain ⟨z, hz, hzK⟩ := List.mem_map.mp hin
      apply hqG
      exact mem_skelGenerators.mpr ⟨z, hz, hzK ▸ hKq2 q hq, by rw [hzK]; exact hKq3 q hq⟩
    have hR : ∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) ≤
        ∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card := by
      calc ∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q)
          = ∑ q ∈ ({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G), q := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl (fun q _ => by split_ifs <;> rfl)
        _ ≤ ∑ q ∈ ({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G), (Kq q).card := by
            apply Finset.sum_le_sum
            intro q hq
            obtain ⟨hq1, -⟩ := Finset.mem_filter.mp hq
            have := (cyclicity_spec (hKq1 q hq1) (hKq2 q hq1)).2.1
            rw [hKq3 q hq1] at this
            exact this
        _ = ∑ K ∈ (({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G)).image Kq, K.card := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            have h1 := hKq3 a (Finset.mem_filter.mp ha).1
            have h2 := hKq3 b (Finset.mem_filter.mp hb).1
            rw [← h1, ← h2, hab]
        _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset
            intro K hK
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hK
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨hKq1 q hq1, hnot q hq1 hq2⟩
    have hF : max (frobenius G) 0 ≤
        16 + ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) := by
      by_cases h1 : 1 ∈ G
      · rw [frobenius_one h1]
        have : (0 : ℤ) ≤ ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) :=
          by positivity
        omega
      · exact frob_case420 (fun a ha => by
          rcases hGsub a ha with rfl | h | h | h | h
          · exact absurd ha h1
          all_goals omega) hS
    have e : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) =
        (s.map (fun z => (z.1.card : ℤ))).sum := by
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    have hsize' : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) +
        ((∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card : ℕ) : ℤ) = n := by
      exact_mod_cast hsize
    have hR' : ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) ≤
        ((∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card : ℕ) : ℤ) := by
      exact_mod_cast hR
    have hfin : (skelBound A s : ℤ) ≤ ((n + 16 : ℕ) : ℤ) := by
      rw [hid, ← e, Nat.cast_add, Nat.cast_ofNat]
      linarith
    exact_mod_cast hfin
theorem tail_threshold (l : ℕ) : threshold (tailMatrix l) ≤ l + 35 := by
  have hcomp := tail_active l
  have h := thr16 (A := tailMatrix l)
    (fun K hK h x hx y hy => by
      obtain ⟨q, -, hc, hcy⟩ := hcomp K hK h
      unfold beta
      have := (alpha_cycle hK h (hc.trans hcy.symm) hx hy).1
      have := (cyclicity_spec hK h).1
      omega)
    (fun K hK h => by
      obtain ⟨q, hq, -, hcy⟩ := hcomp K hK h
      omega)
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨compOf (tailMatrix l) ⟨0, by omega⟩, compOf_mem _ _,
          comp_cyc (compOf_mem _ _) (self_mem_compOf _ _) (by norm_num)
            (fun s => (tail_diag l s).1)⟩
      · exact ⟨compOf (tailMatrix l) ⟨3, by omega⟩, compOf_mem _ _,
          comp_cyc (compOf_mem _ _) (self_mem_compOf _ _) (by norm_num)
            (fun s => (tail_diag l s).2.1)⟩
      · exact ⟨compOf (tailMatrix l) ⟨7, by omega⟩, compOf_mem _ _,
          comp_cyc (compOf_mem _ _) (self_mem_compOf _ _) (by norm_num)
            (fun s => (tail_diag l s).2.2.1)⟩
      · exact ⟨compOf (tailMatrix l) ⟨12, by omega⟩, compOf_mem _ _,
          comp_cyc (compOf_mem _ _) (self_mem_compOf _ _) (by norm_num)
            (fun s => (tail_diag l s).2.2.2)⟩)
  omega
theorem tail_critical_gap (l : ℕ) :
    boolPow (tailMatrix l) (l + 34) ≠ boolPow (tailMatrix l) (l + 454) := by
  have h34 : boolPow D19 34 7 18 = false := by
    rw [← Bool.not_eq_true, d19_7_18]
    rintro ⟨r, hr, hr'⟩
    rw [show r = 23 by omega] at hr
    exact gaps_5_7.2.2 hr
  have h454 : boolPow D19 454 7 18 = true := by
    rw [d19_7_18]
    exact ⟨443, by rw [mem_gen57]; exact ⟨4, by norm_num, by norm_num, by norm_num⟩, rfl⟩
  have key : ∀ t, boolPow (tailMatrix l) (l + t) ⟨if l = 0 then 7 else 19, by split_ifs <;> omega⟩
      ⟨18, by omega⟩ = boolPow D19 t 7 18 := by
    intro t
    rw [Bool.eq_iff_iff]
    by_cases hl : l = 0
    · subst hl
      simp only [if_true, zero_add]
      rw [tp_low t (by norm_num : 7 < 19)]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by norm_num, h⟩⟩
    · have e : (⟨if l = 0 then 7 else 19, by split_ifs <;> omega⟩ : Fin (19 + l)) =
          ⟨19 + 0, by omega⟩ := Fin.ext (by simp [hl])
      rw [e, show l + t = l - 0 + t by omega, tp_exit (by omega), tp_low t (by norm_num : 7 < 19)]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by norm_num, h⟩⟩
  intro h
  have := congrFun (congrFun h ⟨if l = 0 then 7 else 19, by split_ifs <;> omega⟩) ⟨18, by omega⟩
  rw [key 34, key 454, h34, h454] at this
  exact Bool.false_ne_true this
theorem tail_exact (l : ℕ) :
    numPowers (tailMatrix l) = l + 454 ∧
    index (tailMatrix l) = l + 35 ∧ period (tailMatrix l) = 420 := by
  obtain ⟨hk, hp, hkp, -, he, hmin⟩ := orbit_spec (tailMatrix l)
  have hper := tail_period l
  have hk1 := (hmin _ _ (by omega) (by norm_num) (tail_periodFrom l)).1
  have hk2 : l + 35 ≤ index (tailMatrix l) := by
    by_contra hlt
    push_neg at hlt
    apply tail_critical_gap l
    have := hkp (l + 34) (by omega)
    rw [hper] at this
    rw [this]
  refine ⟨?_, by omega, hper⟩
  rw [he, hper]
  omega

-- PROOF 442-446. Sharpened small-period bounds and necessity of period 420.
theorem sharp_small_count
    (hr : (n = 20 ∧ cyclePeriod A ≤ 94) ∨ (n = 19 ∧ cyclePeriod A ≤ 130)) :
    numPowers A ≤ if n = 19 then 450 else 452 := by
  have hn : 1 ≤ n := by rcases hr with h | h <;> omega
  obtain ⟨-, -, -, -, he, -⟩ := orbit_spec A
  have hk := general_index_bound (A := A) hn
  have hd := (structural_count (A := A) hn).2
  have hp := (cyclePeriod_spec (A := A)).1
  have hle := Nat.le_of_dvd (by omega) hd
  have hpw : 1 < cyclePeriod A → primeWeight (cyclePeriod A) ≤ n :=
    fun h => (defect_budget (A := A) h).1
  have hpw1 : ∀ q k, q.Prime → 1 ≤ k → q ^ k ∣ cyclePeriod A → q ^ k ≤ n := by
    intro q k hq hk hdv
    have h1 : 1 < cyclePeriod A := by
      by_contra h1
      have : cyclePeriod A = 1 := by omega
      rw [this] at hdv
      have := Nat.le_of_dvd one_pos hdv
      have h2 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
      have := hq.two_le
      simp at h2
      omega
    have := pw_lower (p := cyclePeriod A) (by omega) {q} (fun _ => k) (by simpa using ⟨hq, hk, hdv⟩)
    simp at this
    exact this.trans (hpw h1)
  rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have h91 : cyclePeriod A ≤ 91 := by
      by_contra hc
      have : cyclePeriod A = 92 ∨ cyclePeriod A = 93 ∨ cyclePeriod A = 94 := by omega
      rcases this with h' | h' | h'
      · have := hpw1 23 1 (by norm_num) le_rfl (by rw [h']; norm_num); omega
      · have := hpw1 31 1 (by norm_num) le_rfl (by rw [h']; norm_num); omega
      · have := hpw1 47 1 (by norm_num) le_rfl (by rw [h']; norm_num); omega
    norm_num at hk ⊢
    omega
  · have h126 : cyclePeriod A ≤ 126 := by
      by_contra hc
      have : cyclePeriod A = 127 ∨ cyclePeriod A = 128 ∨ cyclePeriod A = 129 ∨
          cyclePeriod A = 130 := by omega
      rcases this with h' | h' | h' | h'
      · have := hpw1 127 1 (by norm_num) le_rfl (by rw [h']; norm_num); omega
      · have := hpw1 2 7 (by norm_num) (by norm_num) (by rw [h']; norm_num); omega
      · have := hpw1 43 1 (by norm_num) le_rfl (by rw [h']; norm_num); omega
      · have := pw_lower (p := cyclePeriod A) (by omega) {2, 5, 13} (fun _ => 1)
          (by rw [h']; decide)
        have := hpw (by omega)
        simp at *
        omega
    norm_num at hk ⊢
    omega
theorem maximizing_period (hn : n = 19 ∨ n = 20) (hN : numPowers A = n + 435) :
    period A = 420 ∧ cyclePeriod A = 420 := by
  have hn1 : 1 ≤ n := by omega
  have hcp : cyclePeriod A = 420 := by
    by_contra h420
    rcases hn with rfl | rfl
    · by_cases hs : cyclePeriod A ≤ 130
      · have := sharp_small_count (A := A) (Or.inr ⟨rfl, hs⟩)
        simp at this
        omega
      · have := other_period_count (A := A) (Or.inr ⟨rfl, by omega, h420⟩)
        omega
    · by_cases hs : cyclePeriod A ≤ 94
      · have := sharp_small_count (A := A) (Or.inl ⟨rfl, hs⟩)
        simp at this
        omega
      · have := other_period_count (A := A) (Or.inl ⟨rfl, by omega, h420⟩)
        omega
  exact ⟨(exact_period hn1).trans hcp, hcp⟩

-- PROOF 447-484. Exact condition (i)-(ii), including either bridge orientation.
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
private theorem e19_cycle_components {A : Matrix (Fin 19) (Fin 19) Bool}
    (hp : cyclePeriod A = 420) :
    ∃ K3 K4 K5 K7 : Finset (Fin 19),
      components A = {K3, K4, K5, K7} ∧
      K3.card = 3 ∧ K4.card = 4 ∧ K5.card = 5 ∧ K7.card = 7 ∧
      (∀ K ∈ components A, Active A K ∧ K.card = cyclicity A K) := by
  classical
  have hperm : (profile A).Perm [(3,3),(4,4),(5,5),(7,7)] := by
    obtain ⟨-, h1 | ⟨hn, -⟩ | ⟨hn, -⟩⟩ := profile_420 (by norm_num) hp
    · exact h1
    all_goals omega
  have hex : ∀ q ∈ ({3,4,5,7} : Finset ℕ),
      ∃ K ∈ components A, Active A K ∧ K.card = q ∧ cyclicity A K = q := by
    intro q hq
    have hm : (q,q) ∈ profile A := hperm.mem_iff.mpr (by
      simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, and_self] using hq)
    unfold profile at hm
    obtain ⟨K, hK, he⟩ := List.mem_map.mp hm
    obtain ⟨hmK, haK⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hK)
    exact ⟨K, hmK, haK, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
  obtain ⟨K3, m3, a3, c3, d3⟩ := hex 3 (by simp)
  obtain ⟨K4, m4, a4, c4, d4⟩ := hex 4 (by simp)
  obtain ⟨K5, m5, a5, c5, d5⟩ := hex 5 (by simp)
  obtain ⟨K7, m7, a7, c7, d7⟩ := hex 7 (by simp)
  have e34 : K3 ≠ K4 := by intro e; rw [e] at c3; omega
  have e35 : K3 ≠ K5 := by intro e; rw [e] at c3; omega
  have e37 : K3 ≠ K7 := by intro e; rw [e] at c3; omega
  have e45 : K4 ≠ K5 := by intro e; rw [e] at c4; omega
  have e47 : K4 ≠ K7 := by intro e; rw [e] at c4; omega
  have e57 : K5 ≠ K7 := by intro e; rw [e] at c5; omega
  have hsub : ({K3,K4,K5,K7} : Finset _) ⊆ components A := by
    intro K hK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl <;> assumption
  have hsum : ∑ K ∈ ({K3,K4,K5,K7} : Finset _), K.card = 19 := by
    simp [e34, e35, e37, e45, e47, e57, c3, c4, c5, c7]
  have heq : components A = {K3,K4,K5,K7} := by
    apply Finset.Subset.antisymm ?_ hsub
    intro K hK
    by_contra hnot
    have hle := Finset.sum_le_sum_of_subset (f := fun L : Finset (Fin 19) => L.card)
      (Finset.insert_subset hK hsub)
    rw [Finset.sum_insert hnot, hsum, sum_card_components] at hle
    have hpos := Finset.card_pos.mpr ((components_partition (A := A)).1 K hK)
    omega
  refine ⟨K3, K4, K5, K7, heq, c3, c4, c5, c7, ?_⟩
  intro K hK
  rw [heq] at hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  rcases hK with rfl | rfl | rfl | rfl
  · exact ⟨a3, c3.trans d3.symm⟩
  · exact ⟨a4, c4.trans d4.symm⟩
  · exact ⟨a5, c5.trans d5.symm⟩
  · exact ⟨a7, c7.trans d7.symm⟩

private theorem e19_critical_walk {A : Matrix (Fin 19) (Fin 19) Bool}
    (hp : period A = 420) (hcp : cyclePeriod A = 420) (hi : index A = 35)
    (hall : ∀ K ∈ components A, Active A K) :
    ∃ u v : Fin 19, ∃ s : List (Segment 19),
      boolPow A 34 u v = false ∧ Skeleton A s ∧
      Realizes A s u v 454 ∧ 35 ≤ skelBound A s := by
  classical
  have hS : ∀ s, Skeleton A s → (skelGenerators A s).Nonempty := by
    intro s hs
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil s hs.1
    exact ⟨cyclicity A z.1,
      mem_skelGenerators.mpr ⟨z, hz, hall _ (hs.2.1 z hz).1, rfl⟩⟩
  have hmod : ∀ s, Skeleton A s →
      Nat.ModEq ((skelGenerators A s).gcd id) 34 454 := by
    intro s hs
    obtain ⟨d, hd⟩ := hS s hs
    have hdvd : (skelGenerators A s).gcd id ∣ 420 := by
      apply dvd_trans (Finset.gcd_dvd hd)
      obtain ⟨z, hz, ha, rfl⟩ := mem_skelGenerators.mp hd
      rw [← hcp]
      exact (cyclePeriod_spec (A := A)).2 _ (hs.2.1 z hz).1 ha
    exact Nat.ModEq.of_dvd hdvd (by decide : Nat.ModEq 420 34 454)
  have hmon : ∀ u v : Fin 19, boolPow A 34 u v = true → boolPow A 454 u v = true := by
    intro u v huv
    obtain ⟨s, hs, hr⟩ := (skeleton_decomposition 34).mp ((walk_univ 34).mpr huv)
    have hb := (threshold_spec (A := A)).2 s hs (hS s hs)
    have ht := threshold_420 (A := A) (Or.inl rfl) hcp
    exact (walk_univ 454).mp (realizes_walk s u v 454 hs.2.2.2
      (skeleton_eventual hs (hS s hs) hr (by omega) (hmod s hs).symm))
  have hne : boolPow A 34 ≠ boolPow A 454 := by
    intro he
    have hinj := (orbit_spec A).2.2.2.1
    have heq := hinj (by rw [hi, hp]; constructor <;> norm_num)
      (by rw [hi, hp]; constructor <;> norm_num) he
    omega
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin 19, boolPow A 34 u v ≠ boolPow A 454 u v := by
    by_contra hn
    apply hne
    funext u v
    by_contra huv
    exact hn ⟨u, v, huv⟩
  have hfalse : boolPow A 34 u v = false := by
    cases he : boolPow A 34 u v
    · rfl
    · exact False.elim (huv (he.trans (hmon u v he).symm))
  have htrue : boolPow A 454 u v = true := by
    cases he : boolPow A 454 u v
    · exact False.elim (huv (hfalse.trans he.symm))
    · rfl
  obtain ⟨s, hs, hr⟩ := (skeleton_decomposition 454).mp ((walk_univ 454).mpr htrue)
  refine ⟨u, v, s, hfalse, hs, hr, ?_⟩
  by_contra hsmall
  have hw := (walk_univ 34).mp (realizes_walk s u v 34 hs.2.2.2
    (skeleton_eventual hs (hS s hs) hr (by omega) (hmod s hs)))
  rw [hfalse] at hw
  exact Bool.false_ne_true hw

private theorem e19_skeleton_generators {A : Matrix (Fin 19) (Fin 19) Bool}
    (hall : ∀ K ∈ components A, Active A K ∧ K.card = cyclicity A K)
    (hvals : ∀ K ∈ components A, K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 7)
    (hinj : ∀ K ∈ components A, ∀ L ∈ components A, K.card = L.card → K = L)
    {s : List (Segment 19)} (hs : Skeleton A s) (hlarge : 35 ≤ skelBound A s) :
    skelGenerators A s = {5,7} ∧ (s.map (fun z => z.1.card)).sum = 12 := by
  classical
  have hf : s.filter (fun z => decide (Active A z.1)) = s :=
    List.filter_eq_self.mpr (fun z hz => by simpa using (hall _ (hs.2.1 z hz).1).1)
  have hm : s.map (fun z => cyclicity A z.1) = s.map (fun z => z.1.card) :=
    List.map_congr_left (fun z hz => (hall _ (hs.2.1 z hz).1).2.symm)
  have hd : (s.map (fun z => z.1.card)).Nodup := by
    have hmap := hs.2.2.1.map_on (f := fun K : Finset (Fin 19) => K.card) (by
      intro K hK L hL he
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hK
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
      exact hinj _ (hs.2.1 z hz).1 _ (hs.2.1 w hw).1 he)
    simpa only [List.map_map, Function.comp_def] using hmap
  have hsum : ∑ q ∈ skelGenerators A s, q = (s.map (fun z => z.1.card)).sum := by
    unfold skelGenerators
    rw [hf, hm]
    simpa [Function.comp_def] using List.sum_toFinset (fun q : ℕ => q) hd
  have hsub : ∀ q ∈ skelGenerators A s, q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7 := by
    intro q hq
    obtain ⟨z, hz, -, rfl⟩ := mem_skelGenerators.mp hq
    rw [← (hall _ (hs.2.1 z hz).1).2]
    exact hvals _ (hs.2.1 z hz).1
  have hne : (skelGenerators A s).Nonempty := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil s hs.1
    exact ⟨_, mem_skelGenerators.mpr ⟨z, hz, (hall _ (hs.2.1 z hz).1).1, rfl⟩⟩
  have hb : ((s.filter (fun z => decide (Active A z.1))).map
      (fun z => beta A z.1 z.2.1 z.2.2)).sum ≤ 0 := by
    rw [hf]
    have hle := List.sum_le_sum (l := s)
      (f := fun z => beta A z.1 z.2.1 z.2.2) (g := fun _ => (0 : ℤ)) (by
        intro z hz
        obtain ⟨hK, hx, hy⟩ := hs.2.1 z hz
        obtain ⟨ha, he⟩ := hall _ hK
        have hα := (alpha_cycle hK ha he hx hy).1
        have hpos := (cyclicity_spec hK ha).1
        unfold beta
        omega)
    simpa using hle
  have hid := skeleton_bound_identity hs
  have e : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) =
      (s.map (fun z => (z.1.card : ℤ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [← e, ← hsum] at hid
  have h35 : (35 : ℤ) ≤ (∑ q ∈ skelGenerators A s, q : ℕ) +
      max (frobenius (skelGenerators A s)) 0 := by
    have hlargeZ : (35 : ℤ) ≤ skelBound A s := by exact_mod_cast hlarge
    linarith
  have h57 : skelGenerators A s = {5,7} := by
    set G := skelGenerators A s
    have hfilter : G = ({3,4,5,7} : Finset ℕ).filter (· ∈ G) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hq => ⟨hsub q hq, hq⟩, fun hq => hq.2⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := frobenius_table
    have s3 := frobenius_singleton (d := 3) (by norm_num)
    have s4 := frobenius_singleton (d := 4) (by norm_num)
    have s5 := frobenius_singleton (d := 5) (by norm_num)
    have s7 := frobenius_singleton (d := 7) (by norm_num)
    by_cases h3 : 3 ∈ G <;> by_cases h4 : 4 ∈ G <;> by_cases h5 : 5 ∈ G <;>
      by_cases h7 : 7 ∈ G
    all_goals first
      | (exfalso; obtain ⟨q, hq⟩ := hne; rcases hsub q hq with rfl | rfl | rfl | rfl <;>
          contradiction)
      | (have heq := hfilter
         simp only [Finset.filter_insert, Finset.filter_singleton, h3, h4, h5, h7,
           if_true, if_false, Finset.insert_empty] at heq
         first
           | exact heq
           | (rw [heq] at h35
              norm_num at h35
              omega))
  refine ⟨h57, ?_⟩
  rw [h57] at hsum
  simpa using hsum.symm

private theorem e19_bridge_alpha {A : Matrix (Fin 19) (Fin 19) Bool}
    {Ka Kb : Finset (Fin 19)} {u v y x : Fin 19}
    (ma : Ka ∈ components A) (mb : Kb ∈ components A)
    (ha : Active A Ka) (hb : Active A Kb)
    (ea : Ka.card = cyclicity A Ka) (eb : Kb.card = cyclicity A Kb)
    (hc : (Ka.card = 5 ∧ Kb.card = 7) ∨ (Ka.card = 7 ∧ Kb.card = 5))
    (hu : u ∈ Ka) (hv : v ∈ Kb) (hy : y ∈ Ka) (hx : x ∈ Kb)
    (he : A y x = true) (hfalse : boolPow A 34 u v = false) :
    alpha A Ka u y = Ka.card - 1 ∧ alpha A Kb x v = Kb.card - 1 := by
  have hα := (alpha_cycle ma ha ea hu hy).1
  have hβ := (alpha_cycle mb hb eb hx hv).1
  have hcard : Ka.card + Kb.card = 12 := by rcases hc with h | h <;> omega
  have hposA : 1 ≤ Ka.card := by rcases hc with h | h <;> omega
  have hposB : 1 ≤ Kb.card := by rcases hc with h | h <;> omega
  suffices hsum : 10 ≤ alpha A Ka u y + alpha A Kb x v by omega
  by_contra hsum
  have hlt : alpha A Ka u y + alpha A Kb x v ≤ 9 := by omega
  let s : List (Segment 19) := [(Ka,(u,y)), (Kb,(x,v))]
  have hm : ∀ z ∈ s, z.1 ∈ components A ∧ z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1 := by
    intro z hz
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨ma, hu, hy⟩
    · exact ⟨mb, hx, hv⟩
  have hG : skelGenerators A s = {5,7} := by
    rcases hc with ⟨ca, cb⟩ | ⟨ca, cb⟩ <;>
      simp [s, skelGenerators, ha, hb, ← ea, ← eb, ca, cb, Finset.pair_comm]
  have hbase : s.length - 1 + skelBase A s =
      1 + alpha A Ka u y + alpha A Kb x v := by
    simp [s, skelBase, ha, hb]
    omega
  have hr : 34 - (1 + alpha A Ka u y + alpha A Kb x v) ∈ Generated (skelGenerators A s) := by
    rw [hG]
    apply (frobenius_spec (by simp : ({5,7} : Finset ℕ).Nonempty)
      (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)).1
    · rw [show ({5,7} : Finset ℕ).gcd id = 1 by decide]
      exact one_dvd _
    · have hF := frobenius_table.2.2.2.2.2.1
      omega
  have hreal := gen_realizes s u v hm (by rfl) (by rfl) _ hr
  rw [hbase, Nat.add_sub_of_le (by omega)] at hreal
  have hw := (walk_univ 34).mp (realizes_walk s u v 34
    (by simpa [s] using he) hreal)
  rw [hfalse] at hw
  exact Bool.false_ne_true hw

private theorem e19_alpha_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} (hK : K ∈ components A) (ha : Active A K)
    (he : K.card = cyclicity A K) :
    (∀ u ∈ K, ∀ y ∈ K, ∀ z ∈ K, alpha A K u y = alpha A K u z → y = z) ∧
    (∀ v ∈ K, ∀ x ∈ K, ∀ z ∈ K, alpha A K x v = alpha A K z v → x = z) := by
  obtain ⟨c, hc⟩ := cyclic_classes hK ha
  have hw : ∀ x ∈ K, ∀ y ∈ K,
      Nat.ModEq (cyclicity A K) (c x + alpha A K x y) (c y) := by
    intro x hx y hy
    have h := (alpha_spec hK ha hx hy).1 0
    simp only [mul_zero, add_zero] at h
    exact walk_class_residue hc h
  constructor
  · intro u hu y hy z hz heq
    apply classes_singleton hc he y hy z hz
    apply class_eq_of_modEq (hc.1 y hy) (hc.1 z hz)
    have h1 := hw u hu y hy
    have h2 := hw u hu z hz
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro v hv x hx z hz heq
    apply classes_singleton hc he x hx z hz
    apply class_eq_of_modEq (hc.1 x hx) (hc.1 z hz)
    have h1 := hw x hx v hv
    have h2 := hw z hz v hv
    rw [heq] at h1
    exact Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm)

private theorem e19_short_via {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} {u w v : Fin n}
    (hK : K ∈ components A) (hw : w ∈ K)
    (hu : ∃ t, WalkIn A Finset.univ u w t)
    (hv : ∃ t, WalkIn A Finset.univ w v t) :
    ∃ a b, a + b + 2 ≤ n + K.card ∧
      WalkIn A Finset.univ u w a ∧ WalkIn A Finset.univ w v b := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter (fun z => ∃ t, WalkIn A Finset.univ z w t)
  let R : Finset (Fin n) := Finset.univ.filter (fun z => ∃ t, WalkIn A Finset.univ w z t)
  obtain ⟨t, f, hf0, hft, hfmem, hfA⟩ := hu
  have hL : WalkIn A L u w t := by
    refine ⟨f, hf0, hft, ?_, hfA⟩
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, t - i, ?_⟩
    have h := walk_sub hfmem hfA hi le_rfl
    rwa [hft] at h
  obtain ⟨r, g, hg0, hgr, hgmem, hgA⟩ := hv
  have hR : WalkIn A R w v r := by
    refine ⟨g, hg0, hgr, ?_, hgA⟩
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, i - 0, ?_⟩
    have h := walk_sub hgmem hgA (Nat.zero_le i) hi
    rwa [hg0] at h
  obtain ⟨a, ha, hwa⟩ := walk_short t u w hL
  obtain ⟨b, hb, hwb⟩ := walk_short r w v hR
  have hint : L ∩ R ⊆ K := by
    intro z hz
    obtain ⟨hzL, hzR⟩ := Finset.mem_inter.mp hz
    exact comp_closed hK hw (Finset.mem_filter.mp hzR).2 (Finset.mem_filter.mp hzL).2
  have hci := Finset.card_le_card hint
  have hcu : (L ∪ R).card ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ (L ∪ R))
    simpa using h
  have hsum := Finset.card_union_add_card_inter L R
  exact ⟨a, b, by omega, walk_mono (Finset.subset_univ _) hwa,
    walk_mono (Finset.subset_univ _) hwb⟩

private theorem e19_detour_fills {A : Matrix (Fin 19) (Fin 19) Bool}
    {Ka Kb K : Finset (Fin 19)} {u w v : Fin 19}
    (hall : ∀ L ∈ components A, Active A L ∧ L.card = cyclicity A L)
    (ma : Ka ∈ components A) (mb : Kb ∈ components A) (mK : K ∈ components A)
    (hc : (Ka.card = 5 ∧ Kb.card = 7) ∨ (Ka.card = 7 ∧ Kb.card = 5))
    (hq : K.card = 3 ∨ K.card = 4)
    (hu : u ∈ Ka) (hw : w ∈ K) (hv : v ∈ Kb)
    (huw : ∃ t, WalkIn A Finset.univ u w t)
    (hwv : ∃ t, WalkIn A Finset.univ w v t) :
    boolPow A 34 u v = true := by
  classical
  obtain ⟨a, b, hab, hwa, hwb⟩ := e19_short_via mK hw huw hwv
  have hab21 : a + b ≤ 21 := by rcases hq with hq | hq <;> omega
  have hloop : ∀ L ∈ components A, ∀ z ∈ L, ∀ q,
      WalkIn A Finset.univ z z (L.card * q) := by
    intro L hL z hz q
    obtain ⟨hact, heq⟩ := hall L hL
    obtain ⟨p, hp⟩ := ((alpha_cycle hL hact heq hz hz).2 0).mp (walk_refl hz)
    have hzero : alpha A L z z = 0 := by omega
    have h := (alpha_spec hL hact hz hz).1 q
    rw [hzero, zero_add, ← heq] at h
    exact walk_mono (Finset.subset_univ _) h
  let S : Finset ℕ := {Ka.card, K.card, Kb.card}
  have hS : S = {3,5,7} ∨ S = {4,5,7} := by
    rcases hq with hq | hq
    · left
      ext q
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [S, hq, ha, hb, or_comm, or_left_comm, or_assoc]
    · right
      ext q
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [S, hq, ha, hb, or_comm, or_left_comm, or_assoc]
  have hF : frobenius S ≤ 6 := by
    rcases hS with he | he
    · rw [he]; have h := frobenius_table.2.2.2.2.2.2.2.2.1; omega
    · rw [he]; exact frobenius_table.2.2.2.2.2.2.2.2.2.1
  have hne : S.Nonempty := by rcases hS with he | he <;> rw [he] <;> simp
  have hpos : ∀ q ∈ S, 0 < q := by
    intro q hqS
    rcases hS with he | he <;> rw [he] at hqS <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS <;> omega
  have hg : S.gcd id = 1 := by rcases hS with he | he <;> rw [he] <;> decide
  have hgen : 34 - (a + b) ∈ Generated S :=
    (frobenius_spec hne hpos).1 _ (by rw [hg]; exact one_dvd _)
      (by omega)
  obtain ⟨pa, r1, hr1, er1⟩ := gen_insert (d := Ka.card) (G := {K.card, Kb.card}) hgen
  obtain ⟨pq, r2, hr2, er2⟩ := gen_insert (d := K.card) (G := {Kb.card}) hr1
  obtain ⟨pb, r3, hr3, er3⟩ := gen_insert (d := Kb.card) (G := ∅) hr2
  have hr0 := gen_empty hr3
  have hwalk := walk_append
    (walk_append (walk_append (walk_append (hloop Ka ma u hu pa) hwa)
      (hloop K mK w hw pq)) hwb) (hloop Kb mb v hv pb)
  apply (walk_univ 34).mp
  convert hwalk using 1 <;> omega

theorem extremal19_necessity {A : Matrix (Fin 19) (Fin 19) Bool}
    (h : numPowers A = 454) : Extremal19 A := by
  classical
  obtain ⟨hp, hcp⟩ := maximizing_period (A := A) (Or.inl rfl) (by simpa using h)
  have hi : index A = 35 := by
    have he := (orbit_spec A).2.2.2.2.1
    omega
  obtain ⟨K3, K4, K5, K7, hcomp, c3, c4, c5, c7, hall⟩ :=
    e19_cycle_components hcp
  obtain ⟨u, v, s, hfalse, hs, hr, hlarge⟩ :=
    e19_critical_walk hp hcp hi (fun K hK => (hall K hK).1)
  have hvals : ∀ K ∈ components A,
      K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 7 := by
    intro K hK
    rw [hcomp] at hK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl <;> omega
  have hinj : ∀ K ∈ components A, ∀ L ∈ components A, K.card = L.card → K = L := by
    intro K hK L hL he
    rw [hcomp] at hK hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK hL
    rcases hK with rfl | rfl | rfl | rfl <;>
      rcases hL with rfl | rfl | rfl | rfl <;> first | rfl | omega
  obtain ⟨h57, hsize⟩ := e19_skeleton_generators hall hvals hinj hs hlarge
  have hq : ∀ z ∈ s, z.1.card = 5 ∨ z.1.card = 7 := by
    intro z hz
    have hm := mem_skelGenerators.mpr ⟨z, hz, (hall _ (hs.2.1 z hz).1).1, rfl⟩
    rw [h57, ← (hall _ (hs.2.1 z hz).1).2] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  obtain ⟨za, zb, rfl⟩ : ∃ za zb : Segment 19, s = [za, zb] := by
    rcases s with _ | ⟨za, s⟩
    · exact False.elim (hs.1 rfl)
    rcases s with _ | ⟨zb, s⟩
    · have ha := hq za (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
      omega
    rcases s with _ | ⟨zc, s⟩
    · exact ⟨za, zb, rfl⟩
    · have ha := hq za (by simp)
      have hb := hq zb (by simp)
      have hc := hq zc (by simp)
      simp only [List.map_cons, List.sum_cons] at hsize
      omega
  have ma := hs.2.1 za (by simp)
  have mb := hs.2.1 zb (by simp)
  have m5 : K5 ∈ components A := by rw [hcomp]; simp
  have m7 : K7 ∈ components A := by rw [hcomp]; simp
  have hab : ((za.1 = K5 ∧ zb.1 = K7) ∨ (za.1 = K7 ∧ zb.1 = K5)) := by
    have ha := hq za (by simp)
    have hb := hq zb (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsize
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · omega
    · exact Or.inl ⟨hinj _ ma.1 _ m5 (by omega), hinj _ mb.1 _ m7 (by omega)⟩
    · exact Or.inr ⟨hinj _ ma.1 _ m7 (by omega), hinj _ mb.1 _ m5 (by omega)⟩
    · omega
  have hedge : A za.2.2 zb.2.1 = true := by
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hs.2.2.2
  have hdistinct : za.1 ≠ zb.1 := by
    intro he
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have heq : K5.card = K7.card := congrArg Finset.card (ha.symm.trans (he.trans hb))
      omega
    · have heq : K7.card = K5.card := congrArg Finset.card (ha.symm.trans (he.trans hb))
      omega
  have hforward : ∀ x ∈ za.1, ∀ y ∈ zb.1, ∃ t, WalkIn A Finset.univ x y t := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := comp_reach ma.1 hx ma.2.2
    obtain ⟨b, hb⟩ := comp_reach mb.1 mb.2.1 hy
    exact ⟨a + 1 + b, walk_append (walk_append ha (wl_one hedge)) hb⟩
  have hreverse : ∀ y ∈ zb.1, ∀ x ∈ za.1, A y x = false := by
    intro y hy x hx
    rw [← Bool.not_eq_true]
    intro hyx
    have hxB := comp_closed mb.1 hy ⟨1, wl_one hyx⟩ (hforward x hx y hy)
    exact Finset.disjoint_left.mp
      ((components_partition (A := A)).2.1 _ ma.1 _ mb.1 hdistinct) hx hxB
  have hu : u ∈ za.1 := by
    have he := hr.1
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at he
    rw [← he]
    exact ma.2.1
  have hv : v ∈ zb.1 := by
    have he := hr.2.1
    simp only [List.getLast?_cons_cons, List.getLast?_singleton,
      Option.map_some, Option.some.injEq] at he
    rw [← he]
    exact mb.2.2
  have hcards : (za.1.card = 5 ∧ zb.1.card = 7) ∨
      (za.1.card = 7 ∧ zb.1.card = 5) := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨by rw [ha, c5], by rw [hb, c7]⟩
    · exact Or.inr ⟨by rw [ha, c7], by rw [hb, c5]⟩
  have hc : ∀ K ∈ components A, IsCycle A K := fun K hK =>
    zero_defect_cycle hK (hall K hK).1 (hall K hK).2
  refine ⟨K3, K4, K5, K7, hcomp, c3, c4, c5, c7,
    hc K3 (by rw [hcomp]; simp), hc K4 (by rw [hcomp]; simp),
    hc K5 (by rw [hcomp]; simp), hc K7 (by rw [hcomp]; simp), ?_⟩
  refine ⟨za.1, zb.1, hab, ⟨za.2.2, ma.2.2, zb.2.1, mb.2.1, hedge, ?_⟩,
    hreverse, ?_⟩
  · intro y hy x hx he
    have h0 := e19_bridge_alpha ma.1 mb.1 (hall _ ma.1).1 (hall _ mb.1).1
      (hall _ ma.1).2 (hall _ mb.1).2 hcards hu hv ma.2.2 mb.2.1 hedge hfalse
    have h1 := e19_bridge_alpha ma.1 mb.1 (hall _ ma.1).1 (hall _ mb.1).1
      (hall _ ma.1).2 (hall _ mb.1).2 hcards hu hv hy hx he hfalse
    exact ⟨(e19_alpha_injective ma.1 (hall _ ma.1).1 (hall _ ma.1).2).1
      u hu y hy za.2.2 ma.2.2 (h1.1.trans h0.1.symm),
      (e19_alpha_injective mb.1 (hall _ mb.1).1 (hall _ mb.1).2).2
      v hv x hx zb.2.1 mb.2.1 (h1.2.trans h0.2.symm)⟩
  · rintro ⟨y, hy, w, hw, x, hx, ⟨t, ht⟩, ⟨r, hwr⟩⟩
    obtain ⟨a, ha⟩ := comp_reach ma.1 hu hy
    obtain ⟨b, hb⟩ := comp_reach mb.1 hx hv
    have huw : ∃ t, WalkIn A Finset.univ u w t := ⟨a + t, walk_append ha ht⟩
    have hwv : ∃ t, WalkIn A Finset.univ w v t := ⟨r + b, walk_append hwr hb⟩
    have hyes : boolPow A 34 u v = true := by
      rcases Finset.mem_union.mp hw with hw | hw
      · exact e19_detour_fills hall ma.1 mb.1 (by rw [hcomp]; simp)
          hcards (Or.inl c3) hu hw hv huw hwv
      · exact e19_detour_fills hall ma.1 mb.1 (by rw [hcomp]; simp)
          hcards (Or.inr c4) hu hw hv huw hwv
    rw [hfalse] at hyes
    exact Bool.false_ne_true hyes
private theorem cyc_surj {n : ℕ} {K : Finset (Fin n)} {f : Fin K.card → Fin n}
    (hinj : Function.Injective f) (hfK : ∀ i, f i ∈ K) (z : Fin n) (hz : z ∈ K) :
    ∃ a, f a = z := by
  have himg : Finset.univ.image f = K := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx; exact hfK a)
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
  rw [← himg] at hz
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hz
  exact ⟨a, ha⟩
private theorem cyc_walk {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    {f : Fin K.card → Fin n} (hinj : Function.Injective f) (hfK : ∀ i, f i ∈ K)
    (hA : ∀ i j, A (f i) (f j) = true ↔ (j : ℕ) = ((i : ℕ) + 1) % K.card) :
    ∀ t (i j : Fin K.card), WalkIn A K (f i) (f j) t ↔ ((i : ℕ) + t) % K.card = j := by
  intro t
  induction t with
  | zero =>
    intro i j
    rw [walk_zero_iff, add_zero, Nat.mod_eq_of_lt i.isLt]
    constructor
    · rintro ⟨-, h⟩; exact congrArg Fin.val (hinj h)
    · intro h; exact ⟨hfK i, by rw [Fin.ext h]⟩
  | succ t ih =>
    intro i j
    rw [walk_succ_iff]
    constructor
    · rintro ⟨z, hz, hzj, -⟩
      obtain ⟨a, rfl⟩ := cyc_surj hinj hfK z (walk_right_mem hz)
      have h1 := (ih i a).mp hz
      have h2 := (hA a j).mp hzj
      rw [h2, ← h1, Nat.mod_add_mod, add_assoc]
    · intro h
      have hk : 0 < K.card := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      refine ⟨f ⟨((i : ℕ) + t) % K.card, Nat.mod_lt _ hk⟩, (ih i _).mpr rfl, (hA _ _).mpr ?_,
        hfK j⟩
      show (j : ℕ) = (((i : ℕ) + t) % K.card + 1) % K.card
      rw [← h, Nat.mod_add_mod, add_assoc]
private theorem cyc_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {K : Finset (Fin n)}
    (hK : K ∈ components A) (hc : IsCycle A K) {x : Fin n} (hx : x ∈ K) (s : ℕ) :
    boolPow A s x x = decide (K.card ∣ s) := by
  obtain ⟨f, hinj, hfK, hA⟩ := hc
  obtain ⟨a, rfl⟩ := cyc_surj hinj hfK x hx
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← walk_univ, component_convex hK hx hx,
    cyc_walk hinj hfK hA]
  have ha := a.isLt
  constructor
  · intro h
    have h2 : Nat.ModEq K.card ((a : ℕ) + s) ((a : ℕ) + 0) := by
      unfold Nat.ModEq
      rw [h, add_zero, Nat.mod_eq_of_lt ha]
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h2)
  · rintro ⟨m, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
private theorem succ_idx {k i a : ℕ} (hi : i < k) :
    ((i + 1) % k + a) % k = i ↔ k ∣ a + 1 := by
  rw [Nat.mod_add_mod]
  constructor
  · intro h
    have h2 : Nat.ModEq k (i + (a + 1)) (i + 0) := by
      unfold Nat.ModEq
      rw [add_zero, Nat.mod_eq_of_lt hi, show i + (a + 1) = i + 1 + a by omega]
      exact h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' i h2)
  · rintro ⟨m, hm⟩
    rw [show i + 1 + a = i + k * m by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
private theorem pred_idx {k i b : ℕ} (hi : i < k) :
    (i + b) % k = (i + k - 1) % k ↔ k ∣ b + 1 := by
  rw [show i + k - 1 = i + (k - 1) by omega]
  constructor
  · intro h
    have h2 : Nat.ModEq k (b + 1) (k - 1 + 1) :=
      Nat.ModEq.add_right 1 (Nat.ModEq.add_left_cancel' i h)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h2
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  · intro h
    have h2 : Nat.ModEq k (b + 1) (k - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
    exact Nat.ModEq.add_left i (Nat.ModEq.add_right_cancel' 1 h2)
private theorem bridge_walk {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {Ka Kb : Finset (Fin n)}
    (hKa : Ka ∈ components A) (hKb : Kb ∈ components A) {y0 x0 : Fin n}
    (hy0 : y0 ∈ Ka) (hx0 : x0 ∈ Kb)
    (huniq : ∀ y' ∈ Ka, ∀ x' ∈ Kb, A y' x' = true → y' = y0 ∧ x' = x0)
    (hdet : ∀ y ∈ Ka, ∀ w, w ∉ Ka → w ∉ Kb → ∀ x ∈ Kb,
      (∃ t, WalkIn A Finset.univ y w t) → (∃ t, WalkIn A Finset.univ w x t) → False)
    {u v : Fin n} (hu : u ∈ Ka) (hv : v ∈ Kb) (hvA : v ∉ Ka) {t : ℕ}
    (hw : WalkIn A Finset.univ u v t) :
    ∃ a b, t = a + 1 + b ∧ WalkIn A Ka u y0 a ∧ WalkIn A Kb x0 v b := by
  obtain ⟨g, g0, g1, -, gA⟩ := hw
  have hU : ∀ i ≤ t, g i ∈ (Finset.univ : Finset (Fin n)) := fun _ _ => Finset.mem_univ _
  have hex : ∃ j, g j ∉ Ka := ⟨t, by rw [g1]; exact hvA⟩
  have hjK : g (Nat.find hex) ∉ Ka := Nat.find_spec hex
  have hjt : Nat.find hex ≤ t := Nat.find_min' hex (by rw [g1]; exact hvA)
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, g0] at hjK
    exact hjK hu
  have hprev : g (Nat.find hex - 1) ∈ Ka := by
    by_contra hc
    exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) hc
  have harc : A (g (Nat.find hex - 1)) (g (Nat.find hex)) = true := by
    have := gA (Nat.find hex - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at this
  have hsuf := walk_sub hU gA hjt le_rfl
  rw [g1] at hsuf
  have hjB : g (Nat.find hex) ∈ Kb := by
    by_contra hc
    exact hdet _ hprev _ hjK hc v hv ⟨1, wl_one harc⟩ ⟨_, hsuf⟩
  obtain ⟨e1, e2⟩ := huniq _ hprev _ hjB harc
  have hpre := walk_sub hU gA (Nat.zero_le (Nat.find hex - 1)) (by omega : Nat.find hex - 1 ≤ t)
  rw [g0, e1] at hpre
  rw [e2] at hsuf
  exact ⟨Nat.find hex - 1 - 0, t - Nat.find hex, by omega, (component_convex hKa hu hy0 _).mp hpre,
    (component_convex hKb hx0 hv _).mp hsuf⟩
theorem extremal19_sufficiency {A : Matrix (Fin 19) (Fin 19) Bool}
    (h : Extremal19 A) : numPowers A = 454 := by
  obtain ⟨K3, K4, K5, K7, hcomp, c3, c4, c5, c7, i3, i4, i5, i7, Ka, Kb, hab,
    ⟨y0, hy0, x0, hx0, hyx, huniq⟩, -, hno⟩ := h
  have m3 : K3 ∈ components A := by rw [hcomp]; simp
  have m4 : K4 ∈ components A := by rw [hcomp]; simp
  have m5 : K5 ∈ components A := by rw [hcomp]; simp
  have m7 : K7 ∈ components A := by rw [hcomp]; simp
  have hcover : ∀ z : Fin 19, z ∈ K3 ∨ z ∈ K4 ∨ z ∈ K5 ∨ z ∈ K7 := by
    intro z
    have hU := (components_partition (A := A)).2.2
    rw [hcomp] at hU
    have hz : z ∈ ({K3, K4, K5, K7} : Finset (Finset (Fin 19))).biUnion id := by
      rw [hU]; exact Finset.mem_univ z
    simpa using hz
  have hdisj : ∀ z, z ∈ K5 → z ∉ K7 := by
    intro z h5 h7
    have hne : K5 ≠ K7 := by intro e; rw [e] at c5; omega
    exact Finset.disjoint_left.mp ((components_partition (A := A)).2.1 K5 m5 K7 m7 hne) h5 h7
  obtain ⟨x3, hx3⟩ : K3.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x4, hx4⟩ : K4.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x5, hx5⟩ : K5.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x7, hx7⟩ : K7.Nonempty := Finset.card_pos.mp (by omega)
  have hd : ∀ s, boolPow A s x3 x3 = decide (3 ∣ s) ∧ boolPow A s x4 x4 = decide (4 ∣ s) ∧
      boolPow A s x5 x5 = decide (5 ∣ s) ∧ boolPow A s x7 x7 = decide (7 ∣ s) := fun s =>
    ⟨by rw [cyc_diag m3 i3 hx3, c3], by rw [cyc_diag m4 i4 hx4, c4],
      by rw [cyc_diag m5 i5 hx5, c5], by rw [cyc_diag m7 i7 hx7, c7]⟩
  obtain ⟨mA, mB, cA, cB, kAB, hrest, hdAB⟩ : Ka ∈ components A ∧ Kb ∈ components A ∧
      IsCycle A Ka ∧ IsCycle A Kb ∧
      ((Ka.card = 5 ∧ Kb.card = 7) ∨ (Ka.card = 7 ∧ Kb.card = 5)) ∧
      (∀ w, w ∉ Ka → w ∉ Kb → w ∈ K3 ∪ K4) ∧ (∀ z, z ∈ Kb → z ∉ Ka) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨m5, m7, i5, i7, Or.inl ⟨c5, c7⟩, fun w h1 h2 => ?_,
        fun z hz h' => hdisj z h' hz⟩
      rw [Finset.mem_union]
      rcases hcover w with h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | exact absurd h h1 | exact absurd h h2
    · refine ⟨m7, m5, i7, i5, Or.inr ⟨c7, c5⟩, fun w h1 h2 => ?_,
        fun z hz h' => hdisj z hz h'⟩
      rw [Finset.mem_union]
      rcases hcover w with h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | exact absurd h h1 | exact absurd h h2
  have hub := upper_bound (A := A) (Or.inl rfl)
  obtain ⟨hk, hp, hkp, -, he, -⟩ := orbit_spec A
  have h420 : 420 ∣ period A := by
    have hmod := modEq420_of_diag (hkp (index A) le_rfl) x3 x4 x5 x7 hd
    have := (Nat.modEq_iff_dvd' (by omega)).mp hmod
    simpa using this
  have hper : period A = 420 := by omega
  have hidx : 35 ≤ index A := by
    by_contra hlt
    push_neg at hlt
    have heq : boolPow A 34 = boolPow A 454 := by
      have := hkp 34 (by omega)
      rw [hper] at this
      exact this
    obtain ⟨fa, injA, faK, faA⟩ := cA
    obtain ⟨fb, injB, fbK, fbA⟩ := cB
    obtain ⟨ia, rfl⟩ := cyc_surj injA faK y0 hy0
    obtain ⟨ib, rfl⟩ := cyc_surj injB fbK x0 hx0
    have hkA : 0 < Ka.card := Finset.card_pos.mpr ⟨_, hy0⟩
    have hkB : 0 < Kb.card := Finset.card_pos.mpr ⟨_, hx0⟩
    obtain ⟨ja, hja⟩ : ∃ ja : Fin Ka.card, (ja : ℕ) = ((ia : ℕ) + 1) % Ka.card :=
      ⟨⟨_, Nat.mod_lt _ hkA⟩, rfl⟩
    obtain ⟨jb, hjb⟩ : ∃ jb : Fin Kb.card, (jb : ℕ) = ((ib : ℕ) + Kb.card - 1) % Kb.card :=
      ⟨⟨_, Nat.mod_lt _ hkB⟩, rfl⟩
    have hdet : ∀ y ∈ Ka, ∀ w, w ∉ Ka → w ∉ Kb → ∀ x ∈ Kb,
        (∃ t, WalkIn A Finset.univ y w t) → (∃ t, WalkIn A Finset.univ w x t) → False :=
      fun y hy w h1 h2 x hx r1 r2 => hno ⟨y, hy, w, hrest w h1 h2, x, hx, r1, r2⟩
    have hnot : boolPow A 34 (fa ja) (fb jb) = false := by
      rw [← Bool.not_eq_true, ← walk_univ]
      intro hw
      obtain ⟨a, b, hab, hwa, hwb⟩ :=
        bridge_walk mA mB hy0 hx0 huniq hdet (faK ja) (fbK jb) (hdAB _ (fbK jb)) hw
      have ha := (cyc_walk injA faK faA a ja ia).mp hwa
      rw [hja] at ha
      have h1 := (succ_idx ia.isLt).mp ha
      have hb := (cyc_walk injB fbK fbA b ib jb).mp hwb
      rw [hjb] at hb
      have h2 := (pred_idx ib.isLt).mp hb
      rcases kAB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h2 <;> omega
    have hyes : boolPow A 454 (fa ja) (fb jb) = true := by
      rw [← walk_univ]
      have build : ∀ a b, Ka.card ∣ a + 1 → Kb.card ∣ b + 1 →
          WalkIn A Finset.univ (fa ja) (fb jb) (a + 1 + b) := by
        intro a b ha hb
        have hwa : WalkIn A Ka (fa ja) (fa ia) a := by
          rw [cyc_walk injA faK faA, hja]
          exact (succ_idx ia.isLt).mpr ha
        have hwb : WalkIn A Kb (fb ib) (fb jb) b := by
          rw [cyc_walk injB fbK fbA, hjb]
          exact (pred_idx ib.isLt).mpr hb
        exact walk_append (walk_append (walk_mono (Finset.subset_univ _) hwa) (wl_one hyx))
          (walk_mono (Finset.subset_univ _) hwb)
      rcases kAB with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact build 419 34 (by rw [e1]; norm_num) (by rw [e2]; norm_num)
      · exact build 34 419 (by rw [e1]; norm_num) (by rw [e2]; norm_num)
    have := congrFun (congrFun heq (fa ja)) (fb jb)
    rw [hnot, hyes] at this
    exact Bool.false_ne_true this
  rw [he, hper]
  omega
theorem extremal19_iff (A : Matrix (Fin 19) (Fin 19) Bool) :
    numPowers A = 454 ↔ Extremal19 A :=
  ⟨extremal19_necessity, extremal19_sufficiency⟩

-- PROOF 430-436. Four cycles, no direct 11-to-12 bridge; add 11-to-19,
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
-- PROOF 453-458. D19 plus 11-to-0 and 2-to-12; retain 11-to-12.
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

-- PROOF 486-488. Necessary condition only; no classification at dimension 20.
private theorem critical20_beta_nontrivial {A : Matrix (Fin 20) (Fin 20) Bool}
    {K : Finset (Fin 20)} {x y : Fin 20}
    (hK : K ∈ components A) (hact : Active A K)
    (hd : 2 ≤ cyclicity A K) (hx : x ∈ K) (hy : y ∈ K) :
    beta A K x y ≤ 10 * (K.card : ℤ) := by
  classical
  obtain ⟨c, hc⟩ := cyclic_classes hK hact
  have hdp := (cyclicity_spec hK hact).1
  have hds := (cyclicity_spec hK hact).2.1
  have hs20 : K.card ≤ 20 := by
    have := Finset.card_le_univ K
    simpa using this
  have hdiv : K.card < (Finset.range (cyclicity A K)).card *
      (K.card / cyclicity A K + 1) := by
    rw [Finset.card_range]
    have := Nat.mod_lt K.card hdp
    have := Nat.mod_add_div K.card (cyclicity A K)
    nlinarith
  obtain ⟨i, hi, hsmall⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
    (s := K) (t := Finset.range (cyclicity A K)) (f := c) hdiv
  obtain ⟨m, e, B, hm1, hm2, he, hB, hpow⟩ :=
    primitive_class_block hK hact hc (Finset.mem_range.mp hi)
  have hcard : m = (K.filter (fun z => c z = i)).card := by
    have himg : Finset.univ.image e = K.filter (fun z => c z = i) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact Set.ext_iff.mp he z
    have := congrArg Finset.card himg
    simpa [Finset.card_image_of_injective _ e.injective] using this
  have hm : m ≤ K.card / cyclicity A K := by omega
  let v : Fin m := ⟨0, hm1⟩
  have hv : e v ∈ K := by
    have hmem : e v ∈ Set.range e := ⟨v, rfl⟩
    rw [he] at hmem
    exact hmem.1
  obtain ⟨a0, ha0⟩ := comp_reach hK hx hv
  obtain ⟨b0, hb0⟩ := comp_reach hK hv hy
  obtain ⟨a, ha, haw⟩ := walk_short a0 x (e v) ((component_convex hK hx hv a0).mp ha0)
  obtain ⟨b, hb, hbw⟩ := walk_short b0 (e v) y ((component_convex hK hv hy b0).mp hb0)
  have halpha : alpha A K x y ≤
      a + cyclicity A K * ((m - 1)^2 + 1) + b := by
    apply (alpha_spec hK hact hx hy).2.1
    intro q
    have hw := (hpow v v ((m - 1)^2 + 1 + q)).mp
      (wielandt hm1 hB (by omega) v v)
    have hwalk := walk_append (walk_append haw hw) hbw
    convert hwalk using 1 <;> ring
  have hpowle := Nat.pow_le_pow_left (show m - 1 ≤ K.card / cyclicity A K - 1 by omega) 2
  have hmul := Nat.mul_le_mul_left (cyclicity A K) (Nat.add_le_add_right hpowle 1)
  have htable : ∀ s d : Fin 21, 2 ≤ d.val → d.val ≤ s.val →
      2 * (s.val - 1) + d.val * ((s.val / d.val - 1)^2 + 1) + 1 ≤ 11 * s.val := by
    decide
  have ht := htable ⟨K.card, by omega⟩ ⟨cyclicity A K, by omega⟩ hd hds
  dsimp only at ht
  have halpha2 : alpha A K x y + 1 ≤ 11 * K.card := by omega
  unfold beta
  omega

private theorem critical_beta_one {n C : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    {K : Finset (Fin n)} {x y : Fin n}
    (hK : K ∈ components A) (hact : Active A K) (hd : cyclicity A K = 1)
    (hx : x ∈ K) (hy : y ∈ K)
    (hnum : (K.card - 1)^2 + 2 ≤ (C + 1) * K.card) :
    beta A K x y ≤ (C : ℤ) * K.card := by
  have hds := (cyclicity_spec hK hact).2.1
  have halpha : alpha A K x y ≤ (K.card - 1)^2 + 1 := by
    by_cases heq : K.card = cyclicity A K
    · have := (alpha_cycle hK hact heq hx hy).1
      rw [heq, hd] at this
      omega
    · have := alpha_general hK hact (by omega) hx hy
      simpa [hd] using this
  have hnumZ : (alpha A K x y : ℤ) + 1 ≤ ((C : ℤ) + 1) * K.card := by
    exact_mod_cast (show alpha A K x y + 1 ≤ (C + 1) * K.card by omega)
  unfold beta
  linarith

private theorem critical_beta_sum {n C : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (s : List (Segment n))
    (h : ∀ z ∈ s, Active A z.1 → beta A z.1 z.2.1 z.2.2 ≤ (C : ℤ) * z.1.card) :
    ((s.filter (fun z => decide (Active A z.1))).map
      (fun z => beta A z.1 z.2.1 z.2.2)).sum ≤
      (C : ℤ) * (s.map (fun z => (z.1.card : ℤ))).sum := by
  induction s with
  | nil => simp
  | cons z s ih =>
    have ih2 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    by_cases hact : Active A z.1
    · have hz := h z (List.mem_cons_self ..) hact
      simp only [List.filter_cons, hact, decide_true, ite_true, List.map_cons,
        List.sum_cons] at ih2 ⊢
      nlinarith
    · simp only [List.filter_cons, hact, decide_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons] at ih2 ⊢
      have : (0 : ℤ) ≤ (C : ℤ) * z.1.card := by positivity
      nlinarith

private theorem critical20_full_one {A : Matrix (Fin 20) (Fin 20) Bool}
    {K : Finset (Fin 20)} (hK : K ∈ components A) (hs : K.card = 20)
    (hd : cyclicity A K = 1) : cyclePeriod A = 1 := by
  classical
  have hKu : K = Finset.univ := (Finset.card_eq_iff_eq_univ K).mp (by simpa using hs)
  have hdiv : cyclePeriod A ∣ 1 := by
    unfold cyclePeriod
    apply Finset.lcm_dvd
    intro L hL
    obtain ⟨hL, -⟩ := Finset.mem_filter.mp hL
    obtain ⟨z, hz⟩ := (components_partition (A := A)).1 L hL
    have heq : L = K := by
      by_contra hne
      exact Finset.disjoint_left.mp ((components_partition (A := A)).2.1 L hL K hK hne)
        hz (by rw [hKu]; exact Finset.mem_univ z)
    rw [heq, hd]
  exact Nat.dvd_one.mp hdiv

private theorem critical20_small_period {A : Matrix (Fin 20) (Fin 20) Bool}
    (hp : cyclePeriod A ≤ 94) : numPowers A ≤ 453 := by
  classical
  have hcard : ∀ K : Finset (Fin 20), K.card ≤ 20 := fun K => by
    simpa using Finset.card_le_univ K
  have ht18 : ∀ s : Fin 21, 1 ≤ s.val → (s.val - 1)^2 + 2 ≤ 19 * s.val := by decide
  have ht17 : ∀ s : Fin 20, 1 ≤ s.val → (s.val - 1)^2 + 2 ≤ 18 * s.val := by decide
  let C : ℕ := if cyclePeriod A = 1 then 18 else 17
  have hC : C = 17 ∨ C = 18 := by unfold C; split_ifs <;> omega
  have hβ : ∀ K ∈ components A, Active A K → ∀ x ∈ K, ∀ y ∈ K,
      beta A K x y ≤ (C : ℤ) * K.card := by
    intro K hK hact x hx y hy
    have hds := (cyclicity_spec hK hact).2.1
    have hd := (cyclicity_spec hK hact).1
    have hs := hcard K
    by_cases hd1 : cyclicity A K = 1
    · apply critical_beta_one hK hact hd1 hx hy
      by_cases hp1 : cyclePeriod A = 1
      · simpa [C, hp1] using ht18 ⟨K.card, by omega⟩ (by dsimp; omega)
      · have hs19 : K.card < 20 := by
          by_contra hn
          exact hp1 (critical20_full_one hK (by omega) hd1)
        simpa [C, hp1] using ht17 ⟨K.card, hs19⟩ (by dsimp; omega)
    · have := critical20_beta_nontrivial hK hact (by omega) hx hy
      rcases hC with he | he <;> rw [he] <;> norm_num <;> linarith
  have hT : threshold A ≤ 20 + C * 20 := by
    unfold threshold
    apply csSup_le (show ({20} ∪ {b | ∃ s, Skeleton A s ∧
      (skelGenerators A s).Nonempty ∧ b = skelBound A s} : Set ℕ).Nonempty from
      ⟨20, Or.inl rfl⟩)
    rintro b (hb | ⟨s, hs, hS, rfl⟩)
    · rw [Set.mem_singleton_iff] at hb
      omega
    · have hid := skeleton_bound_identity hs
      have hsize := skeleton_size hs
      have hsum : (s.map (fun z => (z.1.card : ℤ))).sum ≤ 20 := by
        have he : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) =
            (s.map (fun z => (z.1.card : ℤ))).sum := by
          rw [Nat.cast_list_sum, List.map_map]
          rfl
        rw [← he]
        exact_mod_cast (show (s.map (fun z => z.1.card)).sum ≤ 20 by omega)
      have hbound : (skelBound A s : ℤ) ≤ 20 + (C : ℤ) * 20 := by
        by_cases h1 : 1 ∈ skelGenerators A s
        · have hb := critical_beta_sum (C := C) s (fun z hz hact => by
            have hm := hs.2.1 z hz
            exact hβ z.1 hm.1 hact _ hm.2.1 _ hm.2.2)
          rw [frobenius_one h1] at hid
          norm_num at hid
          rcases hC with he | he <;> rw [he] at hb ⊢ <;> norm_num at hb ⊢ <;> linarith
        · have hb := critical_beta_sum (C := 10) s (fun z hz hact => by
            have hm := hs.2.1 z hz
            have hd := (cyclicity_spec hm.1 hact).1
            have hne : cyclicity A z.1 ≠ 1 := fun he =>
              h1 (mem_skelGenerators.mpr ⟨z, hz, hact, he⟩)
            exact critical20_beta_nontrivial hm.1 hact (by omega) hm.2.1 hm.2.2)
          have hF : max (frobenius (skelGenerators A s)) 0 ≤ (100 : ℤ) := frob_skel_le hs hS
          norm_num at hb
          rcases hC with he | he <;> rw [he] <;> norm_num <;> linarith
      exact_mod_cast hbound
  have hcount := (structural_count (A := A) (by norm_num)).1
  by_cases hp1 : cyclePeriod A = 1
  · simp [C, hp1] at hT
    omega
  · simp [C, hp1] at hT
    omega

private theorem critical420_skeleton_saturation {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (hn : n ≤ 20) (hp : cyclePeriod A = 420) (hT : n + 16 ≤ threshold A) :
    ∃ s, Skeleton A s ∧ skelGenerators A s = {5,7} ∧
      (s.map (fun z => z.1.card)).sum = n - 7 ∧
      ∀ z ∈ s, Active A z.1 → beta A z.1 z.2.1 z.2.2 = 0 := by
  classical
  obtain ⟨s, hs, hS, hlarge⟩ :
      ∃ s, Skeleton A s ∧ (skelGenerators A s).Nonempty ∧ n + 16 ≤ skelBound A s := by
    by_contra hn
    have hsmall : threshold A ≤ n + 15 := by
      unfold threshold
      apply csSup_le ⟨n, Or.inl rfl⟩
      rintro b (hb | ⟨s, hs, hS, rfl⟩)
      · rw [Set.mem_singleton_iff] at hb
        omega
      · by_contra hb
        exact hn ⟨s, hs, hS, by omega⟩
    omega
  obtain ⟨hall, hex⟩ := profile420_facts (A := A) hn hp
  have hprof : ∀ K ∈ components A, Active A K → (K.card, cyclicity A K) ∈ profile A := by
    intro K hK hact
    unfold profile
    exact List.mem_map.mpr ⟨K, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hK, hact⟩), rfl⟩
  have hβ : ∀ K ∈ components A, Active A K → ∀ x ∈ K, ∀ y ∈ K, beta A K x y ≤ 0 := by
    intro K hK hact x hx y hy
    obtain ⟨h1, -⟩ := hall _ (hprof K hK hact)
    simp only at h1
    unfold beta
    rcases h1 with h1 | ⟨h1, h2⟩
    · have := (alpha_cycle hK hact h1 hx hy).1
      have := (cyclicity_spec hK hact).1
      omega
    · have := alpha_defect_one hK hact h1 (by omega) hx hy
      omega
  have hcyc : ∀ K ∈ components A, Active A K → cyclicity A K = 1 ∨ cyclicity A K = 3 ∨
      cyclicity A K = 4 ∨ cyclicity A K = 5 ∨ cyclicity A K = 7 :=
    fun K hK hact => (hall _ (hprof K hK hact)).2
  have hKq : ∀ q ∈ ({3,4,5,7} : Finset ℕ), ∃ K ∈ components A, Active A K ∧
      cyclicity A K = q := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := hex q hq
    unfold profile at hx
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hK)
    exact ⟨K, hK1, hK2, hxq⟩
  choose! Kq hKq1 hKq2 hKq3 using hKq
  have hid := skeleton_bound_identity hs
  have e : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) =
      (s.map (fun z => (z.1.card : ℤ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [← e] at hid
  have hsize := skeleton_size hs
  set G := skelGenerators A s with hG
  have hβs : ((s.filter (fun z => decide (Active A z.1))).map
      (fun z => beta A z.1 z.2.1 z.2.2)).sum ≤ 0 := by
    have := List.sum_le_sum (l := s.filter (fun z => decide (Active A z.1)))
      (f := fun z => beta A z.1 z.2.1 z.2.2) (g := fun _ => (0 : ℤ)) (by
        intro z hz
        obtain ⟨hzs, hact⟩ := List.mem_filter.mp hz
        have hm := hs.2.1 z hzs
        exact hβ z.1 hm.1 (by simpa using hact) _ hm.2.1 _ hm.2.2)
    simpa using this
  have hGsub : ∀ a ∈ G, a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 7 := by
    intro a ha
    obtain ⟨z, hz, hact, rfl⟩ := mem_skelGenerators.mp ha
    exact hcyc z.1 (hs.2.1 z hz).1 hact
  have hnot : ∀ q ∈ ({3,4,5,7} : Finset ℕ), q ∉ G → Kq q ∉ s.map Prod.fst := by
    intro q hq hqG hin
    obtain ⟨z, hz, hzK⟩ := List.mem_map.mp hin
    apply hqG
    exact mem_skelGenerators.mpr ⟨z, hz, hzK ▸ hKq2 q hq, by rw [hzK]; exact hKq3 q hq⟩
  have hR : ∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) ≤
      ∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card := by
    calc ∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q)
        = ∑ q ∈ ({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G), q := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun q _ => by split_ifs <;> rfl)
      _ ≤ ∑ q ∈ ({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G), (Kq q).card := by
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨hq1, -⟩ := Finset.mem_filter.mp hq
          have := (cyclicity_spec (hKq1 q hq1) (hKq2 q hq1)).2.1
          rw [hKq3 q hq1] at this
          exact this
      _ = ∑ K ∈ (({3,4,5,7} : Finset ℕ).filter (fun q => q ∉ G)).image Kq, K.card := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          have h1 := hKq3 a (Finset.mem_filter.mp ha).1
          have h2 := hKq3 b (Finset.mem_filter.mp hb).1
          rw [← h1, ← h2, hab]
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro K hK
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hK
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hKq1 q hq1, hnot q hq1 hq2⟩
  have hsizeZ : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) +
      ((∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card : ℕ) : ℤ) = n := by
    exact_mod_cast hsize
  have hRZ : ((∑ q ∈ ({3,4,5,7} : Finset ℕ), (if q ∈ G then 0 else q) : ℕ) : ℤ) ≤
      ((∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card : ℕ) : ℤ) := by
    exact_mod_cast hR
  have hlargeZ : (n : ℤ) + 16 ≤ skelBound A s := by exact_mod_cast hlarge
  have hFlarge : 16 + ((∑ q ∈ ({3,4,5,7} : Finset ℕ),
      (if q ∈ G then 0 else q) : ℕ) : ℤ) ≤ max (frobenius G) 0 := by
    change (skelBound A s : ℤ) = _ + _ + max (frobenius G) 0 at hid
    linarith
  have h57 : G = {5,7} := by
    have h1 : 1 ∉ G := by
      intro h1
      rw [frobenius_one h1] at hFlarge
      have : (0 : ℤ) ≤ ((∑ q ∈ ({3,4,5,7} : Finset ℕ),
          (if q ∈ G then 0 else q) : ℕ) : ℤ) := by positivity
      norm_num at hFlarge
      omega
    have hsub : ∀ a ∈ G, a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 7 := by
      intro a ha
      rcases hGsub a ha with rfl | he | he | he | he
      · exact False.elim (h1 ha)
      all_goals omega
    have hfilter : G = ({3,4,5,7} : Finset ℕ).filter (· ∈ G) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ha => ⟨hsub a ha, ha⟩, fun ha => ha.2⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := frobenius_table
    have s3 := frobenius_singleton (d := 3) (by norm_num)
    have s4 := frobenius_singleton (d := 4) (by norm_num)
    have s5 := frobenius_singleton (d := 5) (by norm_num)
    have s7 := frobenius_singleton (d := 7) (by norm_num)
    by_cases h3 : 3 ∈ G <;> by_cases h4 : 4 ∈ G <;> by_cases h5 : 5 ∈ G <;>
      by_cases h7 : 7 ∈ G
    all_goals first
      | (exfalso; obtain ⟨a, ha⟩ := hS; rcases hsub a ha with rfl | rfl | rfl | rfl <;>
          contradiction)
      | (have heq := hfilter
         simp only [Finset.filter_insert, Finset.filter_singleton, h3, h4, h5, h7,
           if_true, if_false, Finset.insert_empty] at heq
         first
           | exact heq
           | (rw [heq] at hFlarge
              norm_num at hFlarge
              omega))
  have hF : max (frobenius G) 0 ≤ 23 := by
    rw [h57]
    have := frobenius_table.2.2.2.2.2.1
    omega
  have hR7 : 7 ≤ ∑ K ∈ (components A).filter (fun K => K ∉ s.map Prod.fst), K.card := by
    simpa [h57] using hR
  have hcard7 : (s.map (fun z => z.1.card)).sum + 7 = n := by
    have hcardle : (s.map (fun z => z.1.card)).sum + 7 ≤ n := by omega
    have hcardge : (n : ℤ) ≤ (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) + 7 := by linarith
    omega
  have hcardZ : (Nat.cast (s.map (fun z => z.1.card)).sum : ℤ) + 7 = n := by
    exact_mod_cast hcard7
  have hsum : ((s.filter (fun z => decide (Active A z.1))).map
      (fun z => beta A z.1 z.2.1 z.2.2)).sum = 0 := by
    linarith
  refine ⟨s, hs, h57, by omega, ?_⟩
  have hzero : ∀ L : List ℤ, (∀ a ∈ L, a ≤ 0) → L.sum = 0 → ∀ a ∈ L, a = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro hnonpos hsum a ha
      have hb := hnonpos b (by simp)
      have htail : ∀ c ∈ L, c ≤ 0 := fun c hc => hnonpos c (by simp [hc])
      have hle : L.sum ≤ 0 := by
        have := List.sum_le_sum (l := L) (f := id) (g := fun _ => (0 : ℤ)) htail
        simpa using this
      simp only [List.sum_cons] at hsum
      have hb0 : b = 0 := by omega
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb0
      · exact ih htail (by omega) a ha
  intro z hz hact
  apply hzero _ ?_ hsum
  · exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simpa using hact⟩, rfl⟩
  · intro b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hws, hwact⟩ := List.mem_filter.mp hw
    have hm := hs.2.1 w hws
    exact hβ w.1 hm.1 (by simpa using hwact) _ hm.2.1 _ hm.2.2

theorem critical_skeleton20 {A : Matrix (Fin 20) (Fin 20) Bool}
    (h : numPowers A = 455) :
    ∃ s, Skeleton A s ∧ skelGenerators A s = {5,7} ∧
      (s.map (fun z => z.1.card)).sum = 13 ∧
      ∀ z ∈ s, Active A z.1 → beta A z.1 z.2.1 z.2.2 = 0 := by
  have hp : cyclePeriod A = 420 := by
    by_contra hne
    by_cases hsmall : cyclePeriod A ≤ 94
    · have := critical20_small_period (A := A) hsmall
      omega
    · have := other_period_count (A := A) (Or.inl ⟨rfl, by omega, hne⟩)
      omega
  have hc := (structural_count (A := A) (by norm_num)).1
  have hT : 20 + 16 ≤ threshold A := by omega
  simpa using critical420_skeleton_saturation (A := A) (by norm_num) hp hT

end Plan

theorem num_powers_le_454_of_dim_19_dev (A : Matrix (Fin 19) (Fin 19) Bool) : numPowers A ≤ 454 :=
  Plan.upper_bound (Or.inl rfl)

theorem num_powers_d19_eq_454_dev : numPowers D19 = 454 :=
  le_antisymm (Plan.periodic_count (T := 35) (q := 420) (by norm_num) (by norm_num)
    Plan.periodFrom19) (Plan.count_of_injective Plan.witness_injective19)

theorem num_powers_le_455_of_dim_20_dev (A : Matrix (Fin 20) (Fin 20) Bool) : numPowers A ≤ 455 :=
  Plan.upper_bound (Or.inr rfl)

theorem num_powers_d20_eq_455_dev : numPowers D20 = 455 :=
  le_antisymm (Plan.periodic_count (T := 36) (q := 420) (by norm_num) (by norm_num)
    Plan.periodFrom20) (Plan.count_of_injective Plan.witness_injective20)

end DetermineA217990CorrectionDimension
