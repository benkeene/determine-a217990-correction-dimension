# Proof

**Proof of record.** The informal proof of record below is the Opus proof from the conductor prove run
`2026-12-01_prove-claim-0005` for claim_0005.

**Result proved.** For OR–AND Boolean matrices, with
a(n) = max over A in {0,1}^{n×n} of |{A^t : t ≥ 1}|,

> a(19) = 454 and a(20) = 455.

The informal argument is by hand. Its two external bounds are (W) and (S).

* **(W) Wielandt's theorem.** If B is a primitive m×m Boolean matrix (its digraph is strongly connected and
  the gcd of its cycle lengths is 1), then B^q = J (the all-ones matrix) for every q ≥ (m−1)²+1.
  (H. Wielandt, Math. Z. 52 (1950); proofs in Dulmage–Mendelsohn, Illinois J. Math. 8 (1964), and in
  Brualdi–Ryser, *Combinatorial Matrix Theory*, §3.5.)
* **(S) The general index bound.** The index of every n×n Boolean matrix is at most (n−1)²+1
  (stated for all Boolean matrices as Theorem 1, p. 1331, of P. Zajac and M. Jókay, “Computing Indexes and Periods of All Boolean Matrices Up to Dimension n = 8”, *Computing and Informatics* 31 (2012), 1329–1344, which cites Š. Schwarz, “Sums of powers of binary relations” (1974); the older attributions to Schwarz (1970) and Heap–Lynn (1966) have not been checked at theorem level). The discovery packet's CONTEXT.md
  uses this bound together with the period bound to get its a(20) ≤ 781 = 362 + 420 − 1.
* **Internal arguments.** The elementary graph and periodicity facts are proved below where they are used.

*Relation to the computational evidence.* This proof does not depend on the experiment
`2026-12-01_c0005-determine-a217990-20-with-a-correction-at`, and no step below relies on its PASS. That
experiment's verifier checks the two explicit witnesses and some finite arithmetic tables. It states that it does
not check the structural argument. The following history is the informal packet's account. The experiment files, audit transcript, discovery context and evidence summary named here are external to this repository. The local Lean checks are recorded in §8 of `CORRESPONDENCE.md`.
1. The earlier methodology audit (transcript `20261201T075649_methodology_auditor_claim_0005_audit-1.md`) was
   recorded as INCOMPLETE for one reason: the experiment README was missing from its packet. On manual review it
   accepted the written argument in the experiment's PLAN.md. It did not leave a proof obligation open. The README
   has since been supplied, and the round-1 reviewer and the round-2 adversary checked that its hash matches the
   manifest.
2. The executable's scope is limited to witnesses and finite arithmetic, as stated above.
3. That audit did not review this PROOF.md. This is a separate hand proof, and it was reviewed separately in the
   adversary and reviewer rounds of this prove loop.
4. *A producer defect, since repaired (history).* During this prove loop the reviews found two defects in the
   `conductor()` helper of the experiment's producer `compute_c0005.py`. (a) It returned "largest missing multiple
   of g, plus g", where CERTIFICATE_FORMAT.md specifies the *least* threshold, "plus 1". So S = {4, 6} gave 4
   instead of 3, and the producer's own self-check repeated the formula. (b) It searched only up to a fixed limit
   of 300. So S = {800, 1200} (g = 400) gave the threshold 0, although 400 ∉ ⟨S⟩. The experiment's owner has since
   patched both, as recorded in the experiment's `PRODUCER_PATCH.md`. The helper now returns the least threshold.
   It searches up to at least max(300, min(S)·max(S)/g), and it raises any smaller explicitly supplied limit to
   that bound. The self-check uses the same convention and bound. `test_conductor_regression.py` has seven cases,
   among them {4, 6} ↦ (2, 3), {800, 1200} ↦ (400, 401), and an undersized explicit limit. The bound is enough by
   Lemma 4 applied to S/g: every missing multiple of g is < g·(min(S)/g)(max(S)/g) = min(S)·max(S)/g.
   The certificate of record was produced by the unpatched script and was not regenerated. It is still correct.
   Every certificate row has S ⊆ {1, 3, 4, 5, 7} and is either a singleton, with no missing multiple, or has
   gcd 1. Singleton rows have no missing multiple to adjust. On the other rows g = 1, so "+ g" and "+ 1" agree, and by Lemma 5(b) every missing multiple is ≤ 23 < 300.
   `PRODUCER_PATCH.md` records that a re-run of the patched script differs from the certificate only in three
   timing fields. This proof uses neither version of the producer. Every Frobenius-type value used here is justified
   by hand, by Lemmas 4–5 and the explicit calculations given where the value is used.
5. *Status lines elsewhere in the packet (history).* Two status sentences in the packet were written before this
   proof existed. One was CONTEXT.md's discovery-stage status. The other was the evidence summary's line on the
   audit, which attributed the INCOMPLETE verdict to an open proof obligation. The packet's owner has since
   corrected both. CONTEXT.md now says that the upper bounds are proved here (Propositions 10–13). The evidence
   summary now attributes INCOMPLETE only to the missing README (item 1).

(S) is needed only for matrices whose "cycle period" p′ (defined in §0) is small: p′ ≤ 94 for n = 20 and
p′ ≤ 130 for n = 19. Every case with a large period, including the extremal one, is handled by
Lemma 7 below (with Lemmas 2–6), which is proved here in full and uses only (W).

---

## 0. Notation

A is an n×n Boolean matrix with n ≥ 1 throughout, and D is its digraph on V, |V| = n, with an arc i→j iff A_{ij} = 1. Then
(A^t)_{uv} = 1 iff D has a walk of length exactly t from u to v. Write W(u,v) ⊆ ℤ_{≥1} for the set of these
lengths t ≥ 1. Write N(A) = |{A^t : t ≥ 1}|.

The sequence A, A², … takes values in a finite set, so it is eventually periodic. Let k ≥ 1 be the least
index and p ≥ 1 the least period: A^{k+p} = A^k, and A^1, …, A^{k+p−1} are pairwise distinct. Then
N(A) = k + p − 1, and for t, t′ ≥ k we have A^t = A^{t′} iff p | t − t′.

Strong components of D are called *trivial* if they contain no arc, i.e. a single vertex with no loop. Otherwise they are
*nontrivial*. For a nontrivial component K, s_K = |K| and d_K is the gcd of the lengths of the cycles
in K (the cyclicity). Write j_K = s_K − d_K. Define p′ = p′(D) = lcm{d_K : K nontrivial} (p′ = 1 if there are
none). For a set G ⊆ ℤ_{≥0}, ⟨a_1,…,a_r⟩ is the additive monoid {Σ c_i a_i : c_i ≥ 0}.

For an integer L > 1 with prime factorisation ∏ q_i^{a_i}, write π(L) = Σ q_i^{a_i}.

---

## 1. Counting powers

**Lemma 1.** *Hypotheses:* A is a Boolean matrix and T, q ≥ 1 are integers with A^t = A^{t+q} for all t ≥ T.
*Conclusions:* (a) N(A) ≤ T + q − 1; (b) the period p divides q.

*Proof.* (a) Repeatedly subtracting q maps any t ≥ T + q into [T, T+q−1] without changing A^t. So
{A^t : t ≥ 1} = {A^t : 1 ≤ t ≤ T+q−1}. (b) For t ≥ max(k, T), A^t = A^{t+q}. Since t, t+q ≥ k, §0 gives p | q. ∎

---

## 2. Strong components

**Lemma 2.** *Hypotheses:* K is a nontrivial strong component of D, d = d_K, s = s_K.
*Conclusions:*
1. For each x ∈ K, the gcd of the lengths of closed walks at x inside K is d.
2. K has a partition V_0, …, V_{d−1} ("classes") such that every arc of K goes from some V_i to V_{i+1}
   (indices mod d). Hence, for x, y ∈ K, every walk in K from x to y has length ≡ r(x,y) (mod d), where
   r(x,y) ∈ {0,…,d−1} is the class difference.
3. For each i, the matrix B_i = (A_K^d)[V_i, V_i] is primitive. Here A_K is the restriction of A to K.
   Moreover (A_K^{dq})[V_i,V_i] = B_i^q for all q ≥ 1.
4. If j_K = 0 (s = d), then K is a single directed cycle of length d with no other arcs. In particular a
   nontrivial component with s = 1 is a vertex with a loop.

*Proof.* (1) A closed walk splits into cycles, so its length is divisible by d. Conversely, for a cycle Γ in K
pick z ∈ Γ and a closed walk x→z→x of length h. Inserting Γ at z gives a closed walk of length h + |Γ|.
So the gcd at x divides |Γ| for every cycle Γ, and therefore divides d.
(2) Fix v_0 ∈ K. By (1), any two walks v_0→w have lengths that agree mod d: append a fixed walk w→v_0 to each,
and both results are closed walks at v_0. Put w in V_i where i is that common residue. An arc w→w′ then
sends V_i to V_{i+1}.
(3) Every walk of length dq that starts in V_i is in V_i at each time that is a multiple of d. So it is a
concatenation of q walks of length d from V_i to V_i, which gives the identity. For u, w ∈ V_i, strong
connectivity gives a walk u→w in K. Its length is ≡ 0 (mod d), so grouping its arcs into blocks of d gives a walk from u to w in the digraph of B_i. Thus B_i is
strongly connected. The closed walks of B_i at u are the closed walks of K at u with lengths divided by d.
By (1) their gcd is 1.
(4) If s = d, every class is a single vertex v_i. The only possible arcs are v_i→v_{i+1}, and each must be
present because each vertex of a nontrivial strong component has an out-neighbour in it. ∎

For x, y ∈ K let W_K(x,y) ⊆ ℤ_{≥0} be the set of lengths of walks from x to y that stay inside K. It
includes 0 when x = y. Define

  α_K(x,y) = min{ a : a + d_K ℤ_{≥0} ⊆ W_K(x,y) },  β_K(x,y) = α_K(x,y) − (s_K − 1).

Lemma 3 shows that α_K is finite. By Lemma 2(2), α_K(x,y) ≡ r(x,y) (mod d_K), and every element of W_K(x,y) is ≡ r(x,y).

**Lemma 3 (bounds on α).** *Hypotheses:* K is a nontrivial strong component, d = d_K, s = s_K, j = j_K.
*Conclusions:*
(a) If j = 0, then W_K(x,y) = δ(x,y) + dℤ_{≥0}, where δ(x,y) ∈ [0, d−1] is the distance along the cycle.
    Hence α_K(x,y) ≤ s − 1, i.e. β_K ≤ 0.
(b) If j = 1 and d ≥ 2, then α_K(x,y) ≤ s − 1 = d, i.e. β_K ≤ 0.
(c) If j ≥ 1, then α_K(x,y) ≤ (d−1) + d(j²+1). Hence β_K(x,y) ≤ d(j²+1) − j.

*Proof.* (a) By Lemma 2(4), walks inside K are forced around the cycle.
(b) The class sizes sum to d + 1, so exactly one class has two vertices. Relabel so that it is
V_0 = {a, a′}, with V_i = {v_i} for 1 ≤ i ≤ d−1. The only possible arcs are v_i→v_{i+1} (1 ≤ i ≤ d−2),
v_{d−1}→a, v_{d−1}→a′, a→v_1 and a′→v_1. Every vertex needs an in-arc and an out-arc inside K, so all of these
arcs are present. A walk from x is then forced, except that each time it steps from v_{d−1} into V_0 it may choose
a or a′. Take ℓ ≡ r(x,y) (mod d) with ℓ ≥ 0.
- If y ∉ V_0, the walk of length ℓ from x ends at the unique vertex y of its class, so ℓ ∈ W_K(x,y).
- If y ∈ V_0 and ℓ ≥ 1, the last step enters V_0 and can be chosen to land on y, so ℓ ∈ W_K(x,y).
- ℓ = 0 is in W_K(x,y) iff x = y.

So α_K(x,y) = r(x,y) ≤ d − 1, except when x ≠ y both lie in V_0. In that case r = 0 and α_K(x,y) = d = s − 1.
(c) Let y ∈ V_i. By Lemma 2(2) the class sizes are ≥ 1 and sum to d + j, so |V_i| ≤ j + 1. By Lemma 2(3) and (W),
(A_K^{dq})[V_i,V_i] = B_i^q = J for every q ≥ E := j² + 1 ≥ (|V_i|−1)² + 1.

Take any walk of length r = r(x,y) inside K from x. It exists because every vertex of K has an out-neighbour in K.
It ends at some x′ ∈ V_i. For q ≥ E append a walk x′→y of length dq. Hence r + dq ∈ W_K(x,y) for all q ≥ E, so
α_K(x,y) ≤ r + dE ≤ (d−1) + d(j²+1). Subtracting s − 1 = d + j − 1 gives the bound on β. ∎

---

## 3. Numerical monoids

**Lemma 4 (Frobenius bound).** *Hypotheses:* a_1 < … (positive integers, r ≥ 1 generators), a_1 = min,
a_max = max, gcd(a_1,…,a_r) = 1, G = ⟨a_1,…,a_r⟩.
*Conclusion:* every integer > (a_1 − 1)a_max − a_1 lies in G. For r = 2 this bound is a_1a_2 − a_1 − a_2.

*Proof.* For a residue ρ mod a_1, let w(ρ) be the least element of G that is ≡ ρ. Every integer ≥ w(ρ) in that
class is in G, because a_1 ∈ G. So it suffices to show w(ρ) ≤ (a_1−1)a_max.

Let R_h be the set of residues mod a_1 of sums of at most h generators from {a_2,…,a_r}. Then
R_0 = {0} ⊆ R_1 ⊆ ⋯. If R_h = R_{h+1}, then R_h is closed under adding each a_i (i ≥ 2), so R_h = R_{h'} for all
h' ≥ h. In that case R_h contains every residue of ⟨a_2,…,a_r⟩. That set is closed under addition inside the finite
group ℤ/a_1, so it is a subgroup. It contains a_2,…,a_r, and gcd(a_1,…,a_r) = 1, so it is all of ℤ/a_1.

So the chain grows strictly until it is everything, and R_{a_1−1} = ℤ/a_1. Each ρ is therefore the residue of a sum
of at most a_1−1 generators, each ≤ a_max. ∎

For a finite nonempty multiset S of positive integers with gcd g, define F(S) = g·Fr(S/g). Here Fr(M) is the
largest integer not in ⟨M⟩, and Fr = −1 when 1 ∈ ⟨M⟩. Every multiple of g that exceeds F(S) is in ⟨S⟩. If
|S| = 1, then F(S) = −g < 0.

**Lemma 5 (values used).** *Hypotheses:* none.
*Conclusions:*
(a) If S contains elements from two distinct members d_min ≤ d_max, with d_min the least and d_max the largest
    element of S, then F(S) < d_min·d_max.
(b) F(3,4) ≤ 5, F(3,5) ≤ 7, F(3,7) ≤ 11, F(4,5) ≤ 11, F(4,7) ≤ 17, F(5,7) ≤ 23, F(3,4,5) ≤ 2, F(3,4,7) ≤ 5,
    F(3,5,7) ≤ 4, F(4,5,7) ≤ 6, F(3,4,5,7) ≤ 2. If 1 ∈ S, then F(S) = −1.
(c) 4, 13 and 23 are not in ⟨5,7⟩.

*Proof.* (a) Lemma 4 applied to S/g gives F(S) ≤ g[(d_min/g − 1)(d_max/g) − d_min/g] < d_min d_max / g ≤ d_min d_max.
If d_min/g = 1, then F(S) = −g, which also satisfies the bound.
(b) The pairs follow from Lemma 4 with r = 2, e.g. 5·7 − 5 − 7 = 23. For the triples:
- 3, 4, 5 ∈ ⟨3,4,5⟩, so every integer ≥ 3 is in it (add 3s).
- ⟨3,4,7⟩ ⊇ ⟨3,4⟩.
- 5, 6, 7 ∈ ⟨3,5,7⟩.
- 7, 8 = 4+4, 9 = 4+5, 10 = 5+5 ∈ ⟨4,5,7⟩.
- ⟨3,4,5,7⟩ ⊇ ⟨3,4,5⟩.

In each case a run of a_min consecutive members gives the bound.
(c) Write 5a + 7b with b = 0, 1, 2, 3. 4 is neither 0 nor 5a. 13 − 0 and 13 − 7 = 6 are not multiples of 5.
23, 16, 9 and 2 are not multiples of 5. ∎

---

## 4. Walk skeletons and the index bound

**Lemma 6 (skeleton decomposition).** *Hypotheses:* ω is a walk in D from u to v.
*Conclusions:* For each strong component visited by ω, its visits form one contiguous block of times. Consequently ω is determined by:
- distinct components K_0, …, K_m (K_0 ∋ u, K_m ∋ v);
- vertices x_i, y_i ∈ K_i, with x_0 = u and y_m = v;
- arcs y_i → x_{i+1} (0 ≤ i < m), called bridges;
- for each i, a walk inside K_i from x_i to y_i, of length ℓ_i ∈ W_{K_i}(x_i,y_i) (ℓ_i = 0 if K_i is trivial).

The length of ω is m + Σ ℓ_i. Conversely, any such data (a *skeleton* σ together with lengths ℓ_i ∈ W_{K_i}(x_i,y_i))
gives a walk u→v of length m + Σ ℓ_i.

*Proof.* Suppose ω is at w_1 ∈ K at time t_1, at w_2 ∉ K at time t_2 > t_1, and at w_3 ∈ K at time t_3 > t_2.
The walk w_1→w_2→w_3, followed by a walk w_3→w_1 inside K, puts w_2 in the strong component of K, a
contradiction. The remaining claims follow from cutting ω at the bridges. ∎

For a skeleton σ, let N(σ) be the set of its nontrivial components and |V(σ)| = Σ_i |K_i|. Write
F_σ = F({d_K : K ∈ N(σ)}) when N(σ) ≠ ∅, and F⁺ = max(F, 0). Define

  T*(σ) = |V(σ)| + Σ_{K_i ∈ N(σ)} β_{K_i}(x_i, y_i) + F_σ⁺,
  T*(D) = max( {n} ∪ { T*(σ) : σ a skeleton with N(σ) ≠ ∅ } ).

There are finitely many skeletons, because the components in a skeleton are distinct. If D is acyclic, the second
set is empty and T*(D) = n. In that case Lemma 7 holds because W(u,v) contains no t ≥ n (a walk of length ≥ n
repeats a vertex), so both sides of the equivalence in its proof are false.

The identity m + Σ_{K_i∈N(σ)} α_{K_i}(x_i,y_i) + 1 = T*(σ) − F_σ⁺ holds because m = (number of components) − 1,
and trivial components have s = 1 and contribute ℓ = 0.

**Lemma 7 (index bound).** *Hypotheses:* D is any digraph on n ≥ 1 vertices, p′ = p′(D), T* = T*(D).
*Conclusion:* A^t = A^{t+p′} for all t ≥ T*. Hence, by Lemma 1, N(A) ≤ T* + p′ − 1 and p | p′.

(Lemma 1 needs T ≥ 1, and here T* ≥ n ≥ 1. The assumption n ≥ 1 is necessary. For n = 0 the unique empty
matrix has N = 1, while T* = 0 and p′ = 1 would give N ≤ 0.)

*Proof.* Fix u, v and t ≥ T*. We show t ∈ W(u,v) ⇔ t + p′ ∈ W(u,v).

(⇒) Take a walk of length t, with skeleton σ and lengths ℓ_i. Since t ≥ n, some vertex repeats. The closed
sub-walk lies in one strong component, which is nontrivial, so N(σ) ≠ ∅. From t ≥ T*(σ) ≥ m + Σ_{N(σ)} α_{K_i} + 1
and t = m + Σ_{N(σ)} ℓ_i, some K = K_i ∈ N(σ) has ℓ_i > α_K(x_i,y_i). Both ℓ_i and α_K are ≡ r(x_i,y_i) (mod d_K),
and d_K | p′. So ℓ_i + p′ lies in α_K + d_Kℤ_{≥0} ⊆ W_K(x_i,y_i). Replacing ℓ_i by ℓ_i + p′ gives a walk of length
t + p′.

(⇐) Take a walk of length t + p′ ≥ n, with skeleton σ and lengths ℓ_i. As above, N(σ) ≠ ∅. Let g be the gcd of
{d_K : K ∈ N(σ)}. Set a_i = α_{K_i}(x_i,y_i) and R = t − m − Σ_{N(σ)} a_i.

Each ℓ_i ≡ a_i (mod d_{K_i}), hence mod g. Also g | p′. So R ≡ t + p′ − m − Σ ℓ_i = 0 (mod g). Since t ≥ T*(σ),
R ≥ F_σ⁺ + 1 > F_σ. So R = Σ c_i d_{K_i} with c_i ≥ 0. The lengths ℓ′_i = a_i + c_i d_{K_i} ∈ W_{K_i}(x_i,y_i) on
the same skeleton give a walk of length t. ∎

Two consequences are used repeatedly.

* (7a) For N(σ) ≠ ∅, T*(σ) is at most |V(σ)| + Σ_{K_i ∈ N(σ): j_{K_i} ≥ 1} max(β_{K_i}(x_i,y_i), 0) + F_σ⁺, by Lemma 3(a). Also
  |V(σ)| ≤ n − Σ_{K nontrivial, K ∉ σ} s_K.
* (7b) **Crude bound.** T*(D) ≤ n + Σ_{K: j_K ≥ 1} d_K(j_K²+1) + ⌊n²/4⌋.
  This holds because F_σ⁺ = 0 if |N(σ)| = 1, and otherwise F_σ < d_min d_max (Lemma 5(a)). Those two values come
  from two distinct components, so d_min + d_max ≤ n.

---

## 5. Which periods p′ are possible

**Lemma 8.** *Hypotheses:* D has n vertices and p′ = p′(D) > 1.
*Conclusions:*
(a) Σ_{K nontrivial} d_K ≥ π(p′). Hence Σ_K j_K ≤ Δ := n − π(p′) and π(p′) ≤ n.
(b) If n ≤ 20 and p′ ≥ 95, then
    p′ ∈ {99, 105, 110, 120, 126, 130, 132, 140, 154, 156, 165, 168, 180, 210, 220, 252, 280, 420}.
    The corresponding values of π are 20, 15, 18, 16, 18, 20, 18, 16, 20, 20, 19, 18, 18, 17, 20, 20, 20, 19.
    If n ≤ 19 and p′ > 130, then p′ ∈ {132, 140, 165, 168, 180, 210, 420}.

*Proof.* (a) Each prime power q^a ‖ p′ divides some d_K, because p′ is an lcm. Choose one such K(q) for each q.
For integers ≥ 2 a product is at least the sum, so
Σ_K d_K ≥ Σ_K ∏_{K(q)=K} q^a ≥ Σ_q q^a = π(p′). The rest follows from Σ s_K ≤ n.

(b) Write p′ as a product of pairwise coprime prime powers x < y < ⋯ with sum ≤ 20.
* *One factor:* p′ ≤ 19.
* *Two factors:* x(20−x) ≥ xy ≥ 95 forces x ≥ 7. Then x = 7 gives at most 7·13 = 91, and x = 8 gives 8·9 or 8·11,
  both < 95. x = 9 gives only 9·11 = 99.
* *Three factors:*
  - x = 2: (2,5,11), (2,5,13), (2,7,9), (2,7,11), i.e. 110, 130, 126, 154. The others, 30, 42, 66, 78, 70, 90,
    are < 95.
  - x = 3: (3,4,11), (3,4,13), (3,5,7), (3,5,8), (3,5,11), (3,7,8), i.e. 132, 156, 105, 120, 165, 168. The others,
    60 and 84, are < 95.
  - x = 4: (4,5,7), (4,5,9), (4,5,11), (4,7,9), i.e. 140, 180, 220, 252.
  - x = 5: (5,7,8) = 280.
  - x ≥ 7: the sum exceeds 20.
* *Four factors:* only {2,3,5,7} (sum 17) and {4,3,5,7} (sum 19) fit, giving 210 and 420. Any set using 8, 9 or a
  prime ≥ 11 has sum ≥ 21.
* *Five or more factors:* the sum is ≥ 28.

Discarding the values with π = 20 and retaining only p′ > 130 gives the stated list for n ≤ 19. ∎

---

## 6. The extremal period p′ = 420

**Lemma 9 (structure).** *Hypotheses:* n ≤ 20 and p′(D) = 420.
*Conclusion:* There are distinct nontrivial components K_3, K_4, K_5, K_7 with d_{K_q} = q. One of the following holds:
- (i) n = 19 and these four components are directed cycles that cover V.
- (ii) n = 20, the four are cycles, and the remaining vertex is a trivial component or a loop.
- (iii) n = 20, one of the four has j = 1, the other three are cycles, and they cover V.

*Proof.* For q ∈ {4, 3, 5, 7}, choose a component K(q) whose d is divisible by q. If two of these coincided, that
component would have d ≥ qq′. Even the cheapest such merge, 12 + 5 + 7 = 24, exceeds 20, and every other grouping is
larger. So they are distinct. If d_{K(q)} ≠ q, then d_{K(q)} ≥ 2q and Σ s_K ≥ 19 + q > 20. So Σ_{q} s_{K(q)} ≥ 19,
and at most n − 19 vertices are left over. Lemma 2(4) shows that j = 0 means a cycle, and that a nontrivial
component on one vertex is a loop. ∎

**Proposition 10.** *Hypotheses:* n ∈ {19, 20} and p′(D) = 420.
*Conclusion:* T*(D) ≤ n + 16. Hence N(A) ≤ n + 435, i.e. N(A) ≤ 454 for n = 19 and N(A) ≤ 455 for n = 20.

*Proof.* In each case of Lemma 9, every nontrivial component has β ≤ 0: cycles and loops by Lemma 3(a), and the
j = 1 component by Lemma 3(b). So T*(σ) ≤ |V(σ)| + F_σ⁺.

For N(σ) ≠ ∅ let S = {d_K : K ∈ N(σ)}. Each omitted K_q has at least q vertices, so |V(σ)| ≤ n − Σ_{q ∉ S} q, where q ranges over {3,4,5,7} here and in the table below.
If 1 ∈ S, then F_S = −1 and T*(σ) ≤ n. Otherwise S ⊆ {3,4,5,7}. Using Lemma 5(b), the bound n − Σ_{q∉S} q + F_S⁺ is:

| S | n − Σ_{q∉S} q | F_S⁺ ≤ | bound |
|---|---|---|---|
| one element | ≤ n | 0 | n |
| {3,4} | n − 12 | 5 | n − 7 |
| {3,5} | n − 11 | 7 | n − 4 |
| {3,7} | n − 9 | 11 | n + 2 |
| {4,5} | n − 10 | 11 | n + 1 |
| {4,7} | n − 8 | 17 | n + 9 |
| {5,7} | n − 7 | 23 | **n + 16** |
| {3,4,5} | n − 7 | 2 | n − 5 |
| {3,4,7} | n − 5 | 5 | n |
| {3,5,7} | n − 4 | 4 | n |
| {4,5,7} | n − 3 | 6 | n + 3 |
| {3,4,5,7} | n | 2 | n + 2 |

So T* ≤ n + 16, and Lemma 7 gives N(A) ≤ n + 16 + 420 − 1. ∎

---

## 7. All other periods

**Proposition 11.** *Hypotheses:* n = 20 and p′(D) ≥ 95 with p′ ≠ 420, or n = 19 and p′(D) > 130 with p′ ≠ 420.
*Conclusion:* N(A) ≤ 443 < 454.

*Proof.* Use (7b), with Δ = n − π(p′) from Lemma 8. If no component has j ≥ 1, the middle sum is 0. Otherwise:
- d_K ≤ s_K − 1 ≤ n − 1 for each such K.
- Σ_{j_K≥1}(j_K²+1) ≤ (Σ j_K)² + 1 ≤ Δ² + 1, because (a²+1) + (b²+1) ≤ (a+b)² + 1 for a, b ≥ 1.

So Σ_{j_K≥1} d_K(j_K²+1) ≤ d*(Δ²+1), where d* is the largest d_K over components with j_K ≥ 1, or 0 if there are no such components. Note that if
j_K ≥ 1, then

> (†) d_K + 1 + Σ{q^a ‖ p′ : q^a ∤ d_K} ≤ n,

because the prime powers of p′ that do not divide d_K must be supplied by the other components (Lemma 8(a)).

*n = 20 (⌊n²/4⌋ = 100).*
- Δ = 0 (p′ ∈ {99, 130, 154, 156, 220, 252, 280}): T* ≤ 120, so N ≤ 119 + 280 = 399.
- Δ ≤ 2 (p′ ∈ {110, 126, 132, 165, 168, 180}): d* ≤ 19, so T* ≤ 20 + 95 + 100 = 215, and N ≤ 214 + 180 = 394.
- p′ = 210 (Δ = 3): a divisor d ≥ 11 of 210 is 14, 15 or ≥ 21. (†) fails for each: 15+3+5, 16+2+7 and 22 all
  exceed 20. So d* ≤ 10, T* ≤ 20 + 100 + 100 = 220, and N ≤ 429.
- p′ = 140 (Δ = 4): divisors ≥ 11 are 14 (15+4+5 > 20) and ≥ 20 (then s_K ≥ 21 > 20). So d* ≤ 10, T* ≤ 20 + 170 + 100 = 290,
  and N ≤ 429.
- p′ = 120 (Δ = 4): divisors ≥ 13 are 15 (16+8 > 20) and ≥ 20. So d* ≤ 12, T* ≤ 20 + 204 + 100 = 324, and N ≤ 443.
- p′ = 105 (Δ = 5): divisors ≥ 8 are 15 (16+7 > 20) and ≥ 21. So d* ≤ 7, T* ≤ 20 + 182 + 100 = 302, and N ≤ 406.

*n = 19 (⌊n²/4⌋ = 90, d* ≤ 18).*
- p′ = 165 (Δ = 0): T* ≤ 109, N ≤ 273.
- p′ ∈ {132, 168, 180} (Δ = 1): T* ≤ 19 + 36 + 90 = 145, N ≤ 324.
- p′ = 210 (Δ = 2): T* ≤ 19 + 90 + 90 = 199, N ≤ 408.
- p′ = 140 (Δ = 3): T* ≤ 19 + 180 + 90 = 289, N ≤ 428.

In every case N ≤ T* + p′ − 1 ≤ 443. ∎

**Proposition 12 (small periods).** *Hypotheses:* n = 20 and p′ ≤ 94, or n = 19 and p′ ≤ 130.
*Conclusion:* N(A) ≤ 455 (n = 20), respectively N(A) ≤ 454 (n = 19).

*Proof.* By Lemma 7, p | p′, so p ≤ p′. By (S), k ≤ (n−1)²+1. So N = k + p − 1 ≤ 362 + 94 − 1 = 455 for n = 20,
and N ≤ 325 + 130 − 1 = 454 for n = 19. ∎

By Lemma 8(b), every A falls under Proposition 10, 11 or 12. Hence:

**Proposition 13 (upper bounds).** a(19) ≤ 454 and a(20) ≤ 455.

---

## 8. Matching constructions

**Proposition 14 (lower bounds).** *Hypotheses:* none.
*Conclusion:* a(19) ≥ 454 and a(20) ≥ 455.

*Proof.* Take disjoint directed cycles C_3, C_4, C_5 = (u_0→u_1→⋯→u_4→u_0) and C_7 = (v_0→⋯→v_6→v_0), on
3 + 4 + 5 + 7 = 19 vertices, plus the single bridge arc u_4→v_0. Call this D_19 with matrix A. For n = 20, add a
vertex z and the arc z→u_0 to get D_20.

*Cycle blocks.* Fix q ∈ {3, 4, 5, 7} and let P_q be the permutation matrix of the cyclic shift on C_q. A walk that
starts and ends on C_q never leaves C_q: C_3, C_4 and C_7 have no exits, and a walk that leaves C_5 (only via the
bridge into C_7) cannot return. On C_q every vertex has exactly one out-arc inside C_q, so the walk is forced.
Hence the principal block (A^t)[C_q, C_q] = P_q^t for all t ≥ 1. Since P_q has order exactly q,
P_q^t = P_q^{t′} iff q | t′ − t. So A^t = A^{t′} implies t ≡ t′ modulo 3, 4, 5 and 7, i.e. modulo 420.
(The diagonal alone would not suffice: it only records whether q | t, and diag A = diag A² = 0.)

*Off-diagonal entries.* A walk from u_i to v_j must run along C_5 to u_4, possibly lapping it, then cross the
bridge, then run along C_7. So W(u_i, v_j) = c + ⟨5,7⟩ with c = 5 − i + j, and this realises every c ∈ {1,…,11}.
In D_20 also W(z, v_j) = (6 + j) + ⟨5,7⟩, which realises c ∈ {6,…,12}.

*Separating A^t from A^{t+420}.* For a pair with offset c we have t + 420 − c ≥ 409 > 23, so t + 420 − c ∈ ⟨5,7⟩ by
Lemma 5(b). That pair separates A^t from A^{t+420} whenever t − c ∉ ⟨5,7⟩. Choose:
- c = t + 1 if t ≤ 10;
- c = t − 4 if 11 ≤ t ≤ 15 (t − c = 4);
- c = t − 13 if 16 ≤ t ≤ 23 (t − c = 13);
- c = t − 23 if 24 ≤ t ≤ 35 (t − c = 23).

Each chosen c lies in {1,…,11} for t ≤ 34, and in {1,…,12} for t = 35. By Lemma 5(c), t − c ∉ ⟨5,7⟩ in each case
(for t ≤ 10, t − c = −1). So A^t ≠ A^{t+420} for 1 ≤ t ≤ 34 in D_19, and for 1 ≤ t ≤ 35 in D_20.

Now let 1 ≤ t < t′ ≤ 454 (D_19), respectively ≤ 455 (D_20). If A^t = A^{t′}, then 420 | t′ − t, which forces
t′ = t + 420 with t ≤ 34 (respectively 35), a contradiction. So A^1, …, A^{454} (respectively A^{455}) are pairwise
distinct. ∎

---

## 9. Main result

**Theorem.** *Hypotheses:* Boolean matrices with OR–AND multiplication, and a(n) = max_{A∈{0,1}^{n×n}} |{A^t : t ≥ 1}|.
*Conclusion:* a(19) = 454 and a(20) = 455. The maximum is attained by D_19, respectively D_20, from Proposition 14.

*Proof.* Propositions 13 and 14. ∎

**Remarks.**
1. *Correction at dimension 19.* The theorem fixes a(19) = 454. If a published table lists a different value
   for n = 19, this theorem corrects it. I did not consult the OEIS entry for this attempt.
2. *A route to a stronger, more general result.* Lemma 7 gives N(A) ≤ T*(D) + p′(D) − 1 for every Boolean matrix.
   T* depends only on the component structure, the class data α_K, and Frobenius numbers of chains of
   cyclicities. The argument of §§6–7 is a finite case analysis that should extend to other n where a
   Landau-type cycle configuration dominates and (S) settles the small periods. At orders other than 19 and 20, the
   only result here about the maximum a(n) is the lower bound a(n) ≥ n + 435 for n ≥ 19 from Remark 5;
   determining the exact maximum at those orders is left to separate claims. The constructions D_19 and D_20 (disjoint cycles, one bridge, and for
   n = 20 a one-vertex tail) are *examples* of extremizers, not a classification. For instance, at n = 20 take the
   cycles C_3, C_4, C_5 = (7→8→9→10→11→7), C_7 = (12→⋯→18→12) and add a vertex 19 with arcs 11→19, 19→8, 19→12.
   Then {7,…,11,19} is one strong component with d = 5 and j = 1 (classes V_0 = {7, 19}), vertex 19 is not a tail,
   and W(7,18) = 5 + 5ℤ_{≥0} + 1 + 6 + 7ℤ_{≥0} = 12 + ⟨5,7⟩. By Lemma 5(c) (23 ∉ ⟨5,7⟩), 35 ∉ W(7,18), while
   455 ∈ W(7,18) (455 − 12 = 443 > 23). The cyclicities are 3, 4, 5, 7, so p = p′ = 420 by Remark 3. Then
   A^35 ≠ A^{35+p} forces k ≥ 36 and N(A) = k + p − 1 ≥ 455; Proposition 10 gives equality. This matches Lemma 9(iii). A classification of the
   extremizers would have to include such enlarged cyclic components.
3. *Stronger statement: p = p′ for every Boolean matrix.* Let K be a nontrivial strong component and x ∈ K.
   Every closed walk at x stays in K (Lemma 6), so the set of t ≥ 1 with (A^t)_{xx} = 1 is the set of closed-walk
   lengths at x. It is closed under addition and has gcd d_K (Lemma 2(1)), so it consists of multiples of d_K and
   (by Lemma 4, applied to a finite set of closed-walk lengths with gcd d_K after dividing those lengths by d_K) contains every sufficiently large multiple of
   d_K. Take t ≥ k a large multiple of d_K. Then (A^{t+p})_{xx} = (A^t)_{xx} = 1, so d_K | t + p and d_K | p.
   Hence p′ | p, and with Lemma 7 (p | p′), p = p′. Consequences for n ∈ {19, 20}: the achievable values of
   p′ in the range of Proposition 12 are at most 91 for n = 20 (7·13; 92, 93, 94 have π > 20) and at most 126 for
   n = 19 (126 = 2·7·9, π = 18; 127–130 have π > 19), so Proposition 12 sharpens to N(A) ≤ 362 + 91 − 1 = 452,
   respectively N(A) ≤ 325 + 126 − 1 = 450. With Proposition 11 (N ≤ 443), **every maximizer at n = 19 or 20
   has p = p′ = 420** and so has the structure of Lemma 9.
4. *Stronger statement: classification of the extremizers at n = 19.* Let D have 19 vertices. Then N(A) = 454
   if and only if
   (i) the strong components of D are directed cycles C_3, C_4, C_5, C_7 of lengths 3, 4, 5, 7, and
   (ii) exactly one arc y→x joins C_5 and C_7, and if C_a ∋ y and C_b ∋ x, no directed path from C_a to C_b
   passes through C_3 or C_4.
   No other restriction is placed on arcs between components: any such arcs may be added, provided both (i) and
   (ii) still hold. Keeping (i) alone is not enough. With the cycles (0,1,2), (3,4,5,6), (7,…,11), (12,…,18) and the
   arcs 11→12, 11→0, 2→12, (i) holds but the path C_5→C_3→C_7 violates (ii). There W(0,18) = 9 + ⟨3,7⟩ misses 20 (11 ∉ ⟨3,7⟩,
   since neither 11 nor 11 − 7 = 4 is a multiple of 3) but contains 440 (431 > 11 ≥ F(3,7), Lemma 5(b)), so k ≥ 21. The cross entries are c + ⟨3,5,7⟩ (C_5→C_7, c ≤ 11, since the detour through C_3 adds 3 +
   ⟨3⟩), c + ⟨3,5⟩ (C_5→C_3, c ≤ 7) and c + ⟨3,7⟩ (C_3→C_7, c ≤ 9). By Lemma 5(b) they satisfy
   t ∈ W ⇔ t + 420 ∈ W for t ≥ 16, 15 and 21 respectively. The cycle blocks are 420-periodic from t = 1, and no other entries can be 1. So k = 21, p = 420
   (Remark 3), and N(A) = 21 + 419 = 440 < 454.

   *Necessity.* Remark 3 and Propositions 11–12 give N ≤ 450 unless p = p′ = 420. So p = 420, Lemma 9(i) gives (i),
   and N = k + p − 1 = 454 gives k = 35. Hence A^{34} ≠ A^{454}. Every vertex lies on some C_q. Inserting 420/q laps
   of C_q into a walk of length 34 gives a walk of length 454, so A^{34} ≤ A^{454} entrywise. Choose u, v with
   454 ∈ W(u,v) and 34 ∉ W(u,v), and let σ be the skeleton of a walk u→v of length 454.

   The (⇐) half of Lemma 7's proof uses only the one skeleton σ. Applied with t = 34 and p′ = 420, it gives
   34 ∈ W(u,v) whenever T*(σ) ≤ 34. So T*(σ) ≥ 35. In the table of Proposition 10 (n = 19), every row other than
   S = {5,7} has bound ≤ 28. So N(σ) = {C_a, C_b} with {a, b} = {5, 7}. There is one bridge y→x, and
   35 ≤ T*(σ) = 12 + β_{C_a}(u,y) + β_{C_b}(x,v) + 23. By Lemma 3(a) both β ≤ 0, so both are 0: y is the
   predecessor of u on C_a, and x is the successor of v on C_b. Now let y′→x′ be any other arc from C_a to C_b. It
   gives walks u→v of every length c′ + ⟨5,7⟩, where c′ = δ(u,y′) + 1 + δ(x′,v) ≤ (s_a − 1) + 1 + (s_b − 1) = 11. Equality
   needs δ(u,y′) = s_a − 1 and δ(x′,v) = s_b − 1, i.e. y′ = y and x′ = x. So c′ ≤ 10. Then 34 − c′ ≥ 24 lies in ⟨5,7⟩ (Lemma 4: every integer > 23 does), so
   34 ∈ W(u,v), a contradiction. Arcs from C_b to C_a do not exist, because C_a and C_b are distinct strong
   components.

   Finally, suppose a directed path from C_a to C_b passes through C_3 or C_4. It gives a skeleton σ′ from u to v
   whose cyclicity set has gcd 1. In Proposition 10's table, every row containing {5,7} and 3 or 4 has bound
   ≤ n + 3 = 22. With gcd 1 the residue condition in Lemma 7 (⇐) is vacuous. Its construction therefore gives a
   walk of length 34 on σ′, again a contradiction. This proves (ii).

   *Sufficiency.* Let u be the successor of y on C_a and v the predecessor of x on C_b. Any walk u→v passes through
   components in condensation order. By (ii) its only possible components are C_a and C_b, and its only possible
   bridge is y→x. So W(u,v) = (s_a − 1) + 1 + (s_b − 1) + ⟨5,7⟩ = 11 + ⟨5,7⟩. Since 23 ∉ ⟨5,7⟩ (Lemma 5(c)) and
   443 > 23, we have 34 ∉ W(u,v) and 454 ∈ W(u,v), so A^{34} ≠ A^{454}. By Remark 3, p = 420, so k ≥ 35 and
   N = k + 419 ≥ 454. Proposition 13 gives equality.

   At n = 20 the same argument shows that a maximizer has a critical skeleton with cyclicities {5,7}, 13 vertices
   and both β = 0. In particular the spare vertex is not a loop and does not enlarge C_3 or C_4. I have not
   completed the classification for n = 20.
5. *Stronger statement: a lower bound for every n ≥ 19.* Let ℓ = n − 19 ≥ 0. Call the resulting digraph D_n. For
   ℓ = 0 it is D_19 itself. For ℓ ≥ 1, add to D_19 a directed path z_1→⋯→z_ℓ→u_0 of ℓ new vertices (for ℓ = 1 this
   is D_20). Let e be the entrance vertex: e = z_1 if ℓ ≥ 1, and e = u_0 if ℓ = 0. The cyclicities are 3, 4, 5, 7,
   so p = 420 by Remark 3. Walks e→v_6 are forced: ℓ steps along the path to u_0, then along C_5 (with laps) to u_4,
   the bridge, then along C_7 (with laps). So W(e, v_6) = (ℓ + 4 + 1 + 6) + ⟨5,7⟩ = (n − 8) + ⟨5,7⟩. For ℓ = 0 this is
   the pair (u_0, v_6) with offset c = 11 from Proposition 14. This set contains n + 15 + 420 (since 443 > 23) but
   not n + 15 (since 23 ∉ ⟨5,7⟩, Lemma 5(c)). Hence A^{n+15} ≠ A^{n+15+p}, so k ≥ n + 16 and N(A) ≥ n + 435. So
   **a(n) ≥ n + 435 for every n ≥ 19**, with equality at n = 19 and n = 20 by the Theorem.

   *These graphs have exactly n + 435 distinct powers.* In D_n, C_3 and C_4 are isolated, the path vertices are
   trivial components, and the only arc between nontrivial components is u_4→v_0. So a skeleton σ with N(σ) ≠ ∅
   either has a single cycle, with T*(σ) ≤ |V(σ)| ≤ n by Lemma 3(a), or has N(σ) = {C_5, C_7}. In the second case
   |V(σ)| ≤ ℓ + 12 = n − 7, both β ≤ 0 and F = 23, so T*(σ) ≤ n + 16. Thus T*(D_n) ≤ n + 16, and Lemma 7 gives
   N ≤ n + 435. So N(D_n) = n + 435, with k = n + 16 and p = 420. This alone does not show that D_n is extremal
   for n ≥ 21. Proposition 12's use of (S) fails for n ≥ 21, because the bound (n−1)² + 1 + p′ − 1 exceeds n + 435
   already for n = 21 and p′ = 60. Whether a(n) = n + 435 for any n ≥ 21 is not addressed in this document.
