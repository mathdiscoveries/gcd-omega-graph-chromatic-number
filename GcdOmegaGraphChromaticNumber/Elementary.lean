/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.Graph
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
# Elementary theorems for `GcdOmegaGraphChromaticNumber`

Pure-kernel proofs of five of the six frozen statements in `Challenge.lean` / `Graph.lean`:
- `coprimeColour_proper` (C0)
- `small_ratio` (C1)
- `scaled_clique` (C2)
- `chromaticNumber_lower` (C2b)
- `plateau_scaling` (C3)

plus the `k = 0` case of `chromaticNumber_eq` and foundational `Ω(m)` / `π(n)` lemmas.

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber

/-! ## Section 1. Additivity of `Ω` on products and monotonicity under divisibility for positive integers -/

lemma omega_one : (1 : ℕ).primeFactorsList.length = 0 := by simp

lemma omega_prime {p : ℕ} (hp : p.Prime) : p.primeFactorsList.length = 1 := by
  rw [Nat.primeFactorsList_prime hp]; rfl

lemma omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [hperm.length_eq, List.length_append]

lemma omega_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).primeFactorsList.length = k := by
  rw [hp.primeFactorsList_pow, List.length_replicate]

lemma omega_two_pow (k : ℕ) : (2 ^ k).primeFactorsList.length = k :=
  omega_pow Nat.prime_two k

lemma omega_eq_zero_iff {m : ℕ} (hm : 0 < m) : m.primeFactorsList.length = 0 ↔ m = 1 := by
  constructor
  · intro h
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero h
    have hprod := Nat.prod_primeFactorsList hm.ne'
    rw [hnil, List.prod_nil] at hprod
    exact hprod.symm
  · rintro rfl; simp

lemma omega_dvd_le {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    a.primeFactorsList.length ≤ b.primeFactorsList.length := by
  rcases hab with ⟨c, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [omega_mul ha hc]; omega

lemma eq_of_dvd_of_omega_eq {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0)
    (heq : a.primeFactorsList.length = b.primeFactorsList.length) : a = b := by
  rcases hab with ⟨c, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [omega_mul ha hc] at heq
  have hc0 : c.primeFactorsList.length = 0 := by omega
  have hc1 : c = 1 := (omega_eq_zero_iff (Nat.pos_of_ne_zero hc)).mp hc0
  simp [hc1]

lemma two_pow_factors_le (g : ℕ) (pos : 0 < g) : 2 ^ g.primeFactorsList.length ≤ g := by
  have lower (l : List ℕ) (prime : ∀ q ∈ l, q.Prime) : 2 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (prime q (by simp)).two_le
        (ih (fun r hr => prime r (List.mem_cons_of_mem _ hr)))
  exact (lower g.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)).trans_eq
    (Nat.prod_primeFactorsList pos.ne')

lemma three_pow_factors_le {m : ℕ} (hm : 0 < m) (hodd : ¬ 2 ∣ m) :
    3 ^ m.primeFactorsList.length ≤ m := by
  have lower (l : List ℕ) (hoddP : ∀ q ∈ l, q.Prime ∧ q ≠ 2) : 3 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      have hq := hoddP q (by simp)
      have hq3 : 3 ≤ q := by have := hq.1.two_le; omega
      exact Nat.mul_le_mul hq3 (ih (fun r hr => hoddP r (List.mem_cons_of_mem _ hr)))
  have hmem : ∀ q ∈ m.primeFactorsList, q.Prime ∧ q ≠ 2 := by
    intro q hq
    refine ⟨Nat.prime_of_mem_primeFactorsList hq, ?_⟩
    rintro rfl
    exact hodd (Nat.dvd_of_mem_primeFactorsList hq)
  exact (lower m.primeFactorsList hmem).trans_eq (Nat.prod_primeFactorsList hm.ne')

private lemma small_multiple {g t : ℕ} (pos : 0 < t) (dvd : g ∣ t) (small : t < 2 * g) : t = g := by
  obtain ⟨m, rfl⟩ := dvd
  by_cases one : m = 1
  · simp [one]
  have mpos := Nat.pos_of_mul_pos_left pos
  have bound := Nat.mul_le_mul_left g (show 2 ≤ m by omega)
  rw [Nat.mul_comm 2 g] at small
  omega

/-! ## Section 2: `Nat.primeCounting` basic identities -/

lemma primeCounting_eq_card_filter (m : ℕ) :
    Nat.primeCounting m = ((Finset.range (m + 1)).filter Nat.Prime).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]

lemma primeCounting_pos_of_prime {p : ℕ} (hp : p.Prime) : 1 ≤ Nat.primeCounting p := by
  rw [primeCounting_eq_card_filter]
  have hmem : p ∈ (Finset.range (p + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self p), hp⟩
  exact Finset.card_pos.mpr ⟨p, hmem⟩

lemma primeCounting_strictMono_prime {p q : ℕ} (_hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.primeCounting p < Nat.primeCounting q := by
  rw [primeCounting_eq_card_filter, primeCounting_eq_card_filter]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self q), hq⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

lemma primeCounting_inj_on_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : Nat.primeCounting p = Nat.primeCounting q) : p = q := by
  rcases lt_trichotomy p q with h | rfl | h
  · exact absurd heq (Nat.ne_of_lt (primeCounting_strictMono_prime hp hq h))
  · rfl
  · exact absurd heq.symm (Nat.ne_of_lt (primeCounting_strictMono_prime hq hp h))

lemma primeCounting_eq_of_no_prime_between {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ p, a < p → p ≤ b → ¬ p.Prime) :
    Nat.primeCounting a = Nat.primeCounting b := by
  rw [primeCounting_eq_card_filter, primeCounting_eq_card_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hpr⟩; exact ⟨by omega, hpr⟩
  · rintro ⟨hp, hpr⟩
    refine ⟨?_, hpr⟩
    by_contra hgt
    exact hno p (by omega) (by omega) hpr

/-! ## Section 3: C0 (`coprimeColour_proper`), C1 (`small_ratio`), C2 (`scaled_clique`, `chromaticNumber_lower`) -/

/-- C0. Both the palette bound and properness for the specified colouring. -/
theorem coprimeColour_proper (n : ℕ) (_hn : 1 ≤ n) :
    (∀ x : Fin n, coprimeColour (x.val + 1) ≤ Nat.primeCounting n) ∧
    ∀ x y : Fin n, (graph n 0).Adj x y → coprimeColour (x.val + 1) ≠ coprimeColour (y.val + 1) := by
  constructor
  · intro x
    unfold coprimeColour
    split_ifs with h1
    · exact Nat.zero_le _
    · exact Nat.monotone_primeCounting (le_trans (Nat.minFac_le (Nat.succ_pos x.val)) x.isLt)
  · intro x y ⟨hne, hgcd0⟩
    have hgcd1 : Nat.gcd (x.val + 1) (y.val + 1) = 1 :=
      (omega_eq_zero_iff (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos x.val))).mp hgcd0
    unfold coprimeColour
    by_cases hx1 : x.val + 1 = 1 <;> by_cases hy1 : y.val + 1 = 1
    · exact absurd (Fin.ext (by omega)) hne
    · simp only [hx1, hy1, ↓reduceIte]
      have hp : (y.val + 1).minFac.Prime := Nat.minFac_prime hy1
      have hpos := primeCounting_pos_of_prime hp
      omega
    · simp only [hx1, hy1, ↓reduceIte]
      have hp : (x.val + 1).minFac.Prime := Nat.minFac_prime hx1
      have hpos := primeCounting_pos_of_prime hp
      omega
    · simp only [hx1, hy1, ↓reduceIte]
      intro heq
      have hpx : (x.val + 1).minFac.Prime := Nat.minFac_prime hx1
      have hpy : (y.val + 1).minFac.Prime := Nat.minFac_prime hy1
      have hpeq : (x.val + 1).minFac = (y.val + 1).minFac :=
        primeCounting_inj_on_primes hpx hpy heq
      have hdvd : (x.val + 1).minFac ∣ Nat.gcd (x.val + 1) (y.val + 1) :=
        Nat.dvd_gcd (Nat.minFac_dvd _) (hpeq ▸ Nat.minFac_dvd _)
      rw [hgcd1] at hdvd
      exact hpx.ne_one (Nat.dvd_one.mp hdvd)

/-- C0 corollary: `(graph n 0)` is `(π(n) + 1)`-colourable. -/
theorem colorable_k_zero (n : ℕ) (hn : 1 ≤ n) :
    (graph n 0).Colorable (Nat.primeCounting n + 1) := by
  rcases coprimeColour_proper n hn with ⟨hbnd, hprop⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨coprimeColour (x.val + 1), Nat.lt_succ_of_le (hbnd x)⟩) ?_⟩
  intro x y hadj heq
  exact hprop x y hadj (congrArg Fin.val heq)

/-- C1. The small-ratio graph is edgeless and needs exactly one colour. -/
theorem small_ratio (n k : ℕ) (hn : 1 ≤ n) (small : n < 2 * 2 ^ k) :
    graph n k = ⊥ ∧ (graph n k).chromaticNumber = 1 ∧ Nat.primeCounting (n / 2 ^ k) = 0 := by
  have empty : graph n k = ⊥ := by
    ext x y
    change (x ≠ y ∧ (Nat.gcd (x.val + 1) (y.val + 1)).primeFactorsList.length = k) ↔ False
    refine iff_false_intro ?_
    rintro ⟨ne, factors⟩
    let g := Nat.gcd (x.val + 1) (y.val + 1)
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
    have low := two_pow_factors_le g gp
    change g.primeFactorsList.length = k at factors
    rw [factors] at low
    have ex := small_multiple (Nat.succ_pos x.val) (Nat.gcd_dvd_left (x.val + 1) (y.val + 1))
      (show x.val + 1 < 2 * g by have := x.isLt; omega)
    have ey := small_multiple (Nat.succ_pos y.val) (Nat.gcd_dvd_right (x.val + 1) (y.val + 1))
      (show y.val + 1 < 2 * g by have := y.isLt; omega)
    exact ne (Fin.ext (Nat.succ.inj (ex.trans ey.symm)))
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨empty, by rw [empty, SimpleGraph.chromaticNumber_bot], Nat.primeCounting_eq_zero_iff.mpr ?_⟩
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < (2 : ℕ)) k)).mpr small)

/-- C2. The explicit clique has the claimed cardinality whenever `R ≥ 2`. -/
theorem scaled_clique (n k : ℕ) (large : 2 * 2 ^ k ≤ n) :
    (graph n k).IsClique (scaledClique n k : Set (Fin n)) ∧
    (scaledClique n k).card = Nat.primeCounting (n / 2 ^ k) + 1 := by
  have h2k_pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  constructor
  · intro x hx y hy hne
    simp only [Finset.mem_coe, scaledClique, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    refine ⟨hne, ?_⟩
    have hform : ∀ z : Fin n,
        z.val + 1 = 2 ^ k ∨ (2 ^ k ∣ z.val + 1 ∧ ((z.val + 1) / 2 ^ k).Prime) →
        ∃ a : ℕ, z.val + 1 = 2 ^ k * a ∧ (a = 1 ∨ a.Prime) := by
      intro z hz
      rcases hz with h1 | ⟨hdvd, hp⟩
      · exact ⟨1, by rw [Nat.mul_one]; exact h1, Or.inl rfl⟩
      · exact ⟨(z.val + 1) / 2 ^ k, (Nat.mul_div_cancel' hdvd).symm, Or.inr hp⟩
    rcases hform x hx with ⟨a, hxa, ha⟩
    rcases hform y hy with ⟨b, hyb, hb⟩
    have hab_ne : a ≠ b := by
      intro h; subst h
      exact hne (Fin.ext (by omega))
    have hcop : Nat.gcd a b = 1 := by
      rcases ha with rfl | hpa <;> rcases hb with rfl | hpb
      · exact absurd rfl hab_ne
      · simp
      · simp
      · exact (Nat.coprime_primes hpa hpb).mpr hab_ne
    rw [hxa, hyb, Nat.gcd_mul_left, hcop, Nat.mul_one]
    exact omega_two_pow k
  · -- Bijection onto `{1} ∪ {p ≤ n / 2^k : p.Prime}`
    set S : Finset ℕ := insert 1 ((Finset.range (n / 2 ^ k + 1)).filter Nat.Prime)
    have h1_notmem : 1 ∉ (Finset.range (n / 2 ^ k + 1)).filter Nat.Prime := by
      simp [Nat.not_prime_one]
    have hS_card : S.card = Nat.primeCounting (n / 2 ^ k) + 1 := by
      rw [Finset.card_insert_of_notMem h1_notmem, primeCounting_eq_card_filter, Nat.add_comm]
    rw [← hS_card]
    refine Finset.card_bij (fun x _ => (x.val + 1) / 2 ^ k) ?_ ?_ ?_
    · intro x hx
      simp only [scaledClique, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      rcases hx with h1 | ⟨hdvd, hp⟩
      · left; rw [h1, Nat.div_self h2k_pos]
      · right
        refine ⟨?_, hp⟩
        have hle : (x.val + 1) / 2 ^ k ≤ n / 2 ^ k := Nat.div_le_div_right x.isLt
        omega
    · intro x hx y hy heq
      simp only [scaledClique, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hdx : 2 ^ k ∣ x.val + 1 := by
        rcases hx with h1 | ⟨hd, _⟩
        · rw [h1]
        · exact hd
      have hdy : 2 ^ k ∣ y.val + 1 := by
        rcases hy with h1 | ⟨hd, _⟩
        · rw [h1]
        · exact hd
      have hval : x.val + 1 = y.val + 1 := by
        rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, heq]
      exact Fin.ext (by omega)
    · intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at ha
      have ha_pos : 1 ≤ a := by
        rcases ha with rfl | ⟨_, hp⟩
        · omega
        · exact hp.one_le
      have ha_le : a ≤ n / 2 ^ k := by
        rcases ha with rfl | ⟨hlt, _⟩
        · have : 2 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le h2k_pos).mpr large
          omega
        · omega
      have hmul_pos : 1 ≤ 2 ^ k * a := Nat.mul_pos h2k_pos ha_pos
      have hmul_le : 2 ^ k * a ≤ n := by
        have := (Nat.le_div_iff_mul_le h2k_pos).mp ha_le
        linarith [Nat.mul_comm a (2 ^ k)]
      refine ⟨⟨2 ^ k * a - 1, by omega⟩, ?_, ?_⟩
      · simp only [scaledClique, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : 2 ^ k * a - 1 + 1 = 2 ^ k * a := by omega
        rw [hsub]
        rcases ha with rfl | ⟨_, hp⟩
        · left; simp
        · right
          exact ⟨dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left _ h2k_pos]⟩
      · have hsub : 2 ^ k * a - 1 + 1 = 2 ^ k * a := by omega
        rw [hsub, Nat.mul_div_cancel_left _ h2k_pos]

/-- C2. The lower bound also applies in the edgeless range. -/
theorem chromaticNumber_lower (n k : ℕ) (hn : 1 ≤ n) :
    ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) ≤ (graph n k).chromaticNumber := by
  by_cases hlt : n < 2 * 2 ^ k
  · rcases small_ratio n k hn hlt with ⟨_, hchi, hpi⟩
    rw [hchi, hpi]; simp
  · rcases scaled_clique n k (by omega) with ⟨hcl, hcard⟩
    have hle := hcl.card_le_chromaticNumber
    rwa [hcard] at hle

/-- Exact chromatic number for `k = 0`. -/
theorem chromaticNumber_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    (graph n 0).chromaticNumber = ((Nat.primeCounting (n / 2 ^ 0) + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · simpa using (colorable_k_zero n hn).chromaticNumber_le
  · exact chromaticNumber_lower n 0 hn

/-! ## Section 4: C3 (`plateau_scaling`, Lemma 3.2) -/

lemma factor_two_pow_odd {m : ℕ} (hm : 0 < m) :
    ∃ v u : ℕ, m = 2 ^ v * u ∧ ¬ 2 ∣ u ∧ 0 < u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h2 : 2 ∣ m
    · rcases h2 with ⟨m', rfl⟩
      have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
      rcases ih m' (by omega) hm' with ⟨v, u, heq, hodd, hu⟩
      refine ⟨v + 1, u, ?_, hodd, hu⟩
      rw [pow_succ', Nat.mul_assoc, ← heq]
    · exact ⟨0, m, by simp, h2, hm⟩

/-- C3. Colouring the nonisolated vertices of the maximal plateau graph
suffices for every size and exponent below that prime threshold. -/
theorem plateau_scaling (q K : ℕ) (prime : q.Prime) (scale : 2 ^ K * q ≤ 3 ^ K)
    (colour : ((graph (2 ^ K * q - 1) K).induce
      {x | ∃ y, (graph (2 ^ K * q - 1) K).Adj x y}).Colorable (Nat.primeCounting (q - 1) + 1))
    (n k : ℕ) (hn : 1 ≤ n) (lt : n < 2 ^ k * q) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (q - 1) + 1 : ℕ) : ℕ∞) := by
  apply SimpleGraph.Colorable.chromaticNumber_le
  classical
  rcases colour with ⟨col⟩
  set N := 2 ^ K * q - 1
  set P := Nat.primeCounting (q - 1) + 1
  have h2K_pos : 0 < 2 ^ K := pow_pos (by decide : 0 < 2) K
  have hq_pos : 1 ≤ q := prime.one_le
  have hN_pos : 1 ≤ N := by
    have h2 : 2 ≤ q := prime.two_le
    have : 2 ≤ 2 ^ K * q := by nlinarith
    omega
  have hN_add : N + 1 = 2 ^ K * q := by
    have : 1 ≤ 2 ^ K * q := Nat.mul_pos h2K_pos hq_pos
    omega
  -- Construct a colouring of `graph n k` by mapping nonisolated vertices into `I(N, K)`
  by_cases hkK : k ≤ K
  · -- Case k ≤ K: φ(x) = 2^{K - k} * (x + 1) - 1
    set s := K - k
    have h2s_pos : 0 < 2 ^ s := pow_pos (by decide : 0 < 2) s
    have hmul_lt : ∀ x : Fin n, 2 ^ s * (x.val + 1) ≤ N := by
      intro x
      have hx : x.val + 1 ≤ 2 ^ k * q - 1 := by have := x.isLt; omega
      have h1 : 2 ^ s * (x.val + 1) ≤ 2 ^ s * (2 ^ k * q - 1) := Nat.mul_le_mul_left _ hx
      have h2 : 2 ^ s * (2 ^ k * q) = 2 ^ K * q := by
        rw [← Nat.mul_assoc, ← pow_add, show s + k = K by omega]
      have h3 : 2 ^ s * (2 ^ k * q - 1) + 2 ^ s = 2 ^ K * q := by
        have hpos : 1 ≤ 2 ^ k * q := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) hq_pos
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos, h2]
      omega
    have hphi_pos : ∀ x : Fin n, 1 ≤ 2 ^ s * (x.val + 1) := fun x =>
      Nat.mul_pos h2s_pos (Nat.succ_pos x.val)
    let phi : Fin n → Fin N := fun x => ⟨2 ^ s * (x.val + 1) - 1, by
      have h1 := hmul_lt x; have h2 := hphi_pos x; omega⟩
    have hphi_val : ∀ x : Fin n, (phi x).val + 1 = 2 ^ s * (x.val + 1) := fun x => by
      dsimp only [phi]; have := hphi_pos x; omega
    have hphi_adj : ∀ x y : Fin n, (graph n k).Adj x y → (graph N K).Adj (phi x) (phi y) := by
      intro x y ⟨hne, hgcd⟩
      refine ⟨?_, ?_⟩
      · intro heq
        have h1 := congrArg (fun z : Fin N => z.val + 1) heq
        rw [hphi_val, hphi_val] at h1
        have h2 := Nat.eq_of_mul_eq_mul_left h2s_pos h1
        exact hne (Fin.ext (by omega))
      · rw [hphi_val, hphi_val, Nat.gcd_mul_left,
          omega_mul h2s_pos.ne' (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos x.val)).ne',
          omega_two_pow, hgcd]
        omega
    let f : Fin n → Fin P := fun x =>
      if h : ∃ y, (graph n k).Adj x y then
        col ⟨phi x, let ⟨y, hy⟩ := h; ⟨phi y, hphi_adj x y hy⟩⟩
      else ⟨0, Nat.succ_pos _⟩
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro x y hadj
    have hx : ∃ z, (graph n k).Adj x z := ⟨y, hadj⟩
    have hy : ∃ z, (graph n k).Adj y z := ⟨x, hadj.symm⟩
    dsimp only [f]
    rw [dite_eq_left hx, dite_eq_left hy]
    exact col.valid (hphi_adj x y hadj)
  · -- Case k > K: every nonisolated x satisfies 2^{k - K} ∣ (x + 1)
    set s := k - K
    have h2s_pos : 0 < 2 ^ s := pow_pos (by decide : 0 < 2) s
    have hdvd_noniso : ∀ x : Fin n, (∃ y, (graph n k).Adj x y) → 2 ^ s ∣ (x.val + 1) := by
      intro x ⟨y, _, hgcd⟩
      have hx_om : k ≤ (x.val + 1).primeFactorsList.length := by
        rw [← hgcd]
        exact omega_dvd_le (Nat.gcd_dvd_left _ _) (Nat.succ_ne_zero _)
      rcases factor_two_pow_odd (show 0 < x.val + 1 by omega) with ⟨v, u, hxu, hodd, hu_pos⟩
      have hom_eq : (x.val + 1).primeFactorsList.length = v + u.primeFactorsList.length := by
        rw [hxu, omega_mul (pow_pos (by decide : 0 < 2) v).ne' hu_pos.ne', omega_two_pow]
      by_cases hsv : s ≤ v
      · rw [hxu]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hsv) u
      · exfalso
        have hKu : K ≤ u.primeFactorsList.length := by omega
        have hu_ge : 3 ^ u.primeFactorsList.length ≤ u := three_pow_factors_le hu_pos hodd
        set r := u.primeFactorsList.length - K
        have h3_ge : 2 ^ r * 3 ^ K ≤ 3 ^ u.primeFactorsList.length := by
          rw [show u.primeFactorsList.length = r + K by omega, pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)
        have hvr : s ≤ v + r := by omega
        have hpow_ge : 2 ^ k * q ≤ 2 ^ (v + r) * 3 ^ K := by
          have h1 : 2 ^ s * (2 ^ K * q) ≤ 2 ^ (v + r) * 3 ^ K :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hvr) scale
          rwa [← Nat.mul_assoc, ← pow_add, show s + K = k by omega] at h1
        have hx_ge : 2 ^ (v + r) * 3 ^ K ≤ x.val + 1 := by
          rw [hxu, pow_add, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (le_trans h3_ge hu_ge)
        have hx_lt : x.val + 1 ≤ n := x.isLt
        omega
    have hdiv_lt : ∀ x : Fin n, (x.val + 1) / 2 ^ s ≤ N := by
      intro x
      have hx_lt : x.val + 1 < 2 ^ s * (2 ^ K * q) := by
        rw [← Nat.mul_assoc, ← pow_add, show s + K = k by omega]
        have := x.isLt; omega
      have hdiv : (x.val + 1) / 2 ^ s < 2 ^ K * q :=
        (Nat.div_lt_iff_lt_mul h2s_pos).mpr (by rw [Nat.mul_comm]; exact hx_lt)
      omega
    have hdiv_pos : ∀ x : Fin n, 2 ^ s ∣ (x.val + 1) → 1 ≤ (x.val + 1) / 2 ^ s := by
      intro x hdvd
      rcases hdvd with ⟨m, hm⟩
      rw [hm, Nat.mul_div_cancel_left _ h2s_pos]
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.mul_zero] at hm; omega
    let phi : Fin n → Fin N := fun x => ⟨(x.val + 1) / 2 ^ s - 1, by
      have h1 := hdiv_lt x; omega⟩
    have hphi_val : ∀ x : Fin n, 2 ^ s ∣ (x.val + 1) → (phi x).val + 1 = (x.val + 1) / 2 ^ s := by
      intro x hdvd
      dsimp only [phi]; have := hdiv_pos x hdvd; omega
    have hphi_adj : ∀ x y : Fin n, (graph n k).Adj x y → (graph N K).Adj (phi x) (phi y) := by
      intro x y hadj
      have hdx : 2 ^ s ∣ x.val + 1 := hdvd_noniso x ⟨y, hadj⟩
      have hdy : 2 ^ s ∣ y.val + 1 := hdvd_noniso y ⟨x, hadj.symm⟩
      rcases hdx with ⟨mx, hmx⟩
      rcases hdy with ⟨my, hmy⟩
      have hpx : (phi x).val + 1 = mx := by
        rw [hphi_val x ⟨mx, hmx⟩, hmx, Nat.mul_div_cancel_left _ h2s_pos]
      have hpy : (phi y).val + 1 = my := by
        rw [hphi_val y ⟨my, hmy⟩, hmy, Nat.mul_div_cancel_left _ h2s_pos]
      refine ⟨?_, ?_⟩
      · intro heq
        have h1 := congrArg (fun z : Fin N => z.val + 1) heq
        rw [hpx, hpy] at h1
        have hval : x.val + 1 = y.val + 1 := by rw [hmx, hmy, h1]
        exact hadj.1 (Fin.ext (by omega))
      · rw [hpx, hpy]
        have hgcd_eq : Nat.gcd (x.val + 1) (y.val + 1) = 2 ^ s * Nat.gcd mx my := by
          rw [hmx, hmy, Nat.gcd_mul_left]
        have hmx_pos : 0 < mx := by
          by_contra h0; have : mx = 0 := by omega
          rw [this, Nat.mul_zero] at hmx; omega
        have hg_pos : 0 < Nat.gcd mx my := Nat.gcd_pos_of_pos_left _ hmx_pos
        have hom := hadj.2
        rw [hgcd_eq, omega_mul h2s_pos.ne' hg_pos.ne', omega_two_pow] at hom
        omega
    let f : Fin n → Fin P := fun x =>
      if h : ∃ y, (graph n k).Adj x y then
        col ⟨phi x, let ⟨y, hy⟩ := h; ⟨phi y, hphi_adj x y hy⟩⟩
      else ⟨0, Nat.succ_pos _⟩
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro x y hadj
    have hx : ∃ z, (graph n k).Adj x z := ⟨y, hadj⟩
    have hy : ∃ z, (graph n k).Adj y z := ⟨x, hadj.symm⟩
    dsimp only [f]
    rw [dite_eq_left hx, dite_eq_left hy]
    exact col.valid (hphi_adj x y hadj)

end GcdOmegaGraphChromaticNumber
