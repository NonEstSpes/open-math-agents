import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Odd exponents divisible by eleven or thirteen in the residual 243 balance

The first exclusion theorem applies to both H1 and H2 in the reduction proposed in
lefttosolve2/open-math-agents#40581. Board note 89547 by aroth01 previously
excluded these cases by rational branch-and-bound. Here both follow from a
short forced chain, a successor valuation budget, and a uniform path product
bound. The path-counting and Mersenne estimates in the first namespace are
reproduced from the project's R1.H2.R1 reduction so the file runs directly
with the project's pinned mathlib. The weight estimates below are adapted
from our proof of the residual 1539 branch.

For H2 the final two theorems further exclude divisibility by 15 and by
21. The 15 case removes 7, 11, 83 and 331. It uses the 4/3 weight for 5
suggested during work on reduction 42084. The 21 case follows from three
distinct primes contributing at least four units of successor valuation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

-- new: the child function that ignores the exceptional primes (the set N).
theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

-- new: product of x / (x - c) over x = v * z^j with distinct exponents j ≥ i.
theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace Residual1539


def cap (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
def weight : ℕ → ℚ
  | 3 => 1/1
  | 7 => 96/77
  | 11 => 9/8
  | 13 => 12/11
  | 31 => 256/243
  | 43 => 33/32
  | 61 => 248/243
  | 103 => 78/77
  | 127 => 96/95
  | p => cap p

lemma cap_antitone {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) : cap k ≤ cap j := by
  have h : (2 : ℚ) ≤ j := by exact_mod_cast hj
  have g : (j : ℚ) ≤ k := by exact_mod_cast hjk
  unfold cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma wt_upper (p : ℕ) : weight p ≤ cap p := by
  unfold weight
  split <;> first | exact le_rfl | norm_num [cap]

lemma wt_lower {p : ℕ} (hp : 5 ≤ p) : 1 + 1/(p : ℚ) ≤ weight p := by
  unfold weight
  split <;> try (expose_names; first | omega | norm_num)
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast hp
  unfold cap
  rw [le_div_iff₀ (by linarith)]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  nlinarith

lemma step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hd : c ∣ p+1)
    (hdbl : 2*c ≤ p+1) : (1+1/(c : ℚ))*weight p ≤ weight c := by
  have hm (j : ℕ) (h : j ≤ p) (hj : 2 ≤ j) : weight p ≤ cap j :=
    (wt_upper _).trans (cap_antitone hj h)
  by_cases h7 : c = 7
  · subst c
    by_cases hh : p = 13
    · subst p; norm_num [weight,cap]
    have hj : 27 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 7*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 27 hj (by decide)) (show 0 ≤ 1 + 1/(7:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h11 : c = 11
  · subst c
    by_cases hh : p = 43
    · subst p; norm_num [weight,cap]
    have hj : 65 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 11*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 65 hj (by decide)) (show 0 ≤ 1 + 1/(11:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h13 : c = 13
  · subst c
    by_cases hh : p = 103
    · subst p; norm_num [weight,cap]
    have hj : 155 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 11 := by omega
      have hpval : p = 13*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 155 hj (by decide)) (show 0 ≤ 1 + 1/(13:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h31 : c = 31
  · subst c
    by_cases hh : p = 61
    · subst p; norm_num [weight,cap]
    have hj : 123 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 31*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 123 hj (by decide)) (show 0 ≤ 1 + 1/(31:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h43 : c = 43
  · subst c
    have hj : 257 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 43*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 257 hj (by decide)) (show 0 ≤ 1 + 1/(43:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h61 : c = 61
  · subst c
    have hj : 487 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 7 := by omega
      have hpval : p = 61*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 487 hj (by decide)) (show 0 ≤ 1 + 1/(61:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h103 : c = 103
  · subst c
    have hj : 617 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 103*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 617 hj (by decide)) (show 0 ≤ 1 + 1/(103:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h127 : c = 127
  · subst c
    have hj : 761 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 127*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 761 hj (by decide)) (show 0 ≤ 1 + 1/(127:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  have h3 : c ≠ 3 := by omega
  have he : weight c = cap c := by unfold weight; split <;> first | rfl | omega
  rw [he]
  apply (mul_le_mul_of_nonneg_left (wt_upper p) (show (0:ℚ) ≤ 1+1/(c:ℚ) by exact add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))).trans
  have hc' : (5 : ℚ) ≤ c := by exact_mod_cast hc
  have hd' : 2*(c : ℚ) ≤ p+1 := by exact_mod_cast hdbl
  have heq : 1+1/(c : ℚ) = (c+1)/c := by field_simp
  unfold cap
  rw [heq, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith : (0:ℚ) < c) (by linarith : (0:ℚ) < p-1)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℚ)+1) (by linarith : 0 ≤ (p:ℚ)+1-2*c)]

end Residual1539

namespace ExceptionalLeaf

theorem unique_three {Q : Finset ℕ}
    (hv : (∑ p ∈ Q, (p+1).factorization 3) = 1) :
    ∃! q : ℕ, q ∈ Q ∧ 3 ∣ q+1 := by
  classical
  have hpos : ∃ p ∈ Q, 0 < (p+1).factorization 3 := by
    by_contra! hz
    have z : (∑ p ∈ Q, (p+1).factorization 3) = 0 :=
      Finset.sum_eq_zero (fun p hp ↦ Nat.eq_zero_of_le_zero (hz p hp))
    omega
  obtain ⟨q,hq,hqpos⟩ := hpos
  have hqd : 3 ∣ q+1 := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  refine ⟨q,⟨hq,hqd⟩,?_⟩
  rintro p ⟨hp,hpd⟩
  by_contra hne
  have hppos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpd
  have Herase := Finset.sum_erase_add Q (fun x : ℕ ↦ (x+1).factorization 3) hq
  have Hle : (p+1).factorization 3 ≤ ∑ x ∈ Q.erase q, (x+1).factorization 3 :=
    Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,hp⟩)
  have heq : (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 = 1 :=
    Herase.trans hv
  have hlow : 1 + 1 ≤ (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 :=
    Nat.add_le_add (Nat.le_trans hppos Hle) hqpos
  rw [heq] at hlow
  omega

theorem classify {Q : Finset ℕ} {q : ℕ} (hq : q ∈ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ 1)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3)
    (hnon : ¬ ∃ j : ℕ, q+1 = 2^j) :
    q+1 = 3 * 2^((q+1).factorization 2) := by
  have hle : (q+1).factorization 3 ≤ 1 := by
    exact (Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) hq).trans hv
  have hz (r : ℕ) (h2 : r ≠ 2) (h3 : r ≠ 3) : (q+1).factorization r = 0 := by
    by_cases hp : r.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ (hprimes r hp hd).elim h2 h3)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  have hs : (q+1).factorization 3 = 1 := by
    by_contra hne
    have h0 : (q+1).factorization 3 = 0 := by omega
    apply hnon
    refine ⟨(q+1).factorization 2, Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (pow_ne_zero _ (by decide : 2 ≠ 0)) ?_⟩
    intro r
    rw [Nat.prime_two.factorization_pow]
    by_cases hr : r=2
    · subst r; simp
    · by_cases h3 : r=3
      · subst r; simpa using h0
      · simpa [hr,Ne.symm hr] using hz r hr h3
  apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (by positivity)
  intro r
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) (pow_ne_zero _ (by decide : 2 ≠ 0)),
    Nat.prime_three.factorization,Nat.prime_two.factorization_pow,Finsupp.add_apply]
  by_cases h2 : r=2
  · subst r; simp
  by_cases h3 : r=3
  · subst r; simpa using hs
  simpa [h2,h3,Ne.symm h2,Ne.symm h3] using hz r h2 h3

theorem eleven_or_large {q j : ℕ} (h2 : q ≠ 2) (h5 : q ≠ 5) (h23 : q ≠ 23)
    (h : q+1 = 3*2^j) : q = 11 ∨ 47 ≤ q := by
  by_cases hj : 4 ≤ j
  · have hl : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    omega
  · interval_cases j <;> norm_num at h <;> omega

end ExceptionalLeaf

namespace ExceptionalLeaf
open Residual1539

theorem leaf_product {Q E : Finset ℕ} (hsub : E ⊆ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ 1)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ))
    (hfac : ∀ q ∈ E, ∀ c : ℕ, c.Prime → c ∣ q+1 → c = 2 ∨ c = 3)
    (hnon : ∀ q ∈ E, ¬ ∃ j : ℕ, q+1 = 2^j) :
    (∏ q ∈ E, weight q) ≤ max (weight 11) (48/46 : ℚ) := by
  classical
  by_cases h : E.Nonempty
  · obtain ⟨q,hq⟩ := h
    have hc := classify (hsub hq) hv (hfac q hq) (hnon q hq)
    have hd : 3 ∣ q+1 := by rw [hc]; exact dvd_mul_right .. 
    have hpos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
    have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) (hsub hq)
    obtain ⟨p,hp,hu⟩ := unique_three (Q := Q) (Nat.le_antisymm hv (hpos.trans_le hle))
    have heq (r : ℕ) (hr : r ∈ E) : r = p := by
      have hh := classify (hsub hr) hv (hfac r hr) (hnon r hr)
      exact hu _ ⟨hsub hr,⟨_,hh⟩⟩
    have hsingle : E = {q} := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_singleton.mpr ((heq x hx).trans (heq q hq).symm)
      · rintro hx
        exact (Finset.mem_singleton.mp hx) ▸ hq
    rw [hsingle,Finset.prod_singleton]
    have hq' := (hQ q (hsub hq)).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hq'
    rcases eleven_or_large hq'.1 hq'.2.2.1 hq'.2.2.2.2.1
      (classify (hsub hq) hv (hfac q hq) (hnon q hq)) with h11 | h47
    · rw [h11]; exact le_max_left _ _
    · apply le_trans ((wt_upper _).trans (cap_antitone (j := 47) (by decide) h47))
      apply le_trans _ (le_max_right _ _)
      norm_num [cap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty]
    exact le_trans (by norm_num : (1:ℚ) ≤ 48/46) (le_max_right _ _)

end ExceptionalLeaf

namespace Residual1539

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem residual_paths (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 5, 19, 23, 137, 547} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 7 * weight 31 * weight 127 * (2048 / 2047)) *
        max (weight 11) (48 / 46 : ℚ) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  have pos {p} (hp : p ∈ Q) : 0 < weight p := by
    have hx := wt_lower (hbig hp)
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, weight q := by
    apply path_bound g weight Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wt_lower (hbig hp)
    · exact fun p hp hc ↦ step (hbig hc) (hQ p hp).1 (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound weight M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), wt_upper q⟩)
    (by norm_num [weight])
  have hE := ExceptionalLeaf.leaf_product (heL.trans hL) hv hQ
    (fun q hq ↦ hfac (heL hq)) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
  have hsplit : (∏ q ∈ M, weight q) * (∏ q ∈ E, weight q) = ∏ q ∈ L, weight q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) weight
  rw [show weight 3 = 1 by norm_num [weight], one_mul] at hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hM hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [weight])
end Residual1539

namespace Residual243
open Finset
theorem balance {a b : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (c : ℕ) (hc : c.Prime) (hc5 : 5 ≤ c)
    (hE : (2 ^ a + 1) * (∏ p ∈ Q, (p+1)) = 2 ^ b * 243 * (∏ p ∈ Q, p)) :
    (2 ^ a + 1).factorization c + (∑ p ∈ Q, (p+1).factorization c) =
      (if c ∈ Q then 1 else 0) := by
  classical
  have hpQ : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp ↦ (hQ p hp).pos)
  have hsQ : 0 < ∏ p ∈ Q, (p+1) := Finset.prod_pos (fun p _ ↦ Nat.succ_pos p)
  have h2 : ((2:ℕ)^b).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_pow h)
    omega
  have h243 : (243 : ℕ).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [show (243:ℕ)=3^5 by decide]
    intro h
    have := Nat.le_of_dvd (by decide : 0<3) (hc.dvd_of_dvd_pow h)
    omega
  have hprod : (∏ p ∈ Q, p).factorization c = if c ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp ↦ (hQ p hp).ne_zero)]
    calc (∑ p ∈ Q, p.factorization c) = ∑ p ∈ Q, (if p = c then 1 else 0) := by
           apply Finset.sum_congr rfl
           intro p hp
           rw [(hQ p hp).factorization, Finsupp.single_apply]
         _ = _ := by simp
  have he := congrArg (fun n : ℕ ↦ n.factorization c) hE
  change ((2 ^ a + 1) * (∏ p ∈ Q, (p+1))).factorization c =
    (2 ^ b * 243 * (∏ p ∈ Q, p)).factorization c at he
  rw [Nat.factorization_mul (a := 2^a + 1) (by positivity) hsQ.ne',
      Nat.factorization_mul (a := 2^b * 243) (by positivity) hpQ.ne',
      Nat.factorization_mul (a := 2^b) (b := 243) (by positivity) (by decide)] at he
  simpa only [Finsupp.add_apply, h2, h243, hprod, zero_add,
    Nat.factorization_prod_apply (g := fun p : ℕ ↦ p+1) (fun p _ ↦ Nat.succ_ne_zero p)] using he

theorem closure {a b : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q := by
  intro c hc hc5 q hq hd
  have hb := balance hQ c hc hc5 hE
  have hpos : 0 < (q+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  have hle : (q+1).factorization c ≤ ∑ p ∈ Q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) hq
  have hmem : c ∈ Q := by
    by_contra h
    rw [if_neg h] at hb
    omega
  rw [if_pos hmem] at hb
  refine ⟨hmem, ?_⟩
  intro r hr hrd
  by_contra hne
  have hrpos : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) hrd
  have hrle : (r+1).factorization c ≤ ∑ p ∈ Q.erase q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hsplit := Finset.sum_erase_add Q (fun p : ℕ ↦ (p+1).factorization c) hq
  omega

theorem seed {a b c : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hc : c.Prime) (hc5 : 5 ≤ c) (hd : c ∣ 2^a+1) :
    c ∈ Q ∧ ∀ r ∈ Q, ¬ c ∣ r+1 := by
  have hv := balance hQ c hc hc5 hE
  have hpos : 0 < (2^a+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hm : c ∈ Q := by by_contra h; rw [if_neg h] at hv; omega
  refine ⟨hm,?_⟩
  rw [if_pos hm] at hv
  intro r hr h
  have hpos' : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) h
  have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization c)
    (fun _ _ ↦ Nat.zero_le _) hr
  omega

end Residual243

namespace Residual243
open Finset

theorem product_contradiction {Q : Finset ℕ} {b : ℕ}
    (hb : 4 ≤ b) (hQ : ∀ p ∈ Q, 0 < p)
    (hprod : ∏ p ∈ Q, (1+1/(p:ℚ)) ≤ 1893/1000)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) : False := by
  have hratio : (∏ p ∈ Q, (1+1/(p:ℚ))) =
      (∏ p ∈ Q, ((p:ℚ)+1)) / ∏ p ∈ Q, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : (0:ℚ) < p := by exact_mod_cast hQ p h
    field_simp
  rw [hratio, div_le_iff₀ (Finset.prod_pos fun p h => by exact_mod_cast hQ p h)] at hprod
  have hE' : ((2:ℚ)^(b+7)+1) * (∏ p ∈ Q, ((p:ℚ)+1)) =
      2^b * 243 * (∏ p ∈ Q, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hE
  have hp : 0 < ∏ p ∈ Q, (p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hQ p h
  have hz : (2:ℚ)^4 ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb
  have hr : (2:ℚ)^(b+7)+1 ≤ (2049/16)*2^b := by rw [pow_add]; norm_num at hz ⊢; linarith
  have hf : (0:ℚ) ≤ ∏ p ∈ Q, ((p:ℚ)+1) := Finset.prod_nonneg fun p _ => by positivity
  have h₁ := mul_le_mul_of_nonneg_right hr hf
  have h₂ := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2049/16:ℚ)*2^b by positivity)
  have h₃ := mul_pos (show 0 < (2:ℚ)^b by positivity) hp
  linarith

private theorem strip {Q F : Finset ℕ} {b : ℕ} (hb : 4 ≤ b)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (sub : F ⊆ Q) (h5 : 5 ∈ F) (h19 : 19 ∈ F)
    (cost : 3 ≤ ∑ p ∈ F, (p+1).factorization 3)
    (ratio : ∏ p ∈ F, (1+1/(p:ℚ)) ≤ 1266/1000)
    (taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1) : False := by
  classical
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs ⊢
    exact ⟨h,hs.1,hs.2.1,fun e => hf (e ▸ h5),fun e => hf (e ▸ h19),hs.2.2⟩
  have budget : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_paths R hR budget (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun s hs hsd => (hc c hp h5 r (qr hr) hd).2 s (qr hs) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 299/200 :=
    rp.trans (by norm_num [Residual1539.weight])
  apply product_contradiction hb (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)


/-- For odd exponents on the residual 243 balance, neither 11 nor 13
can divide the exponent. This uses only an upper bound of four on the
total three-adic valuation of the successors. -/
theorem exclude_eleven_thirteen {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7))
    (hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 11 ∣ b+7 ∧ ¬ 13 ∣ b+7 := by
  have pr := fun p hp => (hQ p hp).1
  have hc := closure pr hE
  have lift {d c : ℕ} (hseed : c ∣ 2^d+1) (hd : d ∣ b+7) : c ∣ 2^(b+7)+1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk] at ha ⊢
    rw [pow_mul]
    exact hseed.trans (by simpa only [one_pow] using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2^d) 1)
  have lower {d : ℕ} (h : d ∣ b+7) : d ≤ b+7 := Nat.le_of_dvd (by omega) h
  have val5 : 1 ≤ (5+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have val683 : 2 ≤ (683+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  constructor
  · intro h11
    have hs := lift (d:=11) (c:=683) (by decide) h11
    have hp := (seed pr hE (by norm_num : Nat.Prime 683) (by decide) hs).1
    have h19 := (hc 19 (by decide) (by decide) 683 hp (by decide)).1
    have h5 := (hc 5 (by decide) (by decide) 19 h19 (by decide)).1
    have lo := lower h11
    apply strip (F:={5,19,683}) (by omega) hQ hE hfour (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
      (by decide) (by decide)
      (by norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at val5 val683 ⊢ <;> omega)
      (by norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton])
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact Or.inr ⟨19,by decide,by decide⟩
    · exact Or.inr ⟨683,by decide,by decide⟩
    · exact Or.inl hs
  · intro h13
    have hs := lift (d:=13) (c:=2731) (by decide) h13
    have hp := (seed pr hE (by norm_num : Nat.Prime 2731) (by decide) hs).1
    have h683 := (hc 683 (by norm_num) (by decide) 2731 hp (by decide)).1
    have h19 := (hc 19 (by decide) (by decide) 683 h683 (by decide)).1
    have h5 := (hc 5 (by decide) (by decide) 19 h19 (by decide)).1
    have lo := lower h13
    apply strip (F:={5,19,683,2731}) (by omega) hQ hE hfour (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      (by decide) (by decide)
      (by norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at val5 val683 ⊢ <;> omega)
      (by norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton])
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨19,by decide,by decide⟩
    · exact Or.inr ⟨683,by decide,by decide⟩
    · exact Or.inr ⟨2731,by decide,by decide⟩
    · exact Or.inl hs
end Residual243
#print axioms Residual243.exclude_eleven_thirteen

namespace Residual1539
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem residual_fifteen (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 7} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 31 * weight 127 * (2048 / 2047)) * (4/3) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  let w := fun x : ℕ => if x = 5 then (4/3 : ℚ) else if x = 7 then 1 else weight x
  have wold (x : ℕ) : w x ≤ weight x := by
    by_cases h : x=5
    · subst x; norm_num [w,weight,cap]
    by_cases h' : x=7
    · subst x; norm_num [w,weight]
    simp [w,h,h']
  have wlow {x} (hx : x ∈ Q) : 1+1/(x:ℚ) ≤ w x := by
    have h7 : x ≠ 7 := fun h => (hQ x hx).2 (by simp [h])
    by_cases h : x=5
    · subst x; norm_num [w]
    simpa [w,h,h7] using wt_lower (hbig hx)
  have wstep {q c} (hq : q ∈ Q) (hc : c ∈ Q) (hd : c ∣ q+1) (dbl : 2*c ≤ q+1) :
      (1+1/(c:ℚ))*w q ≤ w c := by
    have h7 : c ≠ 7 := fun h => (hQ c hc).2 (by simp [h])
    by_cases h5 : c=5
    · subst c
      have bound : 19 ≤ q := by
        by_contra! h
        have hp := (hQ q hq).1
        interval_cases q <;> first | omega | (norm_num at hp; done) | (norm_num at hd; done)
      have h := (wold q).trans ((wt_upper q).trans (cap_antitone (by decide : 2 ≤ 19) bound))
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/5)).trans (by norm_num [w,cap])
    calc
      _ ≤ (1+1/(c:ℚ))*weight q := mul_le_mul_of_nonneg_left (wold q) (by positivity)
      _ ≤ weight c := step (hbig hc) (hQ q hq).1 hd dbl
      _ = _ := by simp [w,h5,h7]
  have pos {p} (hp : p ∈ Q) : 0 < w p := by
    have hx := wlow hp
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, w q := by
    apply path_bound g w Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wlow hp
    · exact fun p hp hc ↦ wstep hp hc (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound w M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), (wold q).trans (wt_upper q)⟩)
    (by norm_num [w,weight])
  have hE : (∏ q ∈ E, w q) ≤ 4/3 := by
    by_cases hn : E.Nonempty
    · obtain ⟨q,hq⟩ := hn
      have tr (x : ℕ) (hx : x ∈ E) : 3 ∣ x+1 := by
        have e := ExceptionalLeaf.classify (hL (heL hx)) hv (hfac (heL hx)) (Finset.mem_filter.mp hx).2
        rw [e]; exact dvd_mul_right ..
      have val := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (tr q hq)
      have le := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) (hL (heL hq))
      obtain ⟨u,_,hu⟩ := ExceptionalLeaf.unique_three (Q:=Q) (Nat.le_antisymm hv (by exact val.trans_le le))
      have uniq (x : ℕ) (hx : x ∈ E) := hu x ⟨hL (heL hx),tr x hx⟩
      have eq : E = {q} := by
        ext x
        constructor
        · intro hx; exact Finset.mem_singleton.mpr ((uniq x hx).trans (uniq q hq).symm)
        · intro hx; exact Finset.mem_singleton.mp hx ▸ hq
      rw [eq,Finset.prod_singleton]
      by_cases h5 : q=5
      · subst q; norm_num [w]
      have hlo := hbig (hL (heL hq))
      have hp := (hQ q (hL (heL hq))).1
      have seven : 7 ≤ q := by
        by_contra! h
        have : q=6 := by omega
        subst q; norm_num at hp
      exact ((wold q).trans ((wt_upper q).trans (cap_antitone (by decide : 2 ≤ 7) seven))).trans (by norm_num [cap])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.prod_empty]; norm_num
  have hsplit : (∏ q ∈ M, w q) * (∏ q ∈ E, w q) = ∏ q ∈ L, w q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) w
  have hMb : (∏ q ∈ M, w q) ≤ weight 31 * weight 127 * (2048/2047) := by
    simpa [w,weight] using hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hMb hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [w,weight])
end Residual1539

namespace Residual243
open Finset
theorem exclude_fifteen {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 15 ∣ b+7 := by
  classical
  intro hd
  have lo : 15 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^15+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^15) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs11 := lift 11 (by decide)
  have hs331 := lift 331 (by decide)
  have h11 := (seed prime hE (by norm_num : Nat.Prime 11) (by decide) hs11).1
  have h331 := (seed prime hE (by norm_num : Nat.Prime 331) (by decide) hs331).1
  have h83 := (hc 83 (by norm_num) (by decide) 331 h331 (by decide)).1
  have h7 := (hc 7 (by norm_num) (by decide) 83 h83 (by decide)).1
  let F : Finset ℕ := {7,11,83,331}
  have sub : F ⊆ Q := by intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1 := by
    intro c h
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨83,by decide,by decide⟩
    · exact Or.inl hs11
    · exact Or.inr ⟨331,by decide,by decide⟩
    · exact Or.inl hs331
  have p11 : 1 ≤ (11+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p83 : 1 ≤ (83+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have cost : 2 ≤ ∑ p ∈ F, (p+1).factorization 3 := by
    norm_num [F,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at p11 p83 ⊢
    omega
  have ratio : (∏ p ∈ F, (1+1/(p:ℚ))) ≤ 127/100 := by
    norm_num [F,Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton]
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,7} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hs hf ⊢
    exact ⟨h,hs.1,hs.2.1,hf.1⟩
  have left : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_fifteen R hR left (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun q hq hsd => (hc c hp h5 r (qr hr) hd).2 q (qr hq) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 143/100 := rp.trans (by norm_num [Residual1539.weight])
  apply product_contradiction (by omega) (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)
end Residual243
#print axioms Residual243.exclude_fifteen

namespace Residual243
theorem exclude_twentyone {Q : Finset ℕ} {b : ℕ}
    (prime : ∀ p ∈ Q, p.Prime) (ha : Odd (b+7))
    (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 3)
    (E : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 21 ∣ b+7 := by
  classical
  rintro ⟨k,hk⟩
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^21+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^21) 1)
  have hc := closure prime E
  have h43 := (seed prime E (by norm_num : Nat.Prime 43) (by decide) (lift 43 (by decide))).1
  have h5419 := (seed prime E (by norm_num : Nat.Prime 5419) (by decide) (lift 5419 (by decide))).1
  have h11 := (hc 11 (by decide) (by decide) 43 h43 (by decide)).1
  have h5 := (hc 5 (by decide) (by decide) 5419 h5419 (by decide)).1
  have h271 := (hc 271 (by norm_num) (by decide) 5419 h5419 (by decide)).1
  have h17 := (hc 17 (by decide) (by decide) 271 h271 (by decide)).1
  have sub : ({5,11,17} : Finset ℕ) ⊆ Q := by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) sub (by intros; omega)
  have p5 : 1 ≤ (5+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p11 : 1 ≤ (11+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p17 : 2 ≤ (17+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at le p5 p11 p17
  omega
end Residual243
#print axioms Residual243.exclude_twentyone

namespace ResidualSeventeen
open Finset Residual243
private theorem impossible {Q : Finset ℕ} {b : ℕ}
    (hb : 4 ≤ b) (hQ : ∀ p ∈ Q, 0 < p)
    (hprod : ∏ p ∈ Q, (1+1/(p:ℚ)) ≤ 1893/1000)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) : False := by
  have hratio : (∏ p ∈ Q, (1+1/(p:ℚ))) =
      (∏ p ∈ Q, ((p:ℚ)+1)) / ∏ p ∈ Q, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : (0:ℚ) < p := by exact_mod_cast hQ p h
    field_simp
  rw [hratio, div_le_iff₀ (Finset.prod_pos fun p h => by exact_mod_cast hQ p h)] at hprod
  have hE' : ((2:ℚ)^(b+7)+1) * (∏ p ∈ Q, ((p:ℚ)+1)) =
      2^b * 243 * (∏ p ∈ Q, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hE
  have hp : 0 < ∏ p ∈ Q, (p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hQ p h
  have hz : (2:ℚ)^4 ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb
  have hr : (2:ℚ)^(b+7)+1 ≤ (2049/16)*2^b := by rw [pow_add]; norm_num at hz ⊢; linarith
  have hf : (0:ℚ) ≤ ∏ p ∈ Q, ((p:ℚ)+1) := Finset.prod_nonneg fun p _ => by positivity
  have h₁ := mul_le_mul_of_nonneg_right hr hf
  have h₂ := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2049/16:ℚ)*2^b by positivity)
  have h₃ := mul_pos (show 0 < (2:ℚ)^b by positivity) hp
  linarith

private theorem strip {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (lo : 17 ≤ b+7) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    {F : Finset ℕ} (h7 : 7∈F) (sub : F ⊆ Q)
    (taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1)
    (cost : 3 ≤ ∑ p ∈ F, (p+1).factorization 3)
    (ratio : (∏ p ∈ F, (1+1/(p:ℚ))) ≤ 127/100) : False := by
  classical
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,7} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs ⊢
    exact ⟨h,hs.1,hs.2.1,fun e => hf (e ▸ h7)⟩
  have left : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_fifteen R hR left (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun q hq hsd => (hc c hp h5 r (qr hr) hd).2 q (qr hq) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 143/100 := rp.trans (by norm_num [Residual1539.weight])
  apply impossible (by omega) (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)
theorem exclude_17 {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 17 ∣ b+7 := by
  classical
  intro hd
  have lo : 17 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^17+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^17) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs := lift 43691 (by decide)
  have h43691 := (seed prime hE (by norm_num : Nat.Prime 43691) (by decide) hs).1
  have h11 := (hc 11 (by norm_num) (by decide) 43691 h43691 (by decide)).1
  have h331 := (hc 331 (by norm_num) (by decide) 43691 h43691 (by decide)).1
  have h83 := (hc 83 (by norm_num) (by decide) 331 h331 (by decide)).1
  have h7 := (hc 7 (by norm_num) (by decide) 83 h83 (by decide)).1
  let F : Finset ℕ := {43691,11,331,83,7}
  apply strip hQ (by omega) budget hE (F:=F) (by decide)
  · intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl hs
    · exact Or.inr ⟨43691,by decide,by decide⟩
    · exact Or.inr ⟨43691,by decide,by decide⟩
    · exact Or.inr ⟨331,by decide,by decide⟩
    · exact Or.inr ⟨83,by decide,by decide⟩
  · have v (p : ℕ) (h : 3∣p+1) := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) h
    have hval11 := v 11 (by decide)
    have hval83 := v 83 (by decide)
    have hval43691 := v 43691 (by decide)
    norm_num [F,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at hval11 hval83 hval43691 ⊢ <;> omega
  · norm_num [F,Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton]
theorem exclude_19 {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 19 ∣ b+7 := by
  classical
  intro hd
  have lo : 19 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^19+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^19) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs := lift 174763 (by decide)
  have h174763 := (seed prime hE (by norm_num : Nat.Prime 174763) (by decide) hs).1
  have h43691 := (hc 43691 (by norm_num) (by decide) 174763 h174763 (by decide)).1
  have h11 := (hc 11 (by norm_num) (by decide) 43691 h43691 (by decide)).1
  have h331 := (hc 331 (by norm_num) (by decide) 43691 h43691 (by decide)).1
  have h83 := (hc 83 (by norm_num) (by decide) 331 h331 (by decide)).1
  have h7 := (hc 7 (by norm_num) (by decide) 83 h83 (by decide)).1
  let F : Finset ℕ := {174763,43691,11,331,83,7}
  apply strip hQ (by omega) budget hE (F:=F) (by decide)
  · intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl hs
    · exact Or.inr ⟨174763,by decide,by decide⟩
    · exact Or.inr ⟨43691,by decide,by decide⟩
    · exact Or.inr ⟨43691,by decide,by decide⟩
    · exact Or.inr ⟨331,by decide,by decide⟩
    · exact Or.inr ⟨83,by decide,by decide⟩
  · have v (p : ℕ) (h : 3∣p+1) := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) h
    have hval11 := v 11 (by decide)
    have hval83 := v 83 (by decide)
    have hval43691 := v 43691 (by decide)
    norm_num [F,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at hval11 hval83 hval43691 ⊢ <;> omega
  · norm_num [F,Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton]
theorem exclude_23 {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 23 ∣ b+7 := by
  classical
  intro hd
  have lo : 23 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^23+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^23) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs := lift 2796203 (by decide)
  have h2796203 := (seed prime hE (by norm_num : Nat.Prime 2796203) (by decide) hs).1
  have h43 := (hc 43 (by norm_num) (by decide) 2796203 h2796203 (by decide)).1
  have h11 := (hc 11 (by norm_num) (by decide) 43 h43 (by decide)).1
  have h5419 := (hc 5419 (by norm_num) (by decide) 2796203 h2796203 (by decide)).1
  have h5 := (hc 5 (by norm_num) (by decide) 5419 h5419 (by decide)).1
  have h271 := (hc 271 (by norm_num) (by decide) 5419 h5419 (by decide)).1
  have h17 := (hc 17 (by norm_num) (by decide) 271 h271 (by decide)).1
  let F : Finset ℕ := {5,11,17,2796203}
  have sub : F ⊆ Q := by intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) sub (by intros; omega)
  have v5 : 1 ≤ (5+1:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have v11 : 1 ≤ (11+1:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have v17 : 2 ≤ (17+1:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have v2796203 : 1 ≤ (2796203+1:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  norm_num [F,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at le v5 v11 v17 v2796203
  omega
theorem exclude_29 {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 29 ∣ b+7 := by
  classical
  intro hd
  have lo : 29 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^29+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^29) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs := lift 3033169 (by decide)
  have h3033169 := (seed prime hE (by norm_num : Nat.Prime 3033169) (by decide) hs).1
  have h43331 := (hc 43331 (by norm_num) (by decide) 3033169 h3033169 (by decide)).1
  have h23 := (hc 23 (by norm_num) (by decide) 43331 h43331 (by decide)).1
  exact (hQ 23 h23).2 (by decide)
set_option maxRecDepth 65536 in
theorem exclude_31 {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 31 ∣ b+7 := by
  classical
  intro hd
  have lo : 31 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^31+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^31) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs := lift 715827883 (by decide)
  have h715827883 := (seed prime hE (by norm_num : Nat.Prime 715827883) (by decide) hs).1
  have h3033169 := (hc 3033169 (by norm_num) (by decide) 715827883 h715827883 (by decide)).1
  have h43331 := (hc 43331 (by norm_num) (by decide) 3033169 h3033169 (by decide)).1
  have h23 := (hc 23 (by norm_num) (by decide) 43331 h43331 (by decide)).1
  exact (hQ 23 h23).2 (by decide)
end ResidualSeventeen
#print axioms ResidualSeventeen.exclude_17
#print axioms ResidualSeventeen.exclude_19
#print axioms ResidualSeventeen.exclude_23
#print axioms ResidualSeventeen.exclude_29
#print axioms ResidualSeventeen.exclude_31

namespace ResidualSmooth
open Finset
-- Lucas primality certificate from the upstream Erdos1052 reduction.
theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_4363953127297 : Nat.Prime 4363953127297 := by
  refine lucas_primality 4363953127297 (5 : ZMod 4363953127297) ?_ (fun q hq hd => ?_)
  · rw [show 4363953127297 - 1 = 4363953127296 from by norm_num]
    reduce_mod_char
  · have e : 4363953127297 - 1 = [2 ^ 7, 3 ^ 1, 7 ^ 2, 127 ^ 1, 337 ^ 1, 5419 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 2 = 2181976563648 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 2181976563648 = ((4363953127296 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 3 = 1454651042432 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 1454651042432 = ((3735730723197 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 7 = 623421875328 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 623421875328 = ((4329593388929 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 127 = 34361835648 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 34361835648 = ((741582913463 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 337 = 12949415808 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 12949415808 = ((551396850060 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 5419 = 805305984 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 805305984 = ((603965658536 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem no25 {Q : Finset ℕ} {a b : ℕ} (ha : Odd a) (hQ : ∀ p∈Q,p.Prime)
    (hE : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : ¬25∣a := by
  rintro ⟨k,hk⟩
  have hprod : Odd (25*k) := hk ▸ ha
  have odd := (Nat.odd_mul.mp hprod).2
  have hit : 4051∣2^a+1 := by
    rw [hk,pow_mul]
    exact (by decide : 4051∣2^25+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^25) 1)
  have h4051 := (Residual243.seed hQ hE (by norm_num1 : Nat.Prime 4051) (by decide) hit).1
  have h1013 := (Residual243.closure hQ hE 1013 (by norm_num1) (by decide) 4051 h4051 (by decide)).1
  have sum := single_le_sum (f:=fun p : ℕ => (p+1).factorization 13) (fun _ _ => Nat.zero_le _) h1013
  have val := ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization (by decide : (1013+1:ℕ)≠0)).mp (by decide : 13^2∣1013+1)
  change 2 ≤ (1013+1:ℕ).factorization 13 at val
  have h := Residual243.balance hQ 13 (by decide) (by decide) hE
  split_ifs at h <;> omega

end ResidualSmooth
namespace ResidualSmooth
open Finset
theorem no49 {Q : Finset ℕ} {a b : ℕ} (ha : Odd a) (hQ : ∀ p∈Q,p.Prime)
    (hE : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : ¬49∣a := by
  rintro ⟨k,hk⟩
  have odd := (Nat.odd_mul.mp (hk ▸ ha : Odd (49*k))).2
  have hit : 4363953127297∣2^a+1 := by
    rw [hk,pow_mul]
    exact (by decide : 4363953127297∣2^49+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^49) 1)
  have hm := (Residual243.seed hQ hE prime_4363953127297 (by decide) hit).1
  have sum := single_le_sum (f:=fun p : ℕ => (p+1).factorization 19) (fun _ _ => Nat.zero_le _) hm
  have val := ((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization (by decide : (4363953127297+1:ℕ)≠0)).mp (by decide : 19^2∣4363953127297+1)
  change 2 ≤ (4363953127297+1:ℕ).factorization 19 at val
  have h := Residual243.balance hQ 19 (by decide) (by decide) hE
  split_ifs at h <;> omega

theorem large_prime {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (h3 : (b+7).factorization 3=0)
    (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (E : (2^(b+7)+1)*(∏ p ∈ Q, (p+1))=2^b*243*(∏ p ∈ Q,p))
    (large : 35 < b+7) : ∃ r : ℕ, r.Prime ∧ r ∣ b+7 ∧ 37 ≤ r := by
  by_contra! fail
  obtain ⟨n11,n13⟩ := Residual243.exclude_eleven_thirteen hQ ha budget E
  have n17 := ResidualSeventeen.exclude_17 hQ ha budget E
  have n19 := ResidualSeventeen.exclude_19 hQ ha budget E
  have n23 := ResidualSeventeen.exclude_23 hQ ha budget E
  have n29 := ResidualSeventeen.exclude_29 hQ ha budget E
  have n31 := ResidualSeventeen.exclude_31 hQ ha budget E
  have n25 := no25 ha (fun p hp => (hQ p hp).1) E
  have n49 := no49 ha (fun p hp => (hQ p hp).1) E
  have bound : b+7 ∣ 35 := by
    apply (Nat.factorization_le_iff_dvd (by omega) (by decide : 35≠0)).mp
    intro r
    by_cases prime : r.Prime
    · by_cases dvd : r ∣ b+7
      · have small := fail r prime dvd
        have options : ∀ q : Fin 37, q.val.Prime → q.val ∈ ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ) := by decide
        have choices := options ⟨r,by omega⟩ prime
        simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
        rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (ha.not_two_dvd_nat dvd)
        · simp [h3]
        · have v : (b+7).factorization 5 < 2 := by
            by_contra! hv
            exact n25 (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by omega)).mpr hv)
          have lhs : 1 ≤ (35:ℕ).factorization 5 := Nat.Prime.factorization_pos_of_dvd (by decide) (by decide) (by decide)
          omega
        · have v : (b+7).factorization 7 < 2 := by
            by_contra! hv
            exact n49 (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization (by omega)).mpr hv)
          have lhs : 1 ≤ (35:ℕ).factorization 7 := Nat.Prime.factorization_pos_of_dvd (by decide) (by decide) (by decide)
          omega
        all_goals contradiction
      · simp [Nat.factorization_eq_zero_of_not_dvd dvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
  exact (Nat.not_le_of_lt large) (Nat.le_of_dvd (by decide) bound)
end ResidualSmooth
#print axioms ResidualSmooth.large_prime
