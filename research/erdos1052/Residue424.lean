import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

end Erdos1052
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert2690041 : Nat.Prime 2690041 := by
  let n := 2690041
  apply lucas_primality n (11 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^3*3*5*29*773 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 773)] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert212312431 : Nat.Prime 212312431 := by
  let n := 212312431
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*3^2*5*11*214457 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 214457)] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert20597041 : Nat.Prime 20597041 := by
  let n := 20597041
  apply lucas_primality n (7 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^4*3^2*5*28607 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 28607)] at hd
  rcases hd with (((h|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert7070469846317 : Nat.Prime 7070469846317 := by
  let n := 7070469846317
  apply lucas_primality n (2 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^2*85819*20597041 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 85819),
    Nat.prime_dvd_prime_iff_eq hp cert20597041] at hd
  rcases hd with ((h|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert2054113 : Nat.Prime 2054113 := by
  let n := 2054113
  apply lucas_primality n (5 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^5*3*21397 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 21397)] at hd
  rcases hd with ((h|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert24649357 : Nat.Prime 24649357 := by
  let n := 24649357
  apply lucas_primality n (2 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^2*3*2054113 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp cert2054113] at hd
  rcases hd with ((h|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert601209015715120237651 : Nat.Prime 601209015715120237651 := by
  let n := 601209015715120237651
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*3^2*5^2*127*659*647617*24649357 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 127),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 659),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 647617),
    Nat.prime_dvd_prime_iff_eq hp cert24649357] at hd
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  let n := 4664179543917902803696459
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*3^2*431*601209015715120237651 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 431),
    Nat.prime_dvd_prime_iff_eq hp cert601209015715120237651] at hd
  rcases hd with (((h|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert59593691 : Nat.Prime 59593691 := by
  let n := 59593691
  apply lucas_primality n (2 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*5*13*19*23*1049 := by decide
  rw [decomp] at hd
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1049)] at hd
  rcases hd with (((((h|h)|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert4382485688481880477 : Nat.Prime 4382485688481880477 := by
  let n := 4382485688481880477
  apply lucas_primality n (5 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^2*3*7^3*47*97*3919*59593691 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 97),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3919),
    Nat.prime_dvd_prime_iff_eq hp cert59593691] at hd
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  let n := 6542463879821190980177083
  apply lucas_primality n (2 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*3^2*197*421*4382485688481880477 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 197),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 421),
    Nat.prime_dvd_prime_iff_eq hp cert4382485688481880477] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  let n := 143934205356066201563895827
  apply lucas_primality n (2 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*11*6542463879821190980177083 := by decide
  rw [decomp] at hd
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp cert6542463879821190980177083] at hd
  rcases hd with ((h|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert2371351 : Nat.Prime 2371351 := by
  let n := 2371351
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*3*5^2*15809 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 15809)] at hd
  rcases hd with (((h|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert205719441953 : Nat.Prime 205719441953 := by
  let n := 205719441953
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^5*2711*2371351 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2711),
    Nat.prime_dvd_prime_iff_eq hp cert2371351] at hd
  rcases hd with ((h|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert30237091 : Nat.Prime 30237091 := by
  let n := 30237091
  apply lucas_primality n (2 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2*3*5*13*31*41*61 := by decide
  rw [decomp] at hd
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 61)] at hd
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert195748758767437 : Nat.Prime 195748758767437 := by
  let n := 195748758767437
  apply lucas_primality n (5 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^2*3*7*77069*30237091 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 77069),
    Nat.prime_dvd_prime_iff_eq hp cert30237091] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  let n := 248411481702484405280107514962673
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^4*31*12437*205719441953*195748758767437 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 12437),
    Nat.prime_dvd_prime_iff_eq hp cert205719441953,
    Nat.prime_dvd_prime_iff_eq hp cert195748758767437] at hd
  rcases hd with ((((h|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  let n := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^3*7*5527*7070469846317*4664179543917902803696459*143934205356066201563895827*248411481702484405280107514962673 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5527),
    Nat.prime_dvd_prime_iff_eq hp cert7070469846317,
    Nat.prime_dvd_prime_iff_eq hp cert4664179543917902803696459,
    Nat.prime_dvd_prime_iff_eq hp cert143934205356066201563895827,
    Nat.prime_dvd_prime_iff_eq hp cert248411481702484405280107514962673] at hd
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private lemma cert99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  let n := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
  apply lucas_primality n (3 : ZMod n)
  · change npowRecAuto _ _ = _
    rw [npowRec_eq_npowBinRec]
    decide +kernel
  intro p hp hd
  have decomp : n-1 = 2^5*53*281*2690041*212312431*364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by decide
  rw [decomp] at hd
  simp only [pow_succ, pow_zero, one_mul, or_self, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 53),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 281),
    Nat.prime_dvd_prime_iff_eq hp cert2690041,
    Nat.prime_dvd_prime_iff_eq hp cert212312431,
    Nat.prime_dvd_prime_iff_eq hp cert364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] at hd
  rcases hd with (((((h|h)|h)|h)|h)|h) <;> subst p <;> change npowRecAuto _ _ ≠ _ <;>
    rw [npowRec_eq_npowBinRec] <;> decide +kernel



private lemma obstruction424 {n : ℕ} (hn : n ≠ 0)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n)
    (hc : n.factorization 2 % 848 = 424)
    (primeCert : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) : False := by
  let a := n.factorization 2
  let q := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273
  have hq : Nat.Prime q := primeCert
  have ha : a = 424 * (2*(a/848)+1) := by dsimp [a] at *; omega
  have hdiv : 2^424+1 ∣ 2^a+1 := by
    conv_rhs => rw [ha, pow_mul]
    simpa only [one_pow] using
      (show Odd (2*(a/848)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^424) 1
  rw [show (2:ℕ)^424 = (2^212)^2 by rw [← pow_mul]] at hdiv
  have twoMem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have child {p r : ℕ} (hp : p ∈ n.primeFactors) (hr : r.Prime) (hr2 : ¬ r ∣ 2)
      (hd : r ∣ 1+p^n.factorization p) : r ∈ n.primeFactors := by
    have h : r ∣ 2*n := by
      rw [← balance]
      exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hp)
    exact Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_mul.mp h).resolve_left hr2, hn⟩
  have simple {p : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have := prime.factorization_pos_of_dvd hn dvd
    have hs : ¬ 2 ≤ n.factorization p := fun h =>
      h3 ((uniq p).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  have qMem : q ∈ n.primeFactors := child twoMem hq (by decide) (by
    rw [Nat.add_comm]; exact (by decide : q ∣ (2^212)^2+1).trans hdiv)
  have descend {p r : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3)
      (hr : r.Prime) (hr2 : ¬ r ∣ 2) (hd : r ∣ 1+p) : r ∈ n.primeFactors :=
    child hp hr hr2 (by simpa only [simple hp h2 h3,pow_one] using hd)
  have mem1129 : 1129 ∈ n.primeFactors :=
    descend qMem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have mem113 : 113 ∈ n.primeFactors :=
    descend mem1129 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have mem19 : 19 ∈ n.primeFactors :=
    descend mem113 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have pair : ({1129,19} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro mem1129 mem19
  have parts := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) pair
  rw [balance] at parts
  simp only [Finset.prod_insert (by decide : 1129 ∉ ({19} : Finset ℕ)), Finset.prod_singleton,
    simple mem1129 (by decide) (by decide), simple mem19 (by decide) (by decide), pow_one] at parts
  have h : 5^2 ∣ 2*n := (by decide : 5^2 ∣ (1+1129)*(1+19)).trans parts
  have hn5 := (Nat.Coprime.dvd_mul_left (by decide : (5^2).Coprime 2)).mp h
  exact (by decide : (5:ℕ) ≠ 3) ((uniq 5).mp ⟨by norm_num, by decide, hn5⟩)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 48 = 8 →
    padicValNat 2 n % 848 = 424 →
    (∀ k ∈ ({67, 89, 97, 103, 107, 173, 179, 193, 211, 223, 227, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751} ∪
      {757, 769, 787, 821, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1427, 1471, 1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741} ∪
      {1777, 1787, 1831, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2063, 2081, 2089, 2099, 2129, 2137, 2243, 2269, 2281, 2293, 2297, 2309, 2311, 2339, 2371, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2477, 2531, 2539, 2549, 2551, 2591, 2683, 2687} ∪
      {2699, 2719, 2729, 2741, 2777, 2789, 2819, 2879, 2909, 2917, 2969, 2999, 3011, 3083, 3109, 3119, 3127, 3167, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697} ∪
      {3721, 3727, 3779, 3793, 3803, 3821, 3833, 3847, 3881, 3943, 3989, 4027, 4093, 4187, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4513, 4591, 4597, 4621, 4639, 4657, 4661, 4721, 4723, 4799, 4801, 4831, 4931, 4937, 4987, 4999, 5023} ∪
      {5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653, 5669, 5741, 5821, 5843, 5857, 5861, 5897, 5939, 5953, 5959, 5987, 5989, 6037, 6073, 6079, 6151} ∪
      {6161, 6221, 6241, 6247, 6287, 6311, 6317, 6329, 6367, 6373} : Finset ℕ),
      padicValNat 2 n % (16 * k) ≠ 8 * k) →
    padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn uniq _ _ _ _ _ hc _
  exact (obstruction424 hn.2.ne' uniq
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
    (by simpa only [Nat.factorization_def n Nat.prime_two] using hc)
    cert99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273).elim

#print axioms OMA.solution
