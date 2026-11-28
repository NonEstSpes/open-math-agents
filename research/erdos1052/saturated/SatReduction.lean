import SatRules
import FiveSmall
namespace RankTwo
open Finset
theorem reduce {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p∈Q,p.Prime ∧ p∉({2,3,23,137,547}:Finset ℕ))
    (large : 64≤b+7) (ha : Odd (b+7)) (no3 : ¬3∣b+7)
    (ledger : ∑ p∈Q,(p+1).factorization 3 = 4)
    (hE : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p))
    (rank : 2≤(b+7).primeFactors.card) : Rules Q := by
  classical
  let a := b+7
  change Odd a at ha
  change ¬3∣a at no3
  change 2≤a.primeFactors.card at rank
  change (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p) at hE
  have prime (p) (hp : p∈Q) := (hQ p hp).1
  have cop (q) (hq : Nat.Prime q) (qa : q∣a) (hit : q∣2^a+1) : False := by
    have h2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr qa)
    have h3 : q≠3 := by rintro rfl;exact no3 qa
    have h5 : 5≤q := by have := hq.two_le; obtain ⟨j,hj⟩ := hq.odd_of_ne_two h2; omega
    have square := UnitaryExponent.square_dvd hq (hq.odd_of_ne_two h2) ha.pos.ne' qa hit
    have val := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp square
    have ledger := Residual243.balance prime q hq h5 hE
    change 2 ≤ (2^a+1).factorization q at val
    split_ifs at ledger <;> omega
  obtain ⟨R,card,spots⟩ := OrderBudget.count_special ha cop
  have four : 4 ≤ 2^a.primeFactors.card := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) rank)
  apply rulesBridge hQ large ledger hE spots
  omega

theorem small {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p∈Q,p.Prime) (small : b+7<64) (ha : Odd (b+7)) (no3 : ¬3∣b+7)
    (hE : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p))
    (rank : 2≤(b+7).primeFactors.card) : False := by
  apply Five.small hQ small ha no3 _ hE
  obtain ⟨k,hk⟩ := ha
  have bound : k≤31 := by omega
  interval_cases k <;> rw [hk] at no3 rank ⊢ <;> first | exact (False.elim (no3 (by decide))) | decide | (exfalso; revert rank; decide +kernel)

theorem one_prime_of_certificate {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p∈Q,p.Prime ∧ p∉({2,3,23,137,547}:Finset ℕ))
    (ha : Odd (b+7)) (no3 : ¬3∣b+7)
    (ledger : ∑ p∈Q,(p+1).factorization 3 = 4)
    (hE : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p))
    (t : Search243.Cert) (valid : check [] 5 t=true) : (b+7).primeFactors.card ≤ 1 := by
  by_contra! rank
  by_cases large : 64≤b+7
  · have rules := reduce hQ large ha no3 ledger hE rank
    exact sound rules t [] 5 (by decide) rules.start valid
  · exact small (fun p hp => (hQ p hp).1) (by omega) ha no3 hE rank
end RankTwo
#print axioms RankTwo.one_prime_of_certificate
