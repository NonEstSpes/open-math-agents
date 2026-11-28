import ChargedIndices
namespace Five
open Finset
theorem roots {Q : Finset ℕ} {a b : ℕ} (ha : Odd a) (no3 : ¬3∣a)
    (hQ : ∀ p∈Q,p.Prime)
    (hE : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p))
    (rank : 2≤a.primeFactors.card) :
    ∃ R : Finset ℕ, 2≤R.card ∧ ∀ p∈R, p≠11 ∧ p.Prime ∧ p∣2^a+1 ∧ p%8=3 ∧ 5≤p := by
  classical
  have cop (q) (hq : Nat.Prime q) (qa : q∣a) (hit : q∣2^a+1) : False := by
    have h2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr qa)
    have h3 : q≠3 := by rintro rfl;exact no3 qa
    have h5 : 5≤q := by have := hq.two_le; obtain ⟨j,hj⟩ := hq.odd_of_ne_two h2; omega
    have square := UnitaryExponent.square_dvd hq (hq.odd_of_ne_two h2) ha.pos.ne' qa hit
    have val := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp square
    have ledger := Residual243.balance hQ q hq h5 hE
    change 2 ≤ (2^a+1).factorization q at val
    split_ifs at ledger <;> omega
  obtain ⟨R,card,spots⟩ := OrderBudget.count_special ha cop
  have four : 4 ≤ 2^a.primeFactors.card := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) rank)
  refine ⟨R.erase 11,?_,fun p hp => ⟨ne_of_mem_erase hp,spots p (mem_of_mem_erase hp)⟩⟩
  by_cases e : 11∈R
  · rw [card_erase_of_mem e]; omega
  · rw [erase_eq_of_notMem e]; omega

theorem reserve {Q : Finset ℕ} {a b : ℕ} (ha : Odd a) (five : 5∣a)
    (hQ : ∀ p∈Q,p.Prime)
    (hE : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) :
    11∈Q ∧ ∀ p∈Q, ¬11∣p+1 := by
  obtain ⟨k, hk⟩ := five
  have hprod : Odd (5*k) := hk ▸ ha
  have odd : Odd k := (Nat.odd_mul.mp hprod).2
  apply Residual243.seed hQ hE (by decide) (by decide)
  rw [hk,pow_mul]
  exact (by decide : 11∣2^5+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^5) 1)
end Five
#print axioms Five.roots
#print axioms Five.reserve
