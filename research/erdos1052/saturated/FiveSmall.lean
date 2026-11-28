import FiveArithmetic
namespace Five
open Finset
theorem small {Q : Finset ℕ} {b : ℕ} (hQ : ∀ p∈Q,p.Prime)
    (small : b+7<64) (odd : Odd (b+7)) (no3 : ¬3∣b+7) (five : 5∣b+7)
    (hE : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : False := by
  obtain ⟨h11,safe⟩ := reserve odd five hQ hE
  have hn25 := no25 odd hQ hE
  obtain ⟨k,hk⟩ := odd
  obtain ⟨m,hm⟩ := five
  have hi : m ≤ 12 := by omega
  have cases : b+7=35 ∨ b+7=55 := by interval_cases m <;> omega
  rcases cases with h|h
  · have hit : 43∣2^(b+7)+1 := by rw [h]; decide
    exact safe 43 (Residual243.seed hQ hE (by decide) (by decide) hit).1 (by decide)
  · have bal := Residual243.balance hQ 11 (by decide) (by decide) hE
    rw [if_pos h11] at bal
    have sq : 11^2∣2^(b+7)+1 := by rw [h]; decide
    have bound := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp sq
    change 2≤(2^(b+7)+1).factorization 11 at bound
    omega
end Five
#print axioms Five.small
