import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
open Finset
namespace Remainder396
/-- Kummer's formula detects divisibility by a carry at some positive level. -/
theorem iff_carry (n p : ℕ) (hp : p.Prime) :
    p ∣ n.centralBinom ↔ ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(n % p^j) := by
  constructor
  · intro h
    have v := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' h
    let M := n+n+1
    have loglt : Nat.log p (n+n)<M := Nat.lt_succ_of_le (Nat.log_le_self ..)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp loglt] at v
    obtain ⟨j,hj⟩ := card_pos.mp v
    obtain ⟨inRange,carry⟩ := mem_filter.mp hj
    exact ⟨j,(mem_Ico.mp inRange).1,by simpa [two_mul] using carry⟩
  · rintro ⟨j,hj,carry⟩
    apply Nat.dvd_of_factorization_pos
    apply Nat.ne_of_gt
    let M := j+n+n+1
    have loglt : Nat.log p (n+n)<M := (Nat.log_le_self ..).trans_lt (by dsimp [M]; omega)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp loglt]
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,by dsimp [M];omega⟩,by simpa [two_mul] using carry⟩⟩
end Remainder396
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2.H1 := by
  intro n p j hp hj carry
  exact (Remainder396.iff_carry n p hp).mpr ⟨j,hj,carry⟩
