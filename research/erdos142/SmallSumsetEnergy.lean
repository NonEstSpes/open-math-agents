import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.Ring
open scoped Pointwise
open Finset
namespace Energy142
theorem small_sumset_energy (N : ℕ) (A : Finset ℕ)
    (hs : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card) :
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 := by
  change (A + A).card ^ 2 ≤ N * A.card at hs
  rw [← Finset.addEnergy_eq_card_filter]
  by_cases h0 : A.card = 0
  · simp [h0]
  have pos : 0 < A.card := Nat.pos_of_ne_zero h0
  have en := le_card_add_mul_addEnergy A A
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    A.card ^ 7 * A.card = (A.card ^ 2 * A.card ^ 2)^2 := by ring
    _ ≤ ((A + A).card * A.addEnergy A)^2 := Nat.pow_le_pow_left en 2
    _ = (A + A).card^2 * (A.addEnergy A)^2 := mul_pow _ _ _
    _ ≤ (N * A.card) * (A.addEnergy A)^2 := Nat.mul_le_mul_right _ hs
    _ = N * (A.addEnergy A)^2 * A.card := by ring
end Energy142
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := Energy142.small_sumset_energy
