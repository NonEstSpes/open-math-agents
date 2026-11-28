import FinalTree
import FiveReduction
import FiveSmall
namespace Five
open Finset
theorem exclude_five {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p∈Q,p.Prime ∧ p∉({2,3,23,137,547}:Finset ℕ))
    (odd : Odd (b+7)) (no3 : ¬3∣b+7)
    (ledger : ∑ p∈Q,(p+1).factorization 3 = 4)
    (hE : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : ¬5∣b+7 := by
  intro five
  by_cases large : 64≤b+7
  · have rules := reduction hQ large odd no3 five ledger hE
    exact sound rules proofTree [] 5 (by decide) rules.start checked_tree
  · exact small (fun p hp => (hQ p hp).1) (by omega) odd no3 five hE
end Five
#print axioms Five.exclude_five
