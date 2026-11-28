import FiveRules
import FiveArithmetic

namespace Five
open Finset Search243

theorem reduction {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p∈Q,p.Prime ∧ p∉({2,3,23,137,547}:Finset ℕ))
    (large : 64≤b+7) (odd : Odd (b+7)) (no3 : ¬3∣b+7) (five : 5∣b+7)
    (ledger : ∑ p∈Q,(p+1).factorization 3 = 4)
    (hE : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : Five.Rules (Q.erase 11) := by
  classical
  have prime (p) (h : p∈Q) := (hQ p h).1
  obtain ⟨member,reserved⟩ := reserve odd five prime hE
  have rank := rank_of_five (by omega : 5<b+7) five (no25 odd prime hE)
  obtain ⟨R,numR,roots⟩ := Five.roots odd no3 prime hE rank
  let T := Q.erase 11
  have newLedger : ∑ p∈T,(p+1).factorization 3 = 3 := by
    have h := sum_erase_add Q (fun p:ℕ => (p+1).factorization 3) member
    have val : (11+1:ℕ).factorization 3=1 := by
      have d := Nat.prime_three.pow_dvd_iff_le_factorization (n:=12) (by decide : (12:ℕ)≠0) (k:=1)
      have e := Nat.prime_three.pow_dvd_iff_le_factorization (n:=12) (by decide : (12:ℕ)≠0) (k:=2)
      norm_num at d e ⊢
      omega
    change (∑ p∈T,(p+1).factorization 3) + (11+1:ℕ).factorization 3 = _ at h
    omega
  have newBalance : 4*(2^(b+7)+1)*(∏ p∈T,(p+1))=2^b*891*(∏ p∈T,p) := by
    have n := prod_erase_mul Q (fun p:ℕ => p+1) member
    have d := prod_erase_mul Q (fun p:ℕ => p) member
    rw [← n,← d] at hE
    change (2^(b+7)+1)*((∏ p∈T,(p+1))*12)=2^b*243*((∏ p∈T,p)*11) at hE
    nlinarith only [hE]
  apply rulesBridge (Q:=T) (R:=R) (b:=b) (fun p hp => hQ p (mem_of_mem_erase hp)) large newLedger newBalance (notMem_erase 11 Q)
  · intro c hc hc5 p hp hd
    have pq := mem_of_mem_erase hp
    obtain ⟨cq,unique⟩ := Residual243.closure prime hE c hc hc5 p pq hd
    exact ⟨mem_erase.mpr ⟨fun e => reserved p pq (e ▸ hd),cq⟩,fun r hr => unique r (mem_of_mem_erase hr)⟩
  · intro c hc hc5 p hp hd
    have h := Residual243.balance prime c hc hc5 hE
    have bound := single_le_sum (s:=Q) (a:=p) (f:=fun q:ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) (mem_of_mem_erase hp)
    have pos := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
    have total : (∑ q∈Q,(q+1).factorization c) ≤ 1 := by split_ifs at h <;> omega
    exact le_antisymm (bound.trans total) pos
  · intro p hp
    obtain ⟨hne,pr,hit,_,big⟩ := roots p hp
    obtain ⟨pq,safe⟩ := Residual243.seed prime hE pr big hit
    exact ⟨mem_erase.mpr ⟨hne,pq⟩,fun r hr => safe r (mem_of_mem_erase hr)⟩
  · exact fun p hp => (roots p hp).2
  · exact numR

end Five
#print axioms Five.reduction
