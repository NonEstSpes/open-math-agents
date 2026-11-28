import FiveAbundancy
import FiveCounts
import CheckFrontierTail

namespace Five
open Search243
open Finset

theorem rulesBridge {Q R : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hb : 64 ≤ b+7) (ledger : ∑ p ∈ Q, (p+1).factorization 3 = 3)
    (hE : 4*(2^(b+7)+1)*(∏ p ∈ Q,(p+1))=2^b*891*(∏ p ∈ Q,p))
    (not11 : 11∉Q)
    (close : ∀ c, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 → c∈Q ∧ ∀ r∈Q, c∣r+1 → r=p)
    (simple : ∀ c, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 → (p+1).factorization c=1)
    (seeds : ∀ p∈R, p∈Q ∧ ∀ r∈Q, ¬p∣r+1)
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^(b+7)+1 ∧ p%8=3 ∧ 5≤p)
    (numR : 2≤R.card) : Rules Q := by
  classical
  have prime (q) (h : q∈Q) := (hQ q h).1
  have locus {X N} (h : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun q hq => ((h.2 q).mp (List.mem_toFinset.mp hq)).1
  have remaining {X N} (h : Prefix Q X N) := prefix_budget h.1 (locus h) ledger
  refine ⟨?_,prime,?_,?_,?_,?_,?_⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro q
    simp only [List.not_mem_nil,false_iff,not_and]
    intro hq
    obtain ⟨hp,avoid⟩ := hQ q hq
    simp only [mem_insert,mem_singleton,not_or] at avoid
    have h2 := avoid.1
    have h3 := avoid.2.1
    have odd := hp.eq_two_or_odd.resolve_left h2
    have := hp.two_le
    omega
  · intro p hp
    have h := (hQ p hp).2
    simp only [mem_insert,mem_singleton,not_or] at h
    exact ⟨fun e => not11 (e ▸ hp),h.2.2⟩
  · intro X N h
    rw [score_eq _ h.1,← remaining h]
    exact numR.trans (Five.capacity prime (locus h) close seeds hR)
  · intro X N h
    exact excessRule hQ hE hb h
  · intro X N hN h
    have ht := FrontierTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) hN
      (fun q hq => prime q (mem_sdiff.mp hq).1)
      (fun q hq => by
        have ⟨hq,hn⟩ := mem_sdiff.mp hq
        by_contra! lt
        exact hn (List.mem_toFinset.mpr ((h.2 q).mpr ⟨hq,lt⟩)))
      (remaining h).le (fun c hc hc5 p hp => frontier_child prime (locus h) close hc hc5 hp)
    rw [List.toFinset_card_of_nodup (avail_nodup h.1)] at ht
    exact deficitRule hQ hE hb h ht hN
  · intro X N hN h p hp hl hu
    apply shape (prime p hp) hl hN hu
    · rw [← remaining h]
      apply single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (by simp)
      exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((h.2 p).mp (List.mem_toFinset.mp hh)).2⟩
    · exact shape_factors prime h.2 close simple hp hl hu hN

end Five
