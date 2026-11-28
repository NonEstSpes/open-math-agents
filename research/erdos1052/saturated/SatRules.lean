import SatAbundancy
import SatCounts
import SaturatedTail
namespace RankTwo
open Finset Search243

theorem rulesBridge {Q R : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hb : 64 ≤ b+7) (ledger : ∑ p ∈ Q, (p+1).factorization 3 = 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p))
    (hR : ∀ p∈R, p.Prime ∧ p∣2^(b+7)+1 ∧ p%8=3 ∧ 5≤p)
    (numR : 3≤R.card) : Rules Q := by
  classical
  have prime (p) (hp : p∈Q) := (hQ p hp).1
  have close := Residual243.closure prime hE
  have seeds (p) (hp : p∈R) := Residual243.seed prime hE (hR p hp).1 (hR p hp).2.2.2 (hR p hp).2.1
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
    exact h.2.2
  · intro X N h
    rw [score,two_eq _ h.1,one_eq _ h.1,← remaining h]
    exact numR.trans (Five.capacity prime (locus h) close seeds hR)
  · intro X N h
    exact excessRule hQ hE hb h
  · intro X N hN h
    apply deficitRule hQ hE hb h _ hN
    let O := (avail X).toFinset
    let B := (Five.openPrefix X.toFinset).filter (fun q => q%3=2)
    let C := (Five.openPrefix X.toFinset).filter (fun q => q%3=1 ∧ q%8=3)
    have os : O = Five.openPrefix X.toFinset := avail_eq_openPrefix X
    have lo (p : ℕ) (hp : p∈Q \ X.toFinset) : N≤p := by
      obtain ⟨pq,px⟩ := mem_sdiff.mp hp
      by_contra! lt
      exact px (List.mem_toFinset.mpr ((h.2 p).mpr ⟨pq,lt⟩))
    have member := fun p (hp : p∈Q \ X.toFinset) => prime p (mem_sdiff.mp hp).1
    have edge := fun c hc hc5 p hp => frontier_child prime (locus h) close (c:=c) (p:=p) hc hc5 hp
    have oc : O.card=(avail X).length := List.toFinset_card_of_nodup (RankTwo.avail_nodup h.1)
    by_cases eq : score X=3
    · have bounds : (∑ q∈Q \ X.toFinset,(q+1).factorization 3)+B.card+C.card ≤ R.card := by
        rw [remaining h]
        have bc : two X=B.card := two_eq _ h.1
        have cc : one X=C.card := one_eq _ h.1
        rw [← bc,← cc]
        change score X ≤ R.card
        rw [eq]
        exact numR
      obtain ⟨D,dr,dt,card,safe⟩ := Saturation.exhausted prime (locus h) close seeds hR bounds
      have sub : B ∪ C ⊆ O := by rw [os]; exact union_subset (filter_subset _ _) (filter_subset _ _)
      have dis : Disjoint B C := by
        apply disjoint_left.mpr
        intro p pb pc
        have bmod := (mem_filter.mp pb).2
        have cmod := (mem_filter.mp pc).2.1
        omega
      have tail := Saturation.strip_bound (Q \ X.toFinset) O (B ∪ C) D N (budget X) B.card hN
        member lo (remaining h).le edge dt card sub
        (fun c hc r hr => (seeds c (dr hc)).2 r (mem_sdiff.mp hr).1) safe
      rw [oc,card_union_of_disjoint dis] at tail
      simpa [heads,used,exp,eq,two_eq _ h.1,one_eq _ h.1,B,C] using tail
    · have tail := FrontierTail.bound (Q \ X.toFinset) O N (budget X) hN member lo (remaining h).le edge
      rw [oc] at tail
      simpa [heads,used,exp,eq] using tail
  · intro X N hN h p hp hl hu
    apply shape (prime p hp) hl hN hu
    · rw [← remaining h]
      apply single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (by simp)
      exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((h.2 p).mp (List.mem_toFinset.mp hh)).2⟩
    · apply shape_factors prime h.2 close _ hp hl hu hN
      intro c hc big q hq hd
      have bal := Residual243.balance prime c hc big hE
      have total : (∑ q∈Q,(q+1).factorization c)≤1 := by split_ifs at bal <;> omega
      have bound := single_le_sum (s:=Q) (a:=q) (f:=fun q:ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hq
      exact le_antisymm (bound.trans total) (hc.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd)
end RankTwo
#print axioms RankTwo.rulesBridge
