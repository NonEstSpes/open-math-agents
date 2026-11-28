import FiveCert
import FiveCapacity

namespace Five
open Search243
open Finset

theorem avail_eq_openPrefix (X : List ℕ) :
    (avail X).toFinset = openPrefix X.toFinset := by
  ext p
  simp [avail,openPrefix,Nat.dvd_iff_mod_eq_zero]

theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _

theorem score_eq (X : List ℕ) (hn : X.Nodup) :
    score X = budget X +
      ((openPrefix X.toFinset).filter (fun q => q%3=2)).card +
      ((openPrefix X.toFinset).filter (fun p => p%3=1 ∧ p%8=3)).card := by
  let f := fun q : ℕ => q%3==2 || (q%3==1 && q%8==3)
  let A := (openPrefix X.toFinset).filter fun q => q%3=2
  let B := (openPrefix X.toFinset).filter fun p => p%3=1 ∧ p%8=3
  have union : ((avail X).filter f).toFinset = A ∪ B := by
    ext p
    simp [A,B,f,← avail_eq_openPrefix,Bool.and_eq_true,Bool.or_eq_true]
    tauto
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p ha hb
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2.1
    omega
  change budget X + ((avail X).filter f).length = budget X + A.card + B.card
  rw [← List.toFinset_card_of_nodup ((avail_nodup hn).filter _),union,card_union_of_disjoint dis]
  omega

theorem prefix_budget {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ledger : ∑ q ∈ Q, (q+1).factorization 3 = 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 = budget X := by
  let v (q : ℕ) := (q+1).factorization 3
  have cost_eq (q) (hq : q ∈ X.toFinset) : cost (q+1) = v q := by
    have hv : v q ≤ 3 := by
      rw [← ledger]
      exact Finset.single_le_sum (f:=v) (by simp) (hX hq)
    have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ v q := by
      rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
    have d1 := d 1
    have d2 := d 2
    have d3 := d 3
    norm_num at d1 d2 d3
    unfold cost
    split_ifs <;> omega
  have es : (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, v q := by
    rw [← List.sum_toFinset _ hn]
    exact sum_congr rfl cost_eq
  have total := Finset.sum_sdiff hX (f:=v)
  change _ = 3 - (X.map (fun q => cost (q+1))).sum
  rw [es]
  change (∑ q ∈ Q, v q) = 3 at ledger
  change (∑ q ∈ Q \ X.toFinset, v q) = _
  omega

theorem frontier_child  {Q : Finset ℕ} {X : List ℕ}
    (hq : ∀ q ∈ Q, q.Prime) (hX : X.toFinset ⊆ Q)
    (close : ∀ c, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 → c∈Q ∧ ∀ r∈Q, c∣r+1 → r=p)
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨cq,uniq⟩ := close c hc hc5 p hpQ hd
  refine ⟨?_,fun r hr => uniq r (mem_sdiff.mp hr).1⟩
  by_cases cx : c ∈ X.toFinset
  · right
    rw [avail_eq_openPrefix]
    exact mem_filter.mpr ⟨cx,fun r hr hrD => hpX (uniq r (hX hr) hrD ▸ hr)⟩
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem shape_factors {N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (close : ∀ c, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 → c∈Q ∧ ∀ r∈Q, c∣r+1 → r=p)
    (simple : ∀ c, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 → (p+1).factorization c=1)
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => (Nat.not_lt_of_ge hl) ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := frontier_child hQ hX close hc hc5 pn hd
  obtain ⟨cq,_⟩ := close c hc hc5 p hp hd
  have nc : c < N := by
    have hodd := (hQ p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · exact False.elim ((mem_sdiff.mp outside).2 (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  exact ⟨ch,simple c hc hc5 p hp hd⟩
end Five
