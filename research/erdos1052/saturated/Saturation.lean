import FiveCapacity

namespace Saturation
open Five
open Finset

/-- The prime-factor lemma from the upstream R1.H2.R1 reduction. -/
private theorem capacity_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

/-- Every binary source either uses its own slot or has a unique charged prime
factor of its successor. Internal sources of residue one use an eligible open slot. -/
theorem exhausted {a : ℕ} {Q X R : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hX : X ⊆ Q)
    (close : ∀ c, c.Prime → 5≤c → ∀ p∈Q, c∣p+1 → c∈Q ∧ ∀ r∈Q, c∣r+1 → r=p)
    (seeds : ∀ p∈R, p∈Q ∧ ∀ r∈Q, ¬p∣r+1)
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p) :
    let B := (openPrefix X).filter (fun q => q%3=2)
    let C := (openPrefix X).filter (fun p => p%3=1 ∧ p%8=3)
    (∑ q ∈ Q \ X, (q+1).factorization 3) + B.card + C.card ≤ R.card →
    ∃ D : Finset ℕ, D ⊆ R ∧ D ⊆ Q \ X ∧ D.card ≤ B.card ∧
      ∀ c ∈ B ∪ C, ∀ r ∈ (Q \ X) \ D, ¬c∣r+1 := by
  classical
  let A := (Q \ X).filter (fun q => q%3=2)
  let B := (openPrefix X).filter (fun q => q%3=2)
  let C := (openPrefix X).filter (fun p => p%3=1 ∧ p%8=3)
  have src (p) (hp : p ∈ R) : p ∈ Q ∧ ∀ r ∈ Q, ¬p ∣ r+1 :=
    seeds p hp
  have assign (p) (hp : p ∈ R) : ∃ q ∈ A ∪ B ∪ C,
      q=p ∨ (q.Prime ∧ 5≤q ∧ q ∣ p+1 ∧ q%3=2 ∧ p∉X) := by
    obtain ⟨prime,_,mod8,_⟩ := hR p hp
    obtain ⟨pq,safe⟩ := src p hp
    have h3 : ¬3 ∣ p := by
      intro hd
      have he := (Nat.dvd_prime prime).mp hd
      omega
    by_cases px : p ∈ X
    · have po : p ∈ openPrefix X := mem_filter.mpr ⟨px,fun r hr => safe r (hX hr)⟩
      refine ⟨p,?_,Or.inl rfl⟩
      by_cases p2 : p%3=2
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨po,p2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨po,by omega,mod8⟩)
    · by_cases p2 : p%3=2
      · exact ⟨p,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨pq,px⟩,p2⟩)),Or.inl rfl⟩
      · obtain ⟨q,hq,hd,hm⟩ := capacity_prime_mod3 ((p+1)/4) (by omega)
        have he : p+1=4*((p+1)/4) := by omega
        have h5 : 5≤q := by
          by_contra! h
          have := hq.two_le
          have eq : q=2 := by omega
          rw [eq] at hd
          omega
        have hd' : q ∣ p+1 := he ▸ dvd_mul_of_dvd_right hd 4
        obtain ⟨qq,unique⟩ := close q hq h5 p pq hd'
        refine ⟨q,mem_union_left _ ?_,Or.inr ⟨hq,h5,hd',hm,px⟩⟩
        by_cases qx : q ∈ X
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨qx,?_⟩,hm⟩)
          intro r hr dv
          exact px (unique r (hX hr) dv ▸ hr)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨qq,qx⟩,hm⟩)
  choose f hf hrole using assign
  let rep (p : ℕ) := if h : p ∈ R then f p h else p
  have inj : (R : Set ℕ).InjOn rep := by
    intro p hp r hr he
    change p ∈ R at hp
    change r ∈ R at hr
    simp only [rep,dif_pos hp,dif_pos hr] at he
    have h₁ := hrole p hp
    have h₂ := hrole r hr
    rw [← he] at h₂
    rcases h₁ with ep | ⟨hq,h5,hd,_,_⟩ <;> rcases h₂ with er | ⟨_,_,hd',_,_⟩
    · exact ep.symm.trans er
    · exact False.elim ((src p hp).2 r (src r hr).1 (ep ▸ hd'))
    · exact False.elim ((src r hr).2 p (src p hp).1 (er ▸ hd))
    · exact ((close _ hq h5 p (src p hp).1 hd).2 r (src r hr).1 hd').symm
  have count := card_le_card_of_injOn (s := R) (t := A ∪ B ∪ C) rep
    (fun p hp => by simpa [rep,show p ∈ R from hp] using hf p hp) inj
  have charged : A.card ≤ ∑ q ∈ Q \ X, (q+1).factorization 3 := by
    calc A.card = ∑ _q ∈ A, 1 := by simp
         _ ≤ ∑ q ∈ A, (q+1).factorization 3 := by
           apply sum_le_sum
           intro q hq
           exact (by decide : Nat.Prime 3).factorization_pos_of_dvd (Nat.succ_ne_zero _)
             (by have := (mem_filter.mp hq).2; omega)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have u := card_union_le A B
  have v := card_union_le (A ∪ B) C
  change (∑ q ∈ Q \ X, (q+1).factorization 3) + B.card + C.card ≤ R.card → _
  intro full
  have range : R.image rep = A ∪ B ∪ C := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      simpa [rep,hp] using hf p hp
    · rw [card_image_of_injOn inj]
      omega
  let D := R.filter fun p => rep p∈B ∧ p∉X
  refine ⟨D,filter_subset _ _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨pr,_,out⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨(src p pr).1,out⟩
  · apply card_le_card_of_injOn (s:=D) (t:=B) rep
    · intro p hp
      exact (mem_filter.mp hp).2.1
    · exact inj.mono (by exact_mod_cast (filter_subset _ _ : D ⊆ R))
  · intro c hc r hr hd
    have hu : c∈A ∪ B ∪ C := by
      rcases mem_union.mp hc with hb|hC
      · exact mem_union_left _ (mem_union_right _ hb)
      · exact mem_union_right _ hC
    rw [← range] at hu
    obtain ⟨p,hp,eq⟩ := mem_image.mp hu
    have relation := hrole p hp
    have eq' : f p hp = c := by simpa [rep,hp] using eq
    rw [eq'] at relation
    have rq := (mem_sdiff.mp (mem_sdiff.mp hr).1).1
    rcases relation with same | ⟨prime,big,div,mod3,out⟩
    · exact (src p hp).2 r rq (same ▸ hd)
    · have cb : c∈B := by
        rcases mem_union.mp hc with hb|hC
        · exact hb
        · have := (mem_filter.mp hC).2.1
          omega
      have eqr := (close c prime big p (src p hp).1 div).2 r rq hd
      apply (mem_sdiff.mp hr).2
      rw [eqr]
      exact mem_filter.mpr ⟨hp,eq ▸ cb,out⟩
end Saturation
#print axioms Saturation.exhausted
