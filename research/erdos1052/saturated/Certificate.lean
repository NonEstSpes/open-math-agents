import IntervalSearch
namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547
  capacity : ∀ X N, Prefix Q X N → 2 ≤ score X
  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

theorem sound {Q : Finset ℕ} (R : Rules Q) (t : Cert) (X : List ℕ) (N : ℕ)
    (hN : 4≤N) (h : Prefix Q X N) (valid : check X N t = true) : False := by
  induction t generalizing X N with
  | cap => exact (Nat.not_lt_of_le (R.capacity X N h)) (of_decide_eq_true valid)
  | «over» => exact (Nat.not_le.mpr (R.excess X N h)) (of_decide_eq_true valid)
  | «under» => exact R.deficit X N hN h (of_decide_eq_true valid)
  | jump M fs t ih =>
    obtain ⟨⟨hm,table⟩,go⟩ := (show (_ ∧ _) ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    obtain ⟨hl,hu⟩ := of_decide_eq_true hm
    apply ih X M (hN.trans hl) ⟨h.1,?_⟩ go
    intro p
    rw [h.2]
    constructor
    · exact fun ⟨hq,hp⟩ => ⟨hq,hp.trans_le hl⟩
    rintro ⟨hq,hp⟩
    refine ⟨hq,?_⟩
    by_contra! hn
    have hr := R.scan X N hN h p hq hn (hp.trans_le hu)
    have ht := List.all_eq_true.mp table p hr
    simp only [screen,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
    obtain ⟨h23,h137,h547⟩ := R.clean p hq
    rcases ht with hbad | ⟨d,_,hd,hp',hm⟩
    · omega
    have hdvd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime (R.prime p hq)).mp hdvd with rfl|rfl <;> omega
  | split a b ia ib =>
    obtain ⟨ha,hb⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    by_cases hn : N ∈ Q
    · apply ia (N::X) (N+1) (by omega) ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2,h.1⟩,?_⟩ ha
      intro q
      simp only [List.mem_cons,h.2]
      constructor
      · rintro (rfl | ⟨hq,lt⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        by_cases he : q=N
        · exact Or.inl he
        · exact Or.inr ⟨hq,by omega⟩
    · apply ib X (N+1) (by omega) ⟨h.1,?_⟩ hb
      intro q
      rw [h.2]
      constructor
      · rintro ⟨hq,lt⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        have : q≠N := fun e => hn (e ▸ hq)
        exact ⟨hq,by omega⟩
end Search243
