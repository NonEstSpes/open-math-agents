import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Defs

namespace FermatSuccessor
open Finset

private abbrev sign (n : ℕ) : Prop := n % 128 = 1 ∨ n % 128 = 127
private theorem sign_mul {x y : ℕ} (hx : sign x) (hy : sign y) : sign (x*y) := by
  unfold sign at *
  rw [Nat.mul_mod]
  rcases hx with h|h <;> rcases hy with g|g <;> rw [h,g] <;> decide
private theorem sign_pow {x : ℕ} (hx : sign x) (i : ℕ) : sign (x^i) := by
  induction i with
  | zero => simp only [pow_zero]; decide
  | succ i ih => rw [pow_succ]; exact sign_mul ih hx
private theorem sign_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ s, sign (f p)) :
    sign (∏ p ∈ s, f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; decide
  | insert p s hp ih =>
    rw [prod_insert hp]
    exact sign_mul (h p (mem_insert_self ..)) (ih (fun r hr => h r (mem_insert_of_mem hr)))

private theorem congruences : ∀ j : Fin 6, ∀ b c : Fin 2, j ≠ 0 →
    ¬sign (3^j.val * 7^b.val * 31^c.val) := by decide

theorem exceptional_factor {m : ℕ} (hm : m % 128 = 1) (hj0 : 0 < m.factorization 3)
    (hj : m.factorization 3 ≤ 5) (h7 : m.factorization 7 ≤ 1)
    (h31 : m.factorization 31 ≤ 1) :
    ∃ r, r.Prime ∧ r ∣ m ∧ r ≠ 3 ∧ r ≠ 7 ∧ r ≠ 31 ∧ r%128 ≠ 1 ∧ r%128 ≠ 127 := by
  classical
  by_contra! no
  have hm0 : m ≠ 0 := by rintro rfl; contradiction
  let S := m.primeFactors \ {3,7,31}
  let f := fun p : ℕ => p ^ m.factorization p
  have hsign : sign (∏ p ∈ S,f p) := by
    apply sign_prod
    intro p hp
    obtain ⟨hin,ho⟩ := mem_sdiff.mp hp
    simp only [mem_insert,mem_singleton,not_or] at ho
    apply sign_pow
    by_cases h : p%128 = 1
    · exact Or.inl h
    · exact Or.inr (no p (Nat.prime_of_mem_primeFactors hin) (Nat.dvd_of_mem_primeFactors hin)
        ho.1 ho.2.1 ho.2.2 h)
  let A := insert 3 (insert 7 (insert 31 S))
  have hsub : m.primeFactors ⊆ A := by
    intro p hp
    by_cases h : p ∈ ({3,7,31} : Finset ℕ)
    · simpa [A] using (show p=3 ∨ p=7 ∨ p=31 ∨ p∈S by simpa [or_assoc] using
        (Or.inl h : p ∈ ({3,7,31} : Finset ℕ) ∨ p∈S))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hp,h⟩)))
  have hprod : (∏ p ∈ A,f p) = m := by
    rw [← prod_subset hsub (fun p _ hp => by
      have hf : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [f,hf])]
    exact Nat.prod_factorization_pow_eq_self hm0
  have hform : 3^(m.factorization 3) * 7^(m.factorization 7) * 31^(m.factorization 31) *
      (∏ p ∈ S,f p) = m := by
    simpa [A,S,f,mul_assoc] using hprod
  let j : Fin 6 := ⟨m.factorization 3,by omega⟩
  let b : Fin 2 := ⟨m.factorization 7,by omega⟩
  let c : Fin 2 := ⟨m.factorization 31,by omega⟩
  have hnot := congruences j b c (by intro hz; have hh := congrArg Fin.val hz; change m.factorization 3 = 0 at hh; omega)
  rw [← hform,Nat.mul_mod] at hm
  rcases hsign with hs|hs
  · rw [hs] at hm
    exact hnot (Or.inl (by simpa using hm))
  · rw [hs] at hm
    have bound := Nat.mod_lt (3 ^ m.factorization 3 * 7 ^ m.factorization 7 * 31 ^ m.factorization 31) (by decide : 0 < 128)
    apply hnot
    exact Or.inr (by dsimp [j,b,c]; omega)
end FermatSuccessor

namespace FermatSuccessor
open Finset

theorem non_mersenne {r : ℕ} (hr : r.Prime) (h3 : r ≠ 3) (h7 : r ≠ 7)
    (h31 : r ≠ 31) (hrm : r % 128 ≠ 127) : ∀ e : ℕ, r+1 ≠ 2^e := by
  intro e h
  by_cases he : e < 7
  · have hfinite : ∀ j : Fin 7, (2^j.val-1 : ℕ).Prime →
        2^j.val-1 = 3 ∨ 2^j.val-1 = 7 ∨ 2^j.val-1 = 31 := by decide
    have hh : 2^e-1 = r := by omega
    have H := hfinite ⟨e,he⟩ (by change (2^e-1).Prime; rwa [hh])
    change 2^e-1 = 3 ∨ 2^e-1 = 7 ∨ 2^e-1 = 31 at H
    omega
  · have hdiv : 128 ∣ 2^e := pow_dvd_pow 2 (show 7 ≤ e by omega)
    rw [← h] at hdiv
    omega

theorem from_unitary_balance {n q : ℕ} (hn : n ≠ 0) (hval : n.factorization 3 = 5)
    (huniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (hdiv : q+1 ∣ 2*n) (h256 : q % 256 = 1) (hq3 : q % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ q+1 ∧ r ∣ n ∧ r ≠ 3 ∧ r ≠ 7 ∧ r ≠ 31 ∧
      r%128 ≠ 1 ∧ r%128 ≠ 127 ∧ ∀ e : ℕ, r+1 ≠ 2^e := by
  let m := (q+1)/2
  have hm : m%128 = 1 := by dsimp [m]; omega
  have hm0 : m ≠ 0 := by omega
  have e2 : q+1 = 2*m := by dsimp [m]; omega
  have hmn : m ∣ n := by
    rw [e2] at hdiv
    exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv)
  have hfac := (Nat.factorization_le_iff_dvd hm0 hn).mpr hmn
  have h3m : 3 ∣ m := by omega
  have v3 := hfac 3
  rw [hval] at v3
  have simple {r} (hp : Nat.Prime r) (h2 : r ≠ 2) (h3 : r ≠ 3) : m.factorization r ≤ 1 := by
    by_contra! h
    have hh := (hp.pow_dvd_iff_le_factorization hm0).mpr (show 2 ≤ m.factorization r by omega)
    exact h3 ((huniq r).mp ⟨hp,h2,hh.trans hmn⟩)
  obtain ⟨r,hr,hrm,h3,h7,h31,hmod,hmod'⟩ := exceptional_factor hm
    (Nat.prime_three.factorization_pos_of_dvd hm0 h3m) v3
    (simple (by decide : Nat.Prime 7) (by decide) (by decide))
    (simple (by decide : Nat.Prime 31) (by decide) (by decide))
  exact ⟨r,hr,hrm.trans (e2 ▸ dvd_mul_left m 2),hrm.trans hmn,h3,h7,h31,hmod,hmod',
    non_mersenne hr h3 h7 h31 hmod'⟩
end FermatSuccessor

namespace FermatSuccessor
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

/-- A source from the t-th Fermat number has a compulsory non-Mersenne child
for the unique repeated odd prime 3 of exponent 5, whenever t ≥ 6. -/
theorem forced_non_mersenne {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (h3 : n.factorization 3 = 5) (ht : 6 ≤ t)
    (ha : padicValNat 2 n % (2*2^t) = 2^t) :
    ∃ q r : ℕ, q.Prime ∧ q ∣ Nat.fermatNumber t ∧ q % 3 = 2 ∧ q ∣ n ∧
      r.Prime ∧ r ∣ q+1 ∧ r ∣ n ∧ r ≠ 3 ∧ r ≠ 7 ∧ r ≠ 31 ∧
      r%128 ≠ 1 ∧ r%128 ≠ 127 ∧ ∀ e : ℕ, r+1 ≠ 2^e := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp2 : 2 ∣ n := by
    apply Nat.dvd_of_factorization_pos (p := 2)
    rw [Nat.factorization_def n Nat.prime_two]
    by_contra! hz
    have h0 : padicValNat 2 n = 0 := by omega
    rw [h0,Nat.zero_mod] at ha
    exact (pow_ne_zero t (by decide : (2 : ℕ) ≠ 0)) ha.symm
  have hF : Nat.fermatNumber t % 3 = 2 := by
    have ht' : t = (t-1)+1 := by omega
    have he : 2^t = 2*2^(t-1) := by conv_lhs => rw [ht',pow_succ']
    unfold Nat.fermatNumber
    rw [he,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hqF,hq3⟩ := exists_prime_mod3 _ hF
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq hqF
  have hmod : q % 256 = 1 := by
    have h256 : 256 ∣ 2^(t+2) := pow_dvd_pow 2 (show 8 ≤ t+2 by omega)
    obtain ⟨z,hz⟩ := h256
    rw [hk,hz]
    rw [show k*(256*z)+1 = 256*(k*z)+1 by ring]
    omega
  have hqn : q ∣ n := by
    have hseed : Nat.fermatNumber t ∣ 1+2^(padicValNat 2 n) := by
      simpa [Nat.fermatNumber,Nat.add_comm] using one_add_pow_dvd_of_odd_mul (z := 2) ha
    have hsrc : 1+2^(padicValNat 2 n) ∣ 2*n := by
      rw [← prod_eq_two_mul hn,← Nat.factorization_def n Nat.prime_two]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hp2,hn0⟩)
    exact (hq.dvd_mul.mp (hqF.trans (hseed.trans hsrc))).resolve_left
      (fun h => by have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h; omega)
  have hqval : n.factorization q = 1 := by
    have hlo := hq.factorization_pos_of_dvd hn0 hqn
    by_contra h
    have hsq := (hq.pow_dvd_iff_le_factorization hn0).mpr (show 2 ≤ n.factorization q by omega)
    have he := (huniq q).mp ⟨hq,by omega,hsq⟩
    omega
  have hnext : q+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    have hp := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩)
    simpa [hqval,Nat.add_comm] using hp
  obtain ⟨r,hr,hrest⟩ := from_unitary_balance hn0 h3 huniq hnext hmod hq3
  exact ⟨q,r,hq,hqF,hq3,hqn,hr,hrest⟩

end FermatSuccessor

namespace FermatSuccessor.Certificate

def candidates : List (ℕ × ℕ) :=
 [(5,1),(17,2),(53,3),(11,1),(107,3),(7,0),(23,1),(71,2),(647,4),(47,1),
  (431,3),(31,0),(863,3),(2591,4),(191,1),(127,0),(383,1),(1151,2),(6911,3),
  (27647,3),(6143,1),(165887,4),(8191,0),(73727,2),(442367,3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem covers : ∀ h : Fin 15, ∀ v : Fin 5, h ≠ 0 →
    let p := 2^h.val * 3^v.val - 1
    3 < p → p.Prime → (p,v.val) ∈ candidates := by
  let small : List ℕ := [3,5,7,11,13,17,23,29,37,71,113,191,1151]
  have data : ∀ h : Fin 15, ∀ v : Fin 5,
      let p := 2^h.val * 3^v.val - 1
      (p,v.val) ∈ candidates ∨ h = 0 ∨ p ≤ 3 ∨
        small.any (fun d => decide (1 < d ∧ d < p ∧ p%d = 0)) = true := by decide +kernel
  intro h v hn
  dsimp only
  intro hp hprime
  rcases data h v with he|he|he|he
  · exact he
  · exact (hn he).elim
  · exact (not_le.mpr hp he).elim
  · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp he
    obtain ⟨hd1,hdp,hmod⟩ := of_decide_eq_true hd
    rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero hmod) with hl|hl <;> omega

def weight (S : Finset ℕ) (L : List (ℕ × ℕ)) :=
  ((L.filter fun x => x.1 ∈ S).map Prod.snd).sum

def product (S : Finset ℕ) (L : List (ℕ × ℕ)) :=
  ((L.filter fun x => x.1 ∈ S).map Prod.fst).prod

def possible : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [],_,x => x % 32768 == 1 || x % 32768 == 32767
  | (p,v)::L,b,x => possible L b x ||
      (v ≤ b && possible L (b-v) ((x*p)%32768))

private theorem sound (S : Finset ℕ) (L : List (ℕ × ℕ)) (b x : ℕ)
    (hb : weight S L ≤ b)
    (h : (x * product S L)%32768 = 1 ∨ (x * product S L)%32768 = 32767) :
    possible L b x = true := by
  induction L generalizing b x with
  | nil => simpa [possible,product] using h
  | cons pv L ih =>
    obtain ⟨p,v⟩ := pv
    by_cases hp : p ∈ S
    · simp only [weight,List.filter_cons_of_pos,decide_eq_true_eq,hp,List.map_cons,
        List.sum_cons] at hb
      have ht : weight S L ≤ b-v := by dsimp [weight]; omega
      have hv : v ≤ b := by omega
      have h' : (((x*p)%32768)*product S L)%32768 = (x*product S ((p,v)::L))%32768 := by
        simp [Nat.mod_mul_mod,product,hp,Nat.mul_assoc]
      simp only [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      exact Or.inr ⟨hv,ih _ _ ht (h' ▸ h)⟩
    · simp [weight,hp] at hb
      simp only [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      exact Or.inl (ih _ _ hb (by simpa [product,hp] using h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem computation : ∀ j : Fin 6, j ≠ 0 →
    possible candidates (5-j.val) (3^j.val) = false := by decide +kernel

theorem obstruction (S : Finset ℕ) (j : ℕ) (hj : 0 < j) (hb : j + weight S candidates ≤ 5) :
    (3^j * product S candidates)%32768 ≠ 1 ∧ (3^j * product S candidates)%32768 ≠ 32767 := by
  have hj' : j < 6 := by omega
  have hh := computation ⟨j,hj'⟩ (by intro h; have hh := congrArg Fin.val h; change j = 0 at hh; omega)
  have hn : ¬ ((3^j * product S candidates)%32768 = 1 ∨ (3^j * product S candidates)%32768 = 32767) := by
    intro h
    exact Bool.noConfusion ((sound S candidates (5-j) (3^j) (by omega) h).symm.trans hh)
  exact not_or.mp hn

end FermatSuccessor.Certificate

namespace FermatSuccessor.Certificate
open Finset

def keys (L : List (ℕ × ℕ)) := (L.map Prod.fst).toFinset

theorem weight_product (S : Finset ℕ) (L : List (ℕ × ℕ)) (hd : (L.map Prod.fst).Nodup)
    (w : ℕ → ℕ) (hc : ∀ x ∈ L, w x.1 = x.2) :
    weight S L = ∑ r ∈ S ∩ keys L, w r ∧ product S L = ∏ r ∈ S ∩ keys L, r := by
  induction L with
  | nil => simp [keys,product,weight]
  | cons a L ih =>
    obtain ⟨p,v⟩ := a
    obtain ⟨hpn,hnd⟩ := List.nodup_cons.mp hd
    obtain ⟨hW,hP⟩ := ih hnd (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    have he : w p = v := hc _ (List.mem_cons_self ..)
    by_cases hp : p ∈ S
    · have hset : S ∩ keys ((p,v)::L) = insert p (S ∩ keys L) := by ext; simp [keys,hp]
      have ho : p ∉ S ∩ keys L := fun hm => hpn (List.mem_toFinset.mp (mem_inter.mp hm).2)
      rw [hset,sum_insert ho,prod_insert ho]
      simpa [weight,product,hp,he] using And.intro (congrArg (v+·) hW) (congrArg (p*·) hP)
    · have hset : S ∩ keys ((p,v)::L) = S ∩ keys L := by
        ext x
        by_cases h : x=p
        · simp [h,hp]
        · simp [keys,h]
      rw [hset]
      simpa [weight,product,hp] using And.intro hW hP

theorem key_nodup : (candidates.map Prod.fst).Nodup := by decide
theorem cost_correct : ∀ x ∈ candidates, (x.1+1).factorization 3 = x.2 := by
  have data : ∀ x ∈ candidates, 3^x.2 ∣ x.1+1 ∧ ¬3^(x.2+1) ∣ x.1+1 := by decide
  intro x hx
  obtain ⟨hlo,hhi⟩ := data x hx
  have h1 : x.2 ≤ (x.1+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x.1)).mp hlo
  have h2 : ¬x.2+1 ≤ (x.1+1).factorization 3 := mt (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x.1)).mpr hhi
  omega

end FermatSuccessor.Certificate

namespace FermatSuccessor.Certificate
open Finset

/-- The 3-adic budget excludes every putative set of terminal simple children,
including arbitrarily large primes with r = -1 modulo 32768. -/
theorem nonterminal (S : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (hprime : ∀ r ∈ S, r.Prime ∧ 3 < r)
    (budget : j + ∑ r ∈ S, (r+1).factorization 3 ≤ 5)
    (residue : (3^j * ∏ r ∈ S,r) % 32768 = 1) :
    ∃ r ∈ S, ¬ ∃ h : ℕ, 0 < h ∧ r+1 = 2^h * 3^((r+1).factorization 3) := by
  classical
  by_contra! allLeaves
  let A := S ∩ keys candidates
  let B := S \ A
  have hA : A ⊆ S := inter_subset_left
  have hpair := weight_product S candidates key_nodup (fun r => (r+1).factorization 3) cost_correct
  have hbud : j + weight S candidates ≤ 5 := by
    rw [hpair.1]
    exact (Nat.add_le_add_left (sum_le_sum_of_subset hA) j).trans budget
  have hlarge (r) (hr : r ∈ B) : r % 32768 = 32767 := by
    obtain ⟨hs,ho⟩ := mem_sdiff.mp hr
    obtain ⟨h,hh,heq⟩ := allLeaves r hs
    by_cases hbig : 15 ≤ h
    · have hdiv : 32768 ∣ 2^h := pow_dvd_pow 2 hbig
      have hd := hdiv.trans (dvd_mul_right (2^h) (3^((r+1).factorization 3)))
      rw [← heq] at hd
      omega
    · have hval := single_le_sum (s := S) (f := fun r : ℕ => (r+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hs
      have hl : (r+1).factorization 3 < 5 := by omega
      let e : Fin 15 := ⟨h,by omega⟩
      let v : Fin 5 := ⟨(r+1).factorization 3,hl⟩
      have hn : e ≠ 0 := by intro hz; have h' := congrArg Fin.val hz; change h = 0 at h'; omega
      have her : 2^e.val * 3^v.val - 1 = r := by dsimp [e,v]; omega
      have hkey := covers e v hn
      dsimp only at hkey
      rw [her] at hkey
      have hpair := hkey (hprime r hs).2 (hprime r hs).1
      exact (ho (mem_inter.mpr ⟨hs,List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(r,v.val),hpair,rfl⟩)⟩)).elim
  have signed (T : Finset ℕ) (ht : ∀ r ∈ T, r%32768=32767) :
      (∏ r ∈ T,r)%32768 = 1 ∨ (∏ r ∈ T,r)%32768 = 32767 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [prod_insert hx,Nat.mul_mod,ht x (mem_insert_self ..)]
      rcases ih (fun r hr => ht r (mem_insert_of_mem hr)) with h|h <;> rw [h] <;> decide
  have whole := prod_sdiff (f := fun r : ℕ => r) hA
  change (∏ r ∈ B,r) * (∏ r ∈ A,r) = ∏ r ∈ S,r at whole
  rw [← whole,show 3^j*((∏ r ∈ B,r)*(∏ r ∈ A,r)) =
      (3^j*(∏ r ∈ A,r))*(∏ r ∈ B,r) by ring, Nat.mul_mod] at residue
  have hu := obstruction S j hj hbud
  rw [hpair.2] at hu
  change (3^j*(∏ r ∈ A,r))%32768 ≠ 1 ∧ (3^j*(∏ r ∈ A,r))%32768 ≠ 32767 at hu
  rcases signed B hlarge with h|h
  · rw [h] at residue; exact hu.1 (by simpa using residue)
  · rw [h] at residue
    have hb := Nat.mod_lt (3^j*∏ r ∈ A,r) (by decide : 0<32768)
    omega
end FermatSuccessor.Certificate


namespace FermatSuccessor
open Finset
private theorem power_of_two_three {x : ℕ} (hx : 0 < x) (h2 : 2 ∣ x)
    (h : ∀ u, u.Prime → u ∣ x → u ≤ 3) :
    ∃ a : ℕ, 0 < a ∧ x = 2^a * 3^(x.factorization 3) := by
  have hsub : x.primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hu := h p hpr (Nat.dvd_of_mem_primeFactors hp)
    have hl := hpr.two_le
    simp only [mem_insert,mem_singleton]
    omega
  have hh := prod_subset (f := fun p => p^x.factorization p) hsub (fun p _ hp => by
    have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz])
  rw [show (∏ p ∈ x.primeFactors,p^x.factorization p) = x from
    Nat.prod_factorization_pow_eq_self hx.ne'] at hh
  exact ⟨_,Nat.prime_two.factorization_pos_of_dvd hx.ne' h2,by simpa using hh⟩

theorem two_generations {n q : ℕ} (hn : n ≠ 0) (hval : n.factorization 3 = 5)
    (huniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (hprod : ∏ p ∈ n.primeFactors,(1+p^n.factorization p) = 2*n)
    (hq : q.Prime) (hqn : q ∣ n) (hmod : q%65536=1) (hq3 : q%3=2) :
    ∃ r u : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q+1 ∧ r ∣ n ∧ u.Prime ∧ 3 < u ∧ u ∣ r+1 ∧ u ∣ n := by
  classical
  have simple {p} (hp : p.Prime) (hd : p ∣ n) (hbig : 3 < p) : n.factorization p = 1 := by
    have hlo := hp.factorization_pos_of_dvd hn hd
    by_contra hzero
    have hsq := (hp.pow_dvd_iff_le_factorization hn).mpr (show 2 ≤ n.factorization p by omega)
    have := (huniq p).mp ⟨hp,by omega,hsq⟩
    omega
  have next {p} (hp : p.Prime) (hd : p ∣ n) (hbig : 3 < p) : p+1 ∣ 2*n := by
    rw [← hprod]
    have hh := dvd_prod_of_mem (fun p => 1+p^n.factorization p) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
    simpa [simple hp hd hbig,Nat.add_comm] using hh
  have hqbig : 3 < q := by omega
  let m := (q+1)/2
  have e2 : q+1 = 2*m := by dsimp [m]; omega
  have hm : m%32768 = 1 := by dsimp [m]; omega
  have hm0 : m ≠ 0 := by omega
  have hmn : m ∣ n := by
    have hh := next hq hqn hqbig
    rw [e2] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hh
  have h3m : 3 ∣ m := by omega
  have jpos := Nat.prime_three.factorization_pos_of_dvd hm0 h3m
  let S := m.primeFactors.erase 3
  have primes (r) (hr : r ∈ S) : r.Prime ∧ 3 < r ∧ r ∣ m := by
    obtain ⟨hne,hr'⟩ := mem_erase.mp hr
    have hpr := Nat.prime_of_mem_primeFactors hr'
    have hdiv := Nat.dvd_of_mem_primeFactors hr'
    have hbig := hpr.two_le
    have hne2 : r ≠ 2 := by rintro rfl; omega
    exact ⟨hpr,by omega,hdiv⟩
  have hnot : q ∉ S := by
    intro h
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (primes _ h).2.2
    omega
  have subs : insert q S ⊆ n.primeFactors := by
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨(primes _ h).1,(primes _ h).2.2.trans hmn,hn⟩
  have hz : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have allval : (∑ p ∈ n.primeFactors,(1+p^n.factorization p).factorization 3) = 5 := by
    rw [← Nat.factorization_prod_apply (fun i _ => by omega), hprod,
      Nat.factorization_mul (by decide) hn,Finsupp.add_apply,hval]
    rw [hz,zero_add]
  have budget : m.factorization 3 + ∑ r ∈ S,(r+1).factorization 3 ≤ 5 := by
    have hk := sum_le_sum_of_subset (f := fun p => (1+p^n.factorization p).factorization 3) subs
    rw [allval,sum_insert hnot,simple hq hqn hqbig,pow_one,Nat.add_comm 1 q,e2,
      Nat.factorization_mul (by decide) hm0,Finsupp.add_apply] at hk
    have hsum := sum_congr rfl (s₁ := S) (s₂ := S) (f := fun p : ℕ => (1+p^n.factorization p).factorization 3) (g := fun p => (p+1).factorization 3)
      (fun p hp => by rw [simple (primes p hp).1 ((primes p hp).2.2.trans hmn) (primes p hp).2.1,
        pow_one,Nat.add_comm])
    rw [hsum] at hk
    simpa [hz] using hk
  have hj : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3m,hm0⟩
  have hfact : 3^(m.factorization 3) * (∏ r ∈ S,r) = m := by
    have full := Nat.prod_factorization_pow_eq_self hm0
    change (∏ r ∈ m.primeFactors,r^m.factorization r) = m at full
    rw [← prod_erase_mul _ _ hj] at full
    rw [mul_comm] at full
    convert full using 2
    apply prod_congr rfl
    intro p hp
    have hs := Nat.factorization_le_iff_dvd hm0 hn |>.mpr hmn
    have hx := hs p
    have ht := primes p hp
    rw [simple ht.1 (ht.2.2.trans hmn) ht.2.1] at hx
    have hlo := ht.1.factorization_pos_of_dvd hm0 ht.2.2
    rw [show m.factorization p = 1 by omega,pow_one]
  have hr := Certificate.nonterminal S _ jpos (fun r h => ⟨(primes r h).1,(primes r h).2.1⟩)
    budget (by rwa [hfact])
  obtain ⟨r,hrs,hterm⟩ := hr
  obtain ⟨hpr,hrbig,hrm⟩ := primes r hrs
  have hrd := hrm.trans hmn
  have htwo : 2 ∣ r+1 := by
    have ht := hpr.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := ht
    omega
  have hex : ∃ u, u.Prime ∧ u ∣ r+1 ∧ 3 < u := by
    by_contra! he
    exact hterm (power_of_two_three (by omega) htwo (fun u hu hd => he u hu hd))
  obtain ⟨u,hu,hud,hubig⟩ := hex
  have hun := (hu.dvd_mul.mp (hud.trans (next hpr hrd hrbig))).resolve_left
    (fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega)
  exact ⟨r,u,hpr,hrbig,hrm.trans (e2 ▸ dvd_mul_left m 2),hrd,hu,hubig,hud,hun⟩
end FermatSuccessor

namespace FermatSuccessor
/-- The high dyadic Fermat seed forces a simple-prime chain of length two. -/
theorem two_layer_fermat {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (h3 : n.factorization 3 = 5) (ht : 14 ≤ t)
    (ha : padicValNat 2 n % (2*2^t) = 2^t) :
    ∃ q r u : ℕ, q.Prime ∧ q ∣ Nat.fermatNumber t ∧ q % 3 = 2 ∧ q ∣ n ∧
      r.Prime ∧ 3 < r ∧ r ∣ q+1 ∧ r ∣ n ∧ u.Prime ∧ 3 < u ∧ u ∣ r+1 ∧ u ∣ n := by
  obtain ⟨q,_,hq,hqF,hq3,hqn,_⟩ := forced_non_mersenne hn huniq h3 (by omega) ha
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq hqF
  have hmod : q % 65536 = 1 := by
    have h65536 : 65536 ∣ 2^(t+2) := pow_dvd_pow 2 (show 16 ≤ t+2 by omega)
    obtain ⟨z,hz⟩ := h65536
    rw [hk,hz,show k*(65536*z)+1 = 65536*(k*z)+1 by ring]
    omega
  obtain ⟨r,u,rest⟩ := two_generations hn.2.ne' h3 huniq
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) hq hqn hmod hq3
  exact ⟨q,r,u,hq,hqF,hq3,hqn,rest⟩
end FermatSuccessor

#print axioms FermatSuccessor.two_layer_fermat
