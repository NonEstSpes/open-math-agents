import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3

namespace Envelope42452
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def candidates : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461]

set_option maxRecDepth 16384 in
theorem candidate_primes : ∀ q ∈ candidates, q.Prime := by
  simp only [candidates, List.forall_mem_cons]
  norm_num

theorem shrink_envelope {P : Finset ℕ} {U V Y Z : List ℕ} {N : ℕ}
    (primeU : ∀ q ∈ U, q.Prime) (cl : ∀ p ∈ P, p < N → p ∈ U)
    (s1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (s3 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (yes_mem : ∀ r ∈ Y, r ∈ P) (no_mem : ∀ r ∈ Z, r ∉ P)
    (row : U.all (fun p => V.contains p || Z.contains p ||
      U.any (fun q => decide (q ∣ p+1 ∧ q<p ∧ q≠2 ∧ q≠11) &&
        (!V.contains q || Y.any (fun r => decide (q ∣ r+1 ∧ p≠r))))) = true) :
    ∀ p ∈ P, p<N → p ∈ V := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hN
    have hrow := List.all_eq_true.mp row p (cl p hp hN)
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hrow
    rcases hrow with ((hV | hZ) | ⟨q,hq,⟨hd,hlt,h2,h11⟩,bad⟩)
    · exact hV
    · exact (no_mem p hZ hp).elim
    · rcases bad with hV | ⟨r,hr,hd',hne⟩
      · have yes := List.contains_iff_mem.mpr (ih q hlt (s1 q (primeU q hq) h2 h11 p hp hd) (by omega))
        exact Bool.noConfusion (hV.symm.trans yes)
      · exact (hne (s3 q (primeU q hq) h2 h11 p hp r (yes_mem r hr) hd hd')).elim

theorem envelope_impossible {P : Finset ℕ} {k m e : ℕ} (V : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm : k ≤ m) (he : 6 ≤ e)
    (cl : ∀ p ∈ P, p<43999 → p∈V)
    (num : (1+1/(2:ℚ)^k)*(1+1/(11:ℚ)^6) * (∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
        ((44000:ℚ)/43998)^V.length * ((44000:ℚ)/43996)^5 * ((11:ℚ)^5/(11^5-5)) < 2) : False := by
  classical
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have hns : ∀ {q : ℕ}, q ≠ 11 → q ∉ ({11}:Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  have tail := upper_tail (X:=V) (N:=43999) (J:=5) (by decide) (by decide) hP
    (fun c hc hc2 h11 => s1 c hc hc2 (hns h11)) (fun c hc hc2 h11 => s3 c hc hc2 (hns h11)) cl
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have hbal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at hbal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at hbal
  have hmk : (1:ℚ)/2^m ≤ 1/2^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have he6 : (1:ℚ)/11^e ≤ 1/11^6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have ht : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      ((44000:ℚ)/43998)^V.length * (((44000:ℚ)/43996)^5 * ((11:ℚ)^5/(11^5-5))) := by
    convert tail using 1; norm_num
  have low : (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e) ≤ (1+1/(2:ℚ)^k)*(1+1/(11:ℚ)^6) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have le := mul_le_mul low (mul_le_mul small ht (Finset.prod_nonneg fun p _ => pos p)
      (Finset.prod_nonneg fun p _ => pos p))
      (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
      (by positivity)
  rw [hbal] at le
  exact (not_lt_of_ge le) (by simpa only [W,mul_assoc] using num)

theorem with_primes {k n t d : ℕ} (hk : 12 ≤ k) (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : k ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (hdp : d.Prime) (hd2 : d ≠ 2) (hd11 : d ≠ 11) (hd : d ∣ n) (hseven : 7 ∣ n)
    (force : ∀ (P : Finset ℕ) (m e : ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p →
      k ≤ m → 6 ≤ e → (∀ p ∈ P, p < 43999 → p ∈ candidates) →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P, q ∣ p+1 → q ∈ P) →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r) →
      (∀ r ∈ ([3,5,7,31,61,127,d] : List ℕ), r ∈ P) → 13 ∉ P →
      (∀ r ∈ P, ¬5 ∣ r+1 ∧ ¬61 ∣ r+1) → t ∈ P) : t ∣ n := by
  classical
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  have hzn : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr11 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have no11 : 11 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self _)
  have mem {p : ℕ} (hp : p∈P) : p∈n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  obtain ⟨s1,s2,s3,_,_,_,s7,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have no13 : 13 ∉ P := fun hp => h13 (Nat.dvd_of_mem_primeFactors (mem hp))
  have triv {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h11 : p ≠ 11) (hdvd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hdvd,h.2.ne'⟩⟩,
      fun hmem => h11 (Finset.mem_singleton.mp hmem)⟩
  have h5 := s2 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one h4)
  have hd61 : 61 ∣ 1+11^e := (show 61 ∣ 1+11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) he4)
  have h61 := s7 61 (by decide) (by decide) (by decide) hd61
  have h3 := s1 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have h31 := s1 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
  have h7 := triv (by decide : Nat.Prime 7) (by decide) (by decide) hseven
  have h127 := (must_primes hP no11 no13 E (hk.trans hm) h6 h4 he4).1
  have hdm := triv hdp hd2 hd11 hd
  have hns {q : ℕ} (hq : q ≠ 11) : q ∉ ({11}:Finset ℕ) := fun hx => hq (Finset.mem_singleton.mp hx)
  refine Nat.dvd_of_mem_primeFactors (mem ?_)
  apply force P m e hP E hm h6 (global_candidates hP no11 no13 (source_rules hP E h4 he4))
    (fun c hc h2 h11 => s1 c hc h2 (hns h11)) (fun c hc h2 h11 => s3 c hc h2 (hns h11))
  · simp only [List.forall_mem_cons]
    exact ⟨h3,h5,h7,h31,h61,h127,hdm,List.forall_mem_nil _⟩
  · exact no13
  · intro r hr
    have hsource := source_rules hP E h4 he4 r hr
    exact ⟨fun hdv => (hsource 5 (by decide) (by decide) (by decide) hdv).2.1.2.2.1 rfl,
      fun hdv => (hsource 61 (by decide) (by decide) (by decide) hdv).2.1.2.2.2 rfl⟩

end Envelope42452
namespace Envelope42452
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Prior numerical investigation: Left to Solve note #202150. The proofs below
-- permit the full range m ≥ 12, m ≡ 2 mod 4 and do not assume 43 ∣ n.

theorem forced_223_241 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 12 ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (hd : 223 ∣ n) (hs : 7 ∣ n) : 241 ∣ n := by
  apply with_primes (k:=14) (by decide) h hS h6 he4 h4 (by omega) h13
    (by decide : Nat.Prime 223) (by decide) (by decide) hd hs
  intro P m e hP E hm he cl s1 s3 yes no13 _
  classical
  by_contra ht
  have no : ∀ r ∈ ([13,241] : List ℕ), r ∉ P := by
    simp only [List.forall_mem_cons]
    exact ⟨no13, ht, List.forall_mem_nil _⟩
  have primeU := candidate_primes
  let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271]
  exact envelope_impossible V hP E hm he
    (shrink_envelope (V := V) primeU cl s1 s3 yes no (by decide)) (by decide +kernel)
#print axioms forced_223_241

theorem forced_307_241 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 12 ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (hd : 307 ∣ n) (hs : 7 ∣ n) : 241 ∣ n := by
  apply with_primes (k:=14) (by decide) h hS h6 he4 h4 (by omega) h13
    (by decide : Nat.Prime 307) (by decide) (by decide) hd hs
  intro P m e hP E hm he cl s1 s3 yes no13 _
  classical
  by_contra ht
  have no : ∀ r ∈ ([13,241] : List ℕ), r ∉ P := by
    simp only [List.forall_mem_cons]
    exact ⟨no13, ht, List.forall_mem_nil _⟩
  have primeU := candidate_primes
  let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 307, 613, 967, 1933, 4903, 5323, 5503, 8191, 16381, 30271]
  exact envelope_impossible V hP E hm he
    (shrink_envelope (V := V) primeU cl s1 s3 yes no (by decide)) (by decide +kernel)
#print axioms forced_307_241

theorem forced_307_613 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 12 ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (hd : 307 ∣ n) (hs : 7 ∣ n) : 613 ∣ n := by
  apply with_primes (k:=14) (by decide) h hS h6 he4 h4 (by omega) h13
    (by decide : Nat.Prime 307) (by decide) (by decide) hd hs
  intro P m e hP E hm he cl s1 s3 yes no13 _
  classical
  by_contra ht
  have no : ∀ r ∈ ([13,613] : List ℕ), r ∉ P := by
    simp only [List.forall_mem_cons]
    exact ⟨no13, ht, List.forall_mem_nil _⟩
  have primeU := candidate_primes
  by_cases h5503 : 5503 ∈ P
  · let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 241, 307, 967, 1933, 5323, 5503, 8191, 16381]
    have known : ∀ r ∈ (5503 :: [3, 5, 7, 31, 61, 127, 307] : List ℕ), r ∈ P :=
      List.forall_mem_cons.mpr ⟨h5503,yes⟩
    exact envelope_impossible V hP E hm he
      (shrink_envelope (V := V) primeU cl s1 s3 known no (by decide)) (by decide +kernel)
  · let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 241, 307, 967, 1933, 5323, 8191, 16381, 30271]
    have absent : ∀ r ∈ (5503 :: [13,613] : List ℕ), r ∉ P :=
      List.forall_mem_cons.mpr ⟨h5503,no⟩
    exact envelope_impossible V hP E hm he
      (shrink_envelope (V := V) primeU cl s1 s3 yes absent (by decide)) (by decide +kernel)
#print axioms forced_307_613

end Envelope42452

namespace Envelope42452
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

-- The endpoint injection in upper_tail from PR #42452, with a restricted codomain.
theorem upper_tail_available {P : Finset ℕ} {X A : List ℕ} {N J : ℕ} (hN5 : 5 ≤ N) (hJ : 5 < 11^J)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (havail : ∀ c ∈ X, c.Prime → c≠2 → c≠11 → ∀ q ∈ P, q ∉ X → c ∣ q+1 → c ∈ A)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ A.length * ((((N:ℚ)+1)/((N:ℚ)-3))^J * ((11:ℚ)^J/(11^J-5))) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({11} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({11} : Finset ℕ) → c ≠ 11 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 11 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ A := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact havail _ hcX hc hc2 hcz q hqP (hQX q (hRQ q hq)) (hg q).1
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ A.length := by
    refine (Finset.card_le_card_of_injOn g (t := A.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)

  have hsmooth := smooth_tail (R.filter (fun q => ¬ g q ≠ 1)) N J hN5 hJ
    (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp hq).1))
    (fun q hq => two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc hc2 hd)))
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul (hprodA.trans (pow_le_pow_right₀ hBN1 hcardA)) hsmooth
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
    (pow_nonneg (zero_le_one.trans hBN1) _)


theorem envelope_impossible_available {P : Finset ℕ} {k m e : ℕ} (V A : List ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm : k ≤ m) (he : 6 ≤ e)
    (havail : ∀ c ∈ V, c.Prime → c≠2 → c≠11 → ∀ q ∈ P, q ∉ V → c ∣ q+1 → c ∈ A)
    (cl : ∀ p ∈ P, p<43999 → p∈V)
    (num : (1+1/(2:ℚ)^k)*(1+1/(11:ℚ)^6) * (∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
        ((44000:ℚ)/43998)^A.length * ((44000:ℚ)/43996)^5 * ((11:ℚ)^5/(11^5-5)) < 2) : False := by
  classical
  obtain ⟨s1,_,s3,_⟩ := facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have hns : ∀ {q : ℕ}, q ≠ 11 → q ∉ ({11}:Finset ℕ) := fun h x => h (Finset.mem_singleton.mp x)
  have tail := upper_tail_available (X:=V) (N:=43999) (J:=5) (by decide) (by decide) hP
    (fun c hc hc2 h11 => s1 c hc hc2 (hns h11)) (fun c hc hc2 h11 => s3 c hc hc2 (hns h11)) havail cl
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have small : ∏ p ∈ P.filter (fun p => p ∈ V), W p ≤ ∏ p ∈ V.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => List.mem_toFinset.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => by dsimp [W]; positivity)
      (fun p _ _ => by dsimp [W]; exact le_add_of_nonneg_right (by positivity))
  have hbal := balance_q hP E
  change (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e)*(∏ p ∈ P,W p)=2 at hbal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ V) W] at hbal
  have hmk : (1:ℚ)/2^m ≤ 1/2^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have he6 : (1:ℚ)/11^e ≤ 1/11^6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have ht : ∏ p ∈ P.filter (fun p => p ∉ V), W p ≤
      ((44000:ℚ)/43998)^A.length * (((44000:ℚ)/43996)^5 * ((11:ℚ)^5/(11^5-5))) := by
    convert tail using 1; norm_num
  have low : (1+1/(2:ℚ)^m)*(1+1/(11:ℚ)^e) ≤ (1+1/(2:ℚ)^k)*(1+1/(11:ℚ)^6) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have pos : ∀ p : ℕ, 0 ≤ W p := fun p => by dsimp [W]; positivity
  have le := mul_le_mul low (mul_le_mul small ht (Finset.prod_nonneg fun p _ => pos p)
      (Finset.prod_nonneg fun p _ => pos p))
      (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
      (by positivity)
  rw [hbal] at le
  exact (not_lt_of_ge le) (by simpa only [W,mul_assoc] using num)


theorem available_row {P : Finset ℕ} {V A Y : List ℕ}
    (yes_mem : ∀ r ∈ Y, r ∈ P)
    (s3 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (ban : ∀ r ∈ P, ¬5 ∣ r+1 ∧ ¬61 ∣ r+1)
    (row : V.all (fun c => A.contains c || (c == 5) || (c == 61) ||
      Y.any (fun r => V.contains r && decide (c ∣ r+1))) = true) :
    ∀ c ∈ V, c.Prime → c≠2 → c≠11 → ∀ q ∈ P, q ∉ V → c ∣ q+1 → c ∈ A := by
  intro c hc cp h2 h11 q hq hn hd
  have hrow := List.all_eq_true.mp row c hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hrow
  rcases hrow with (((ha | rfl) | rfl) | ⟨r, hr, hrv, hdr⟩)
  · exact ha
  · exact ((ban q hq).1 hd).elim
  · exact ((ban q hq).2 hd).elim
  · exact (hn ((s3 c cp h2 h11 q hq r (yes_mem r hr) hd hdr).symm ▸ hrv)).elim

end Envelope42452
namespace Envelope42452
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem forced_223_967 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 12 ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (hd : 223 ∣ n) (hs : 7 ∣ n) : 967 ∣ n := by
  apply with_primes (k:=14) (by decide) h hS h6 he4 h4 (by omega) h13
    (by decide : Nat.Prime 223) (by decide) (by decide) hd hs
  intro P m e hP E hm he cl s1 s3 yes no13 ban
  classical
  by_contra ht
  have no : ∀ r ∈ ([13,967] : List ℕ), r ∉ P := by
    simp only [List.forall_mem_cons]
    exact ⟨no13, ht, List.forall_mem_nil _⟩
  have primeU := candidate_primes
  by_cases hx : 1783 ∈ P
  · let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 241, 1783, 5323, 5503, 8191, 16381, 30271]
    let A : List ℕ := [43, 127, 241, 1783, 5323, 5503, 8191, 16381, 30271]
    have refs : ∀ r ∈ (1783 :: [3, 5, 7, 31, 61, 127, 223] : List ℕ), r ∈ P := List.forall_mem_cons.mpr ⟨hx,yes⟩
    exact envelope_impossible_available V A hP E hm he
      (available_row refs s3 ban (by decide))
      (shrink_envelope (V:=V) primeU cl s1 s3 refs no (by decide)) (by decide +kernel)
  · let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 223, 241, 5323, 5503, 8191, 9811, 16381, 30271]
    let A : List ℕ := [43, 127, 223, 241, 5323, 5503, 8191, 9811, 16381, 30271]
    have missed : ∀ r ∈ (1783 :: [13,967] : List ℕ), r ∉ P := List.forall_mem_cons.mpr ⟨hx,no⟩
    exact envelope_impossible_available V A hP E hm he
      (available_row yes s3 ban (by decide))
      (shrink_envelope (V:=V) primeU cl s1 s3 yes missed (by decide)) (by decide +kernel)
#print axioms forced_223_967

theorem forced_307_967 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4=2)
    (h4 : padicValNat 2 n % 4=2) (hm : 12 ≤ padicValNat 2 n) (h13 : ¬13∣n)
    (hd : 307 ∣ n) (hs : 7 ∣ n) : 967 ∣ n := by
  apply with_primes (k:=14) (by decide) h hS h6 he4 h4 (by omega) h13
    (by decide : Nat.Prime 307) (by decide) (by decide) hd hs
  intro P m e hP E hm he cl s1 s3 yes no13 ban
  classical
  by_contra ht
  have no : ∀ r ∈ ([13,967] : List ℕ), r ∉ P := by
    simp only [List.forall_mem_cons]
    exact ⟨no13, ht, List.forall_mem_nil _⟩
  have primeU := candidate_primes
  by_cases hx : 5503 ∈ P
  · let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 4903, 5323, 5503, 8191, 16381]
    let A : List ℕ := [127, 241, 307, 613, 4903, 5323, 5503, 8191, 16381]
    have refs : ∀ r ∈ (5503 :: [3, 5, 7, 31, 61, 127, 307] : List ℕ), r ∈ P := List.forall_mem_cons.mpr ⟨hx,yes⟩
    exact envelope_impossible_available V A hP E hm he
      (available_row refs s3 ban (by decide))
      (shrink_envelope (V:=V) primeU cl s1 s3 refs no (by decide)) (by decide +kernel)
  · let V : List ℕ := [3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 4903, 5323, 8191, 16381, 30271]
    let A : List ℕ := [43, 127, 241, 307, 613, 4903, 5323, 8191, 16381, 30271]
    have missed : ∀ r ∈ (5503 :: [13,967] : List ℕ), r ∉ P := List.forall_mem_cons.mpr ⟨hx,no⟩
    exact envelope_impossible_available V A hP E hm he
      (available_row yes s3 ban (by decide))
      (shrink_envelope (V:=V) primeU cl s1 s3 yes missed (by decide)) (by decide +kernel)
#print axioms forced_307_967
end Envelope42452

-- Reuses @AlfredMelson’s PR #42452; numerical antecedent: note #202150.
