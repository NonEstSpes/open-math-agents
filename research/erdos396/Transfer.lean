import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Exponential upper bound for prime-valuation failures in a binomial window

For a fixed width w and cutoff p^(2s+1) ≤ N, the upper density of failure is
at most 16w(s+2)/2^s. This strengthens the polynomial dependence on the
cutoff exponent in note 203846 on the 18-term branch of Erdős 396.

The square cover, single-prime geometric bound and the fixed finite-prime
estimate are reproduced from the Lean research file of CataP97 (commit
98fa7b33c1651a09a8eb386390961896fe10e078, research/erdos396-moderate-prime-tails);
the square cover there credits physbuzz. Our new argument groups primes by
the exponent floor(log_p N) and counts their multiples, so each endpoint
supports ≤2r+2 distinct primes in band r. A telescoping weighted sum
preserves exponential decay after summing the bands.
-/


/-! A quantitative bound for moderate-prime valuation failures in Erdős 396. -/

namespace Erdos396SquareCover

-- Square cover and offset lemmas from @physbuzz in PR #41708.
open Finset

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

end Erdos396SquareCover

namespace Erdos396ModeratePrimeTails

open Finset

private def digit (n p j : ℕ) : ℕ := n / p ^ j % p

private theorem high_digit_carries {n p j : ℕ} (h : p ≤ digit n p j + digit n p j) :
    p ^ (j + 1) ≤ n % p ^ (j + 1) + n % p ^ (j + 1) := by
  have hdiv : n % p ^ (j + 1) / p ^ j = digit n p j := by
    simp only [digit, pow_succ, Nat.mod_mul_right_div_self]
  have hlo := Nat.div_mul_le_self (n % p ^ (j + 1)) (p ^ j)
  rw [hdiv] at hlo
  calc
    p ^ (j + 1) = p * p ^ j := pow_succ' _ _
    _ ≤ (digit n p j + digit n p j) * p ^ j := Nat.mul_le_mul_right _ h
    _ = digit n p j * p ^ j + digit n p j * p ^ j := add_mul _ _ _
    _ ≤ _ := Nat.add_le_add hlo hlo

private theorem one_supply_of_high_digit {n p j : ℕ} (hp : p.Prime)
    (h : (p + 1) / 2 ≤ digit n p j) : 0 < n.centralBinom.factorization p := by
  let M := j + n + n + 2
  have hlog : Nat.log p (n+n) < M :=
    (Nat.log_le_self p (n+n)).trans_lt (by dsimp [M]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_pos.mpr
  exact ⟨j+1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [M]; omega⟩,
    high_digit_carries (by omega)⟩⟩

private def lowDigits (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (range h ×ˢ lowDigits p h k).image fun x => p*x.2+x.1

private theorem card_lowDigits_le (p h k : ℕ) : (lowDigits p h k).card ≤ h^k := by
  induction k with
  | zero => simp [lowDigits]
  | succ k ih =>
    rw [lowDigits, pow_succ']
    exact card_image_le.trans (by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ ih)

private theorem mem_lowDigits {p h k x : ℕ} (hp : 0 < p) (hx : x < p^k)
    (hD : ∀ j < k, digit x p j < h) : x ∈ lowDigits p h k := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [lowDigits, show x = 0 by omega]
  | succ k ih =>
    have hq : x/p < p^k := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have htail (j : ℕ) (hj : j < k) : digit (x/p) p j < h := by
      simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using hD (j+1) (by omega)
    have hhead : x % p < h := by simpa [digit] using hD 0 (Nat.succ_pos k)
    rw [lowDigits]
    exact mem_image.mpr ⟨(x%p,x/p), mem_product.mpr ⟨mem_range.mpr hhead, ih hq htail⟩,
      Nat.div_add_mod x p⟩

private theorem digit_mod_pow {p L n j : ℕ} (hj : j < L) :
    digit (n % p^L) p j = digit n p j := by
  unfold digit
  rw [← Nat.sub_add_cancel hj.le, pow_add, Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private theorem card_periodic_le (R : Finset ℕ) (M N : ℕ) :
    ((range N).filter fun n => n % M ∈ R).card ≤ (N/M+1)*R.card := by
  rw [← card_range (n := N/M+1), ← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n/M,n%M))
  · intro n hn
    obtain ⟨hn, hR⟩ := mem_filter.mp hn
    have hq := Nat.div_le_div_right (c := M) (Nat.le_of_lt (mem_range.mp hn))
    exact mem_product.mpr ⟨mem_range.mpr (by
      change n/M < N/M+1
      omega), hR⟩
  · intro n _ m _ h
    rw [← Nat.div_add_mod n M, ← Nat.div_add_mod m M, Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]

private theorem prime_divides_offset {p n : ℕ} (hp : p.Prime) :
    ∀ w, p ∣ n.descFactorial w → ∃ i < w, p ∣ n-i := by
  intro w
  induction w with
  | zero => simp [hp.not_dvd_one]
  | succ w ih =>
    rw [Nat.descFactorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with hLast | hFirst
    · exact ⟨w, by omega, hLast⟩
    · obtain ⟨i, hi, hD⟩ := ih hFirst
      exact ⟨i, by omega, hD⟩

private theorem offset_eq_remainder {p n i : ℕ} (hin : i ≤ n)
    (hip : i < p) (hD : p ∣ n-i) : n%p = i := by
  have h := Nat.modEq_of_dvd' hin hD
  change i%p = n%p at h
  rw [Nat.mod_eq_of_lt hip] at h
  exact h.symm

noncomputable def singleCopyFailures (N w p : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => w ≤ n ∧
    (n.descFactorial w).factorization p = 1 ∧ n.centralBinom.factorization p = 0

private def lowerResidues (p w L : ℕ) : Finset ℕ :=
  (range w ×ˢ lowDigits p ((p+1)/2) L).image fun x => p*x.2+x.1

private theorem card_lowerResidues (p w L : ℕ) :
    (lowerResidues p w L).card ≤ w*((p+1)/2)^L := by
  apply card_image_le.trans
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (card_lowDigits_le _ _ _)

private theorem single_failure_residue {p n w L : ℕ} (hp : p.Prime) (hw : w ≤ p) (hwn : w ≤ n)
    (hD : (n.descFactorial w).factorization p = 1) (hS : n.centralBinom.factorization p = 0) :
    n % p^(L+1) ∈ lowerResidues p w L := by
  obtain ⟨i, hi, hip⟩ := prime_divides_offset hp w
    (Nat.dvd_of_factorization_pos (by omega : 0 < (n.descFactorial w).factorization p).ne')
  have hiEq := offset_eq_remainder (hi.trans_le hwn).le (hi.trans_le hw) hip
  let x := n % p^(L+1)
  let y := x/p
  have hy : y = n/p % p^L := by
    dsimp [y,x]
    rw [pow_succ', Nat.mod_mul_right_div_self]
  have hyLt : y < p^L := by rw [hy]; exact Nat.mod_lt _ (pow_pos hp.pos _)
  have hxMod : x%p = n%p :=
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
  have hLower (j : ℕ) (hj : j < L) : digit y p j < (p+1)/2 := by
    rw [hy, digit_mod_pow hj]
    have hNot : digit n p (j+1) < (p+1)/2 := by
      by_contra! hHigh
      have hCarry := one_supply_of_high_digit hp hHigh
      omega
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using hNot
  refine mem_image.mpr ⟨(x%p,y), mem_product.mpr ⟨?_, mem_lowDigits hp.pos hyLt hLower⟩,
    Nat.div_add_mod x p⟩
  rw [mem_range, hxMod, hiEq]
  exact hi

theorem single_copy_period_bound {p N w L : ℕ} (hp : p.Prime) (hw : w ≤ p)
    (hP : p^(L+1) ≤ N) :
    (singleCopyFailures N w p).card * p^(L+1) ≤ 2*N*w*((p+1)/2)^L := by
  classical
  let M := p^(L+1)
  let R := lowerResidues p w L
  let F := (range N).filter fun n => n%M ∈ R
  have hSub : singleCopyFailures N w p ⊆ F := by
    intro n hn
    obtain ⟨hnR, hnW, hnD, hnS⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnR, single_failure_residue hp hw hnW hnD hnS⟩
  have hQuot := Nat.div_mul_le_self N M
  have hUpper : (N/M+1)*M ≤ 2*N := by
    rw [add_mul, one_mul]
    change M ≤ N at hP
    omega
  calc
    _ ≤ F.card * M := Nat.mul_le_mul_right _ (card_le_card hSub)
    _ ≤ ((N/M+1)*R.card)*M := Nat.mul_le_mul_right _ (card_periodic_le R M N)
    _ = ((N/M+1)*M)*R.card := by ring
    _ ≤ (2*N)*R.card := Nat.mul_le_mul_right _ hUpper
    _ ≤ (2*N)*(w*((p+1)/2)^L) := Nat.mul_le_mul_left _ (card_lowerResidues _ _ _)
    _ = _ := by ring

/-- Each pair of additional base-p digits halves the bound on single-copy failures. -/
theorem single_copy_geometric {p N w r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hw : w ≤ p)
    (hP : p^(2*r+1) ≤ N) :
    (singleCopyFailures N w p).card * p * 2^r ≤ 2*N*w := by
  let H := (p+1)/2
  have hH : 3*H ≤ 2*p := by dsimp [H]; omega
  have hSq : 2*H^2 ≤ p^2 := by
    have hz := Nat.mul_le_mul hH hH
    nlinarith only [hz, Nat.zero_le (H^2)]
  have hPow : 2^r * H^(2*r) ≤ p^(2*r) := calc
    _ = (2*H^2)^r := by rw [mul_pow, pow_mul]
    _ ≤ (p^2)^r := Nat.pow_le_pow_left hSq _
    _ = _ := (pow_mul _ _ _).symm
  have hRaw := single_copy_period_bound hp hw hP
  refine Nat.le_of_mul_le_mul_left (c := p^(2*r)) ?_ (pow_pos hp.pos _)
  calc
    _ = 2^r * ((singleCopyFailures N w p).card * p^(2*r+1)) := by rw [pow_succ]; ring
    _ ≤ 2^r * (2*N*w*H^(2*r)) := Nat.mul_le_mul_left _ hRaw
    _ = (2^r*H^(2*r))*(2*N*w) := by ring
    _ ≤ p^(2*r)*(2*N*w) := Nat.mul_le_mul_right _ hPow

noncomputable def singleCopyTail (N w T d : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => w ≤ n ∧ ∃ p, p.Prime ∧ T < p ∧ p^d ≤ N ∧
    (n.descFactorial w).factorization p = 1 ∧ n.centralBinom.factorization p = 0

private theorem top_digit_is_carry {n p j : ℕ} (hp : 2 ≤ p)
    (hd : digit n p j = p - 1) :
    p^(j+1) ≤ n%p^(j+1) + n%p^(j+1) := by
  apply high_digit_carries
  rw [hd]
  omega

private theorem top_digit_count_le_supply {p : ℕ} (hp : p.Prime) (n B : ℕ) :
    ((range B).filter fun j => digit n p j = p - 1).card ≤ n.centralBinom.factorization p := by
  let L := B + n + n + 2
  have hlog : Nat.log p (n + n) < L :=
    (Nat.log_le_self p (n + n)).trans_lt (by dsimp [L]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_le_card_of_injOn (fun j : ℕ => j + 1)
  · intro j hj
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ j + 1; omega, ?_⟩, top_digit_is_carry hp.two_le hd⟩
    change j + 1 < L
    have hjB := mem_range.mp hj
    dsimp [L]
    omega
  · intro j _ l _ h
    change j + 1 = l + 1 at h
    omega

private def avoidTop (p B : ℕ) : Finset ℕ := lowDigits p (p-1) B

private theorem card_avoidTop_le (p B : ℕ) : (avoidTop p B).card ≤ (p - 1) ^ B :=
  card_lowDigits_le p (p-1) B

private theorem mem_avoidTop_of_digits {p B x : ℕ} (hp : 2 ≤ p) (hx : x < p^B)
    (h : ∀ j < B, digit x p j ≠ p - 1) : x ∈ avoidTop p B := by
  apply mem_lowDigits (by omega) hx
  intro j hj
  have hBound : digit x p j < p := Nat.mod_lt _ (by omega)
  have hNe := h j hj
  omega

private def blockResidues (p s B : ℕ) : Finset ℕ :=
  (range (p ^ s) ×ˢ avoidTop p B).image fun x => p ^ s * x.2 + x.1

private theorem card_blockResidues_le (p s B : ℕ) :
    (blockResidues p s B).card ≤ p ^ s * (p - 1) ^ B := by
  exact card_image_le.trans (by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ (card_avoidTop_le p B))

private theorem mem_blockResidues_of_digits {p B n s : ℕ} (hp : 2 ≤ p)
    (h : ∀ j < B, digit n p (s + j) ≠ p - 1) :
    n % p ^ (s + B) ∈ blockResidues p s B := by
  let x := n % p ^ (s + B)
  let y := x / p ^ s
  have hy : y = n / p ^ s % p ^ B := by
    dsimp [y, x]
    rw [pow_add, Nat.mod_mul_right_div_self]
  have hp0 : 0 < p := by omega
  have hYLt : y < p ^ B := hy ▸ Nat.mod_lt _ (pow_pos hp0 _)
  have hYgood (j : ℕ) (hj : j < B) : digit y p j ≠ p - 1 := by
    rw [hy, digit_mod_pow hj]
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add] using h j hj
  refine mem_image.mpr ⟨(x % p ^ s, y), mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod x (p ^ s)⟩
  · exact mem_range.mpr (Nat.mod_lt _ (pow_pos hp0 _))
  · exact mem_avoidTop_of_digits hp hYLt hYgood

private theorem exists_block_if_supply_small {p n B K : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hSupply : n.centralBinom.factorization p < K) :
    ∃ i ∈ range K, ∀ j < B, digit n p (i * B + j) ≠ p - 1 := by
  classical
  by_contra! no
  have hit (i : Fin K) : ∃ j, j < B ∧ digit n p (i.val * B + j) = p - 1 :=
    no _ (mem_range.mpr i.isLt)
  choose f hf hHit using hit
  let g (i : Fin K) := i.val * B + f i
  have hCard : (univ : Finset (Fin K)).card ≤
      ((range (K * B)).filter fun j => digit n p j = p - 1).card := by
    apply card_le_card_of_injOn g
    · intro i _
      have hEnd := Nat.mul_le_mul_right B (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hEnd
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; have := hf i; omega), hHit i⟩
    · intro i _ j _ hEq
      have hg (l : Fin K) : g l / B = l.val := by
        dsimp [g]
        rw [Nat.mul_comm l.val, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf l), Nat.add_zero]
      exact Fin.ext ((hg i).symm.trans ((congrArg (fun m => m / B) hEq).trans (hg j)))
  have hS := hCard.trans (top_digit_count_le_supply hp n (K * B))
  simp only [card_univ, Fintype.card_fin] at hS
  exact (not_le_of_gt hSupply) hS

private theorem scaled_card_periodic_le (R : Finset ℕ) {M N C : ℕ}
    (hN : M ≤ N) (hR : 2 * C * R.card ≤ M) :
    C * ((range N).filter fun n => n % M ∈ R).card ≤ N := by
  have hh := Nat.mul_le_mul_left (2 * C) (card_periodic_le R M N)
  have ht := Nat.mul_le_mul_left (N / M + 1) hR
  have hu := Nat.div_mul_le_self N M
  have hUpper : (N / M + 1) * M ≤ 2 * N := by
    rw [Nat.add_mul, one_mul]
    omega
  have hh' : 2 * (C * ((range N).filter fun n => n % M ∈ R).card) ≤
      (N / M + 1) * (2 * C * R.card) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  exact Nat.le_of_mul_le_mul_left (hh'.trans (ht.trans hUpper)) (by decide)

private theorem linear_pow_le (u B : ℕ) : (B + u) * u ^ B ≤ u * (u + 1) ^ B := by
  induction B with
  | zero => simp
  | succ b ih =>
    have h : (b + 1 + u) * u ≤ (b + u) * (u + 1) := by
      nlinarith only [Nat.zero_le b]
    calc
      _ = ((b + 1 + u) * u) * u ^ b := by rw [pow_succ']; ring
      _ ≤ ((b + u) * (u + 1)) * u ^ b := Nat.mul_le_mul_right _ h
      _ = ((b + u) * u ^ b) * (u + 1) := by ring
      _ ≤ (u * (u + 1) ^ b) * (u + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem eventually_small_supply {p : ℕ} (hp : p.Prime) (K C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => n.centralBinom.factorization p < K).card ≤ N := by
  classical
  let B := 2 * C * K * (p - 1) + 1
  have hB : 0 < B := Nat.succ_pos _
  have hp' : 0 < p - 1 := by have := hp.two_le; omega
  have hPower : 2 * C * K * (p - 1) ^ B ≤ p ^ B := by
    have hLp := linear_pow_le (p - 1) B
    rw [show p - 1 + 1 = p by have := hp.two_le; omega] at hLp
    have hB' : 2 * C * K * (p - 1) ≤ B + (p - 1) := by dsimp [B]; omega
    have h := (Nat.mul_le_mul_right ((p - 1)^B) hB').trans hLp
    have h' : (p - 1) * (2 * C * K * (p - 1) ^ B) ≤ (p - 1) * p^B := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    exact Nat.le_of_mul_le_mul_left h' hp'
  let E (N i : ℕ) := (range N).filter fun n => n % p ^ (i * B + B) ∈ blockResidues p (i * B) B
  refine ⟨p ^ (K * B), fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => n.centralBinom.factorization p < K) ⊆ (range K).biUnion (E N) := by
    intro n hn
    obtain ⟨hnR, hnS⟩ := mem_filter.mp hn
    obtain ⟨i, hi, hd⟩ := exists_block_if_supply_small hp hB hnS
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hnR, mem_blockResidues_of_digits hp.two_le hd⟩⟩
  have hScale i (hi : i ∈ range K) : (C * K) * (E N i).card ≤ N := by
    apply scaled_card_periodic_le _
    · apply le_trans (b := p ^ (K * B)) _ hN
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.succ_mul] at h
      exact Nat.pow_le_pow_right hp.pos h
    · calc
        _ ≤ 2 * (C * K) * (p ^ (i * B) * (p - 1) ^ B) :=
          Nat.mul_le_mul_left _ (card_blockResidues_le _ _ _)
        _ = p ^ (i * B) * (2 * C * K * (p - 1) ^ B) := by ring
        _ ≤ p ^ (i * B) * p ^ B := Nat.mul_le_mul_left _ hPower
        _ = _ := (pow_add _ _ _).symm
  by_cases hK : K = 0
  · simp [hK]
  have hsum : (C * K) * ((range K).biUnion (E N)).card ≤ K * N := by
    calc
      _ ≤ (C * K) * ∑ i ∈ range K, (E N i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range K, (C * K) * (E N i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range K, N := sum_le_sum hScale
      _ = _ := by simp
  have hfinal : K * (C * ((range K).biUnion (E N)).card) ≤ K * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hfinal (Nat.pos_of_ne_zero hK))

private theorem eventually_large_demand {p : ℕ} (hp : p.Prime) (W C : ℕ) :
    ∃ K L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => W * K < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  let K := 2 * C * W + W + 1
  have hBig : K < p ^ K :=
    (show K < 2 ^ K from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le K)
  have hWK : W ≤ K := by dsimp [K]; omega
  have hCK : 2 * C * W ≤ K := by dsimp [K]; omega
  refine ⟨K, p ^ K, fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => W * K < (n.descFactorial W).factorization p) ⊆
      ((range N).filter fun n => n % p ^ K ∈ range W) := by
    intro n hn
    obtain ⟨hnR, hBigDem⟩ := mem_filter.mp hn
    have hWn : W ≤ n := by
      by_contra! h
      simp [Nat.descFactorial_of_lt h] at hBigDem
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod
      (fun i hi => (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hWn)).ne'),
      Finsupp.finsetSum_apply] at hBigDem
    have hHit : ∃ i ∈ range W, K < (n-i).factorization p := by
      by_contra! hNone
      have h := sum_le_card_nsmul (range W) (fun i => (n-i).factorization p) K hNone
      simp only [card_range, nsmul_eq_mul] at h
      exact (not_lt_of_ge h) hBigDem
    obtain ⟨i, hi, hiV⟩ := hHit
    have hiW := mem_range.mp hi
    have hiLT := hiW.trans_le hWn
    have hiD := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hiLT).ne').mpr hiV.le
    have hMod : i % p ^ K = n % p ^ K := Nat.modEq_of_dvd' hiLT.le hiD
    rw [Nat.mod_eq_of_lt (hiW.trans_le (hWK.trans hBig.le))] at hMod
    exact mem_filter.mpr ⟨hnR, hMod ▸ hi⟩
  refine (Nat.mul_le_mul_left C (card_le_card hSub)).trans
    (scaled_card_periodic_le (range W) hN ?_)
  rw [card_range]
  exact hCK.trans hBig.le

private theorem eventually_fixed_prime {p : ℕ} (hp : p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n =>
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  obtain ⟨K, L₁, hDemand⟩ := eventually_large_demand hp W (2 * C)
  obtain ⟨L₂, hSupply⟩ := eventually_small_supply hp (W * K) (2 * C)
  refine ⟨max L₁ L₂, fun N hN => ?_⟩
  let S := (range N).filter fun n => n.centralBinom.factorization p < W * K
  let D := (range N).filter fun n => W * K < (n.descFactorial W).factorization p
  let F := (range N).filter fun n => n.centralBinom.factorization p < (n.descFactorial W).factorization p
  have hin : F ⊆ S ∪ D := by
    intro n hn
    obtain ⟨hnR, hnLt⟩ := mem_filter.mp hn
    by_cases hd : W * K < (n.descFactorial W).factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hnR, hd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnR, by omega⟩)
  have hsum := Nat.mul_le_mul_left (2 * C) ((card_le_card hin).trans (card_union_le S D))
  rw [Nat.mul_add, Nat.mul_assoc] at hsum
  have hs : 2 * C * S.card ≤ N := hSupply N ((le_max_right _ _).trans hN)
  have hd : 2 * C * D.card ≤ N := hDemand N ((le_max_left _ _).trans hN)
  change C * F.card ≤ N
  omega

/-- For any fixed window width and finite prime set, the endpoints failing
any of those prime comparisons have density zero. The estimate uses only
finite residue counts and Kummer's carry formula. -/
theorem finite_prime_failures_density_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  by_cases hEmpty : P = ∅
  · subst P
    exact ⟨0, by simp⟩
  have hEach (p : ℕ) (hp : p ∈ P) := eventually_fixed_prime (hP p hp) W (C * P.card)
  choose L hL using hEach
  -- The witness function can depend on the membership proof.
  let cutoff (p : ℕ) := if hp : p ∈ P then L p hp else 0
  refine ⟨P.sup cutoff, fun N hN => ?_⟩
  let F (p : ℕ) := (range N).filter fun n =>
    n.centralBinom.factorization p < (n.descFactorial W).factorization p
  have hSub : ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p) ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨hnR, p, hp, hbad⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnR, hbad⟩⟩
  have hTotal : (C * P.card) * (P.biUnion F).card ≤ P.card * N := by
    calc
      _ ≤ (C * P.card) * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (C * P.card) * (F p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, N := by
        apply sum_le_sum
        intro p hp
        have h := (Finset.le_sup (s := P) (f := cutoff) hp).trans hN
        exact hL p hp N (by simpa [cutoff, hp] using h)
      _ = _ := by simp
  have hScaled : P.card * (C * (P.biUnion F).card) ≤ P.card * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hTotal
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hScaled (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)))



end Erdos396ModeratePrimeTails

namespace BandCount
open Finset

theorem band_count (N j : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hlarge : ∀ p ∈ S, N < p^(j+1)) :
    ∑ p ∈ S, N/p ≤ j*N := by
  classical
  have hcount (m : ℕ) (hm : m ∈ range N) :
      (S.filter (fun p ↦ p ∣ m+1)).card ≤ j := by
    by_contra! h
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (show j+1 ≤ _ from h)
    have hn : T.Nonempty := card_pos.mp (by omega)
    let p := T.min' hn
    have hp : p ∈ T := min'_mem T hn
    have hbig := hlarge p (mem_filter.mp (hT hp)).1
    have hprod : p^(j+1) ≤ ∏ q ∈ T, q := by
      rw [← hcard]
      exact T.pow_card_le_prod id p (fun _ hq ↦ min'_le _ _ hq)
    have hsub : T ⊆ (m+1).primeFactors := by
      intro q hq
      obtain ⟨hs,hd⟩ := mem_filter.mp (hT hq)
      exact Nat.mem_primeFactors.mpr ⟨hprime q hs,hd,by omega⟩
    have hdiv : (∏ q ∈ T, q) ∣ m+1 :=
      (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
    have hle := Nat.le_of_dvd (by omega : 0 < m+1) hdiv
    have hm' := mem_range.mp hm
    omega
  calc
    _ = ∑ p ∈ S, ∑ m ∈ range N, (if p ∣ m+1 then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro p _
      simpa only [sum_boole, Nat.cast_id] using (Nat.card_multiples N p).symm
    _ = ∑ m ∈ range N, ∑ p ∈ S, (if p ∣ m+1 then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ _m ∈ range N, j := by
      apply sum_le_sum
      intro m hm
      simpa only [sum_boole, Nat.cast_id] using hcount m hm
    _ = j*N := by simp [Nat.mul_comm]

end BandCount

namespace ExponentialTail
open Finset Erdos396ModeratePrimeTails
open scoped Classical

private theorem block_sum (C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r, 2^r*f r ≤ C*(r+1)) (s k : ℕ) :
    2^s * (∑ i ∈ range k, f (s+i)) ≤ 2*C*(s+2) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ',Nat.add_zero,Nat.mul_add]
    have ht := ih (s+1)
    have hshift : (∑ i ∈ range k, f (s+(i+1))) = ∑ i ∈ range k, f ((s+1)+i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    rw [hshift]
    rw [pow_succ] at ht
    have head := hf s
    nlinarith only [ht,head]

theorem single_tail {N w T s : ℕ} (hN : 0 < N) (hT : 2 ≤ T) (hTw : w ≤ T) :
    2^s * (singleCopyTail N w T (2*s+1)).card ≤ 16*w*N*(s+2) := by
  classical
  let band (r : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ T < p ∧
    p^(2*r+1) ≤ N ∧ N < p^(2*r+3)
  let f (r : ℕ) := ∑ p ∈ band r, (singleCopyFailures N w p).card
  have point (r p : ℕ) (hp : p ∈ band r) :
      2^r*(singleCopyFailures N w p).card ≤ 4*w*(N/p) := by
    obtain ⟨pn,pr,pt,pl,_⟩ := mem_filter.mp hp
    have hne := pr.pos
    have hi : p ≤ N := by simpa [Nat.lt_succ_iff] using mem_range.mp pn
    have hq : 1 ≤ N/p := (Nat.le_div_iff_mul_le hne).mpr (by simpa using hi)
    have hu : N ≤ 2*(N/p)*p := by
      have split := Nat.div_add_mod N p
      have small := Nat.mod_lt N hne
      have grow := Nat.mul_le_mul_left p hq
      nlinarith only [split,small,grow]
    have g := single_copy_geometric (r:=r) pr (by omega) (hTw.trans pt.le) pl
    apply Nat.le_of_mul_le_mul_left (c:=p) _ hne
    calc
      _ = (singleCopyFailures N w p).card*p*2^r := by ring
      _ ≤ 2*N*w := g
      _ ≤ 2*(2*(N/p)*p)*w := by gcongr
      _ = _ := by ring
  have per (r : ℕ) : 2^r*f r ≤ (8*w*N)*(r+1) := by
    have cnt : ∑ p ∈ band r, N/p ≤ (2*r+2)*N := by
      apply BandCount.band_count
      · exact fun p hp => (mem_filter.mp hp).2.1
      · exact fun p hp => (mem_filter.mp hp).2.2.2.2
    calc
      _ = ∑ p ∈ band r, 2^r*(singleCopyFailures N w p).card := by simp only [f,Finset.mul_sum]
      _ ≤ ∑ p ∈ band r, 4*w*(N/p) := sum_le_sum (point r)
      _ = 4*w*(∑ p ∈ band r, N/p) := (Finset.mul_sum ..).symm
      _ ≤ 4*w*((2*r+2)*N) := Nat.mul_le_mul_left _ cnt
      _ = _ := by ring
  let U (i : ℕ) := (band (s+i)).biUnion (singleCopyFailures N w)
  have sub : singleCopyTail N w T (2*s+1) ⊆ (range (N+1)).biUnion U := by
    intro n hn
    obtain ⟨nN,wn,p,pr,pt,pc,p1,p0⟩ := mem_filter.mp hn
    have le := (Nat.le_log_iff_pow_le pr.one_lt hN.ne').mpr pc
    let m := Nat.log p N
    let r := (m-1)/2
    have lo : 2*r+1 ≤ m := by dsimp [r,m]; omega
    have hi : m+1 ≤ 2*r+3 := by dsimp [r,m]; omega
    have sr : s ≤ r := by dsimp [r,m]; omega
    have rN : r ≤ N := by have := Nat.log_le_self p N; dsimp [r,m]; omega
    let i := r-s
    have eq : s+i = r := by dsimp [i]; omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by dsimp [i]; omega),?_⟩
    change n ∈ (band (s+i)).biUnion (singleCopyFailures N w)
    rw [eq]
    have pm : p ≤ N := le_trans (by simpa using Nat.pow_le_pow_right pr.pos (by omega : 1 ≤ 2*s+1)) pc
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,pt,?_,?_⟩,
      mem_filter.mpr ⟨nN,wn,p1,p0⟩⟩
    · exact (Nat.pow_le_pow_right pr.pos lo).trans (Nat.pow_log_le_self _ hN.ne')
    · exact (Nat.lt_pow_succ_log_self pr.one_lt N).trans_le (Nat.pow_le_pow_right pr.pos hi)
  have card : (singleCopyTail N w T (2*s+1)).card ≤ ∑ i ∈ range (N+1), f (s+i) :=
    (card_le_card sub).trans ((card_biUnion_le).trans (sum_le_sum fun i _ => card_biUnion_le))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ card
    _ ≤ _ := block_sum (8*w*N) f per s (N+1)
    _ = _ := by ring
end ExponentialTail
#print axioms ExponentialTail.single_tail

namespace ExponentialTail
open Finset Erdos396ModeratePrimeTails
open scoped Classical

/-- At each fixed window width and cutoff exponent 2s+1, the bad-endpoint
proportion has upper limit at most 16w(s+2)/2^s. K is an arbitrary reciprocal
error tolerance. -/
theorem full_tail (w s : ℕ)
    (single : ∀ N T : ℕ, 0 < N → 2 ≤ T → w ≤ T →
      2^s * (singleCopyTail N w T (2*s+1)).card ≤ 16*w*N*(s+2))
    (K : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M,
      K * (2^s * ((range N).filter fun n => w ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^(2*s+1) ≤ N ∧
        n.centralBinom.factorization p < (n.descFactorial w).factorization p).card)
        ≤ K*(16*w*N*(s+2)) + N := by
  classical
  let C := 2*K*2^s
  let T := C*w+w+2
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hwT : w ≤ T := by dsimp [T]; omega
  have hCT : C*w ≤ T := by dsimp [T]; omega
  let P := (range (T+1)).filter Nat.Prime
  obtain ⟨M, hM⟩ := finite_prime_failures_density_zero P
    (fun p hp => (mem_filter.mp hp).2) w C
  refine ⟨max 1 M,fun N hN => ?_⟩
  let A := (range N).filter fun n => ∃ p ∈ P,
    n.centralBinom.factorization p < (n.descFactorial w).factorization p
  have hA : C*A.card ≤ N := hM N ((le_max_right _ _).trans hN)
  obtain ⟨E,hsize,hcover⟩ := Erdos396SquareCover.square_cover N T w (by omega)
  have hE : C*E.card ≤ N := calc
    _ ≤ C*(w*(N/T)) := Nat.mul_le_mul_left _ hsize
    _ = (C*w)*(N/T) := by ring
    _ ≤ T*(N/T) := Nat.mul_le_mul_right _ hCT
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let D := singleCopyTail N w T (2*s+1)
  have hD : 2^s*D.card ≤ 16*w*N*(s+2) := single N T (by omega) hT hwT
  let F := (range N).filter fun n => w ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^(2*s+1) ≤ N ∧
    n.centralBinom.factorization p < (n.descFactorial w).factorization p
  have hsub : F ⊆ A ∪ E ∪ D := by
    intro n hn
    obtain ⟨hnN,hwN,p,hp,hpow,hfail⟩ := mem_filter.mp hn
    by_cases hsmall : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hnN,p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,hfail⟩))
    by_cases hmulti : 2 ≤ (n.descFactorial w).factorization p
    · have hsq := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hwN).ne').mpr hmulti
      obtain ⟨i,hi,hit⟩ := Erdos396SquareCover.square_offset hp w hwN (by omega) hsq
      exact mem_union_left _ (mem_union_right _ (hcover n (mem_range.mp hnN) hwN i hi p (by omega) hit))
    · exact mem_union_right _ (mem_filter.mpr ⟨hnN,hwN,p,hp,by omega,hpow,by omega,by omega⟩)
  have hcard : F.card ≤ A.card+E.card+D.card := calc
    _ ≤ (A ∪ E ∪ D).card := card_le_card hsub
    _ ≤ (A ∪ E).card+D.card := card_union_le .. 
    _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
  have hrest : (K*2^s)*(A.card+E.card) ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      2*((K*2^s)*(A.card+E.card)) = C*A.card+C*E.card := by dsimp [C]; ring
      _ ≤ 2*N := by omega
  change K*(2^s*F.card) ≤ _
  calc
    _ ≤ K*(2^s*(A.card+E.card+D.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
    _ = K*(2^s*D.card)+(K*2^s)*(A.card+E.card) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hD) hrest

end ExponentialTail

namespace ExponentialTail
open Finset
open scoped Classical
theorem exponential_density (w s K : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M,
      K * (2^s * ((range N).filter fun n => w ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^(2*s+1) ≤ N ∧
        n.centralBinom.factorization p < (n.descFactorial w).factorization p).card)
        ≤ K*(16*w*N*(s+2)) + N :=
  full_tail w s (fun _ _ hN hT hTw => single_tail hN hT hTw) K
end ExponentialTail
#print axioms ExponentialTail.exponential_density

namespace ExponentialTail
open Finset
open scoped Classical

/-- Coarse large-prime tests approximate the count of genuinely divisible
endpoints to exponential accuracy, uniformly in the asymptotic cutoff. The
square-cover argument follows @physbuzz's reduction #41708. -/
theorem transfer_count (w s K : ℕ) : ∃ M : ℕ, ∀ N ≥ M,
    let G := (range N).filter fun n => w ≤ n ∧ ∀ p : ℕ, p.Prime →
      N < p^(2*s+1) → p ∣ n.descFactorial w → p ∣ n.centralBinom
    let S := (range N).filter fun n => w ≤ n ∧ n.descFactorial w ∣ n.centralBinom
    K * (2^s * G.card) ≤ K * (2^s * S.card) + K*(16*w*N*(s+2)) + 2*N := by
  classical
  obtain ⟨L,thin⟩ := exponential_density w s K
  let T := (K*2^s)*w+w+1
  refine ⟨max L (T^(2*s+1)),fun N hN => ?_⟩
  dsimp only
  let B := (range N).filter fun n => w ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^(2*s+1) ≤ N ∧
      n.centralBinom.factorization p < (n.descFactorial w).factorization p
  let S := (range N).filter fun n => w ≤ n ∧ n.descFactorial w ∣ n.centralBinom
  let G := (range N).filter fun n => w ≤ n ∧ ∀ p : ℕ, p.Prime →
      N < p^(2*s+1) → p ∣ n.descFactorial w → p ∣ n.centralBinom
  obtain ⟨E,cap,exc⟩ := Erdos396SquareCover.square_cover N T w (by dsimp [T]; omega)
  have thinB : K*(2^s*B.card) ≤ K*(16*w*N*(s+2))+N := thin N ((le_max_left ..).trans hN)
  have thinE : (K*2^s)*E.card ≤ N := calc
    _ ≤ (K*2^s)*(w*(N/T)) := Nat.mul_le_mul_left _ cap
    _ = ((K*2^s)*w)*(N/T) := by ring
    _ ≤ T*(N/T) := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
    _ ≤ _ := by rw [mul_comm]; exact Nat.div_mul_le_self .. 
  have sub : G ⊆ S ∪ B ∪ E := by
    intro n hh
    obtain ⟨hn,hw,large⟩ := mem_filter.mp hh
    by_cases ok : n.descFactorial w ∣ n.centralBinom
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hw,ok⟩))
    have nz := (Nat.descFactorial_pos.mpr hw).ne'
    have cz := (Nat.centralBinom_pos n).ne'
    have ex : ∃ p, n.centralBinom.factorization p < (n.descFactorial w).factorization p := by
      by_contra! all
      exact ok ((Nat.factorization_le_iff_dvd nz cz).mp all)
    obtain ⟨p,hp⟩ := ex
    have pos : 0 < (n.descFactorial w).factorization p := by omega
    have prime : p.Prime := by
      by_contra notPrime
      exact pos.ne' (Nat.factorization_eq_zero_of_not_prime _ notPrime)
    by_cases cut : p^(2*s+1) ≤ N
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hw,p,prime,cut,hp⟩))
    have above : T < p := by
      by_contra! le
      have := (Nat.pow_le_pow_left le (2*s+1)).trans ((le_max_right ..).trans hN)
      omega
    have supply := prime.factorization_pos_of_dvd cz (large p prime (by omega)
      (Nat.dvd_of_factorization_pos pos.ne'))
    have sq := (prime.pow_dvd_iff_le_factorization nz).mpr
      (show 2 ≤ (n.descFactorial w).factorization p by omega)
    obtain ⟨i,hi,dv⟩ := Erdos396SquareCover.square_offset prime w hw (by dsimp [T] at above; omega) sq
    exact mem_union_right _ (exc n (mem_range.mp hn) hw i hi p above dv)
  have cards : G.card ≤ S.card+B.card+E.card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have tot := Nat.mul_le_mul_left (K*2^s) cards
  change K*(2^s*G.card) ≤ K*(2^s*S.card)+K*(16*w*N*(s+2))+2*N
  calc
    _ = (K*2^s)*G.card := by ring
    _ ≤ (K*2^s)*(S.card+B.card+E.card) := tot
    _ = K*(2^s*S.card)+K*(2^s*B.card)+(K*2^s)*E.card := by ring
    _ ≤ K*(2^s*S.card)+(K*(16*w*N*(s+2))+N)+N :=
      Nat.add_le_add (Nat.add_le_add_left thinB _) thinE
    _ = _ := by ring

end ExponentialTail
#print axioms ExponentialTail.transfer_count
