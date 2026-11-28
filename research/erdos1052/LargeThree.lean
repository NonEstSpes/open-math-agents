import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
/-! Modular exclusions for the odd exponent of the sole repeated odd prime in a unitary perfect number. -/
namespace ThreeSieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset
theorem obstruction {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (ho : Odd (n.factorization 3)) {d q c : ℕ} (hq : q.Prime) (hc : c.Prime)
    (lq : 5≤q) (lc : 5≤c) (hs : q∣3^d+1) (sq : c*c∣q+1) : ¬d∣n.factorization 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2≠0)).trans (((hiff 3).mpr rfl).2.2)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by decide) hs'
  rintro ⟨k,hk⟩
  have odd := (Nat.odd_mul.mp (hk ▸ ho : Odd (d*k))).2
  have hit : q∣1+3^n.factorization 3 := by
    rw [add_comm,hk,pow_mul]
    exact hs.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (3^d) 1)
  have hK : ∀ r : ℕ, r.Prime → r∣3^n.factorization 3 → r∈({3} : Finset ℕ) := by
    intro r hr hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_,_,_,_,_,square,seed,_⟩ := facts hP hK E
  have qm := seed q hq (by omega) (by simp;omega) hit
  exact square c hc (by omega) (by simp;omega) q qm sq
set_option exponentiation.threshold 8192 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem prohibited {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (odd : Odd (n.factorization 3)) :
    ∀ d ∈ ([683,797,829,887,911,1277,1367,1733,2203,2411,2579,2803,2879,3203,3307,3593,3691,3929,4091,4133,4933,5879] : List ℕ), ¬d∣n.factorization 3 := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact obstruction h hiff odd (q:=4099) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=23911) (c:=7) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=9949) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=5323) (c:=11) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=32797) (c:=23) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=30649) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=123031) (c:=13) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=10399) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=145399) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=43399) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=30949) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=184999) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=34549) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=19219) (c:=31) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=19843) (c:=11) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=21559) (c:=7) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=22147) (c:=7) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=47149) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=24547) (c:=19) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=24799) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=29599) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact obstruction h hiff odd (q:=70549) (c:=5) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
end ThreeSieve
#print axioms ThreeSieve.prohibited
