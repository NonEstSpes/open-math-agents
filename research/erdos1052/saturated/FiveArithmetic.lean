import FiveRoots
namespace Five
open Finset

theorem no25 {Q : Finset ℕ} {a b : ℕ} (ha : Odd a) (hQ : ∀ p∈Q,p.Prime)
    (hE : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : ¬25∣a := by
  rintro ⟨k,hk⟩
  have hprod : Odd (25*k) := hk ▸ ha
  have odd := (Nat.odd_mul.mp hprod).2
  have hit : 4051∣2^a+1 := by
    rw [hk,pow_mul]
    exact (by decide : 4051∣2^25+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^25) 1)
  have h4051 := (Residual243.seed hQ hE (by norm_num1 : Nat.Prime 4051) (by decide) hit).1
  have h1013 := (Residual243.closure hQ hE 1013 (by norm_num1) (by decide) 4051 h4051 (by decide)).1
  have sum := single_le_sum (f:=fun p : ℕ => (p+1).factorization 13) (fun _ _ => Nat.zero_le _) h1013
  have val := ((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization (by decide : (1013+1:ℕ)≠0)).mp (by decide : 13^2∣1013+1)
  change 2 ≤ (1013+1:ℕ).factorization 13 at val
  have h := Residual243.balance hQ 13 (by decide) (by decide) hE
  split_ifs at h <;> omega

theorem rank_of_five {a : ℕ} (large : 5<a) (five : 5∣a) (sq : ¬25∣a) : 2≤a.primeFactors.card := by
  obtain ⟨k,hk⟩ := five
  have kn : k≠1 := by omega
  let r := k.minFac
  have hr : r.Prime := Nat.minFac_prime kn
  have rk : r∣k := Nat.minFac_dvd k
  have rne : 5≠r := by
    intro he
    rw [← he] at rk
    obtain ⟨t,ht⟩ := rk
    apply sq
    exact ⟨t,by omega⟩
  have sub : ({5,r}:Finset ℕ) ⊆ a.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,⟨k,hk⟩,by omega⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr,rk.trans ⟨5,by omega⟩,by omega⟩
  simpa [rne] using card_le_card sub
end Five
#print axioms Five.no25
#print axioms Five.rank_of_five
