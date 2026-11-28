import SatCert
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

namespace RankTwo
open Search243
open Finset

private theorem ratioSplit {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (prime : ∀ p ∈ Q, p.Prime)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (hp : Prefix Q X N) :
    128 * (1+1/(2:ℚ)^(b+7)) * (num X:ℚ) *
        (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) = 243 * (X.prod:ℚ) := by
  classical
  let T := Q \ X.toFinset
  let R := ∏ p ∈ T, (1+1/(p:ℚ))
  let D := ∏ p ∈ T, (p:ℚ)
  have sub : X.toFinset ⊆ Q := fun p h => ((hp.2 p).mp (List.mem_toFinset.mp h)).1
  have numX : (∏ p ∈ X.toFinset,(p+1)) = num X := List.prod_toFinset _ hp.1
  have denX : (∏ p ∈ X.toFinset,p) = X.prod := by
    simpa using (List.prod_toFinset (fun p : ℕ => p) hp.1)
  rw [← Finset.prod_sdiff (f:=fun p:ℕ => p+1) sub, ← Finset.prod_sdiff (f:=fun p:ℕ => p) sub,
      numX,denX] at hE
  have e : ((2:ℚ)^(b+7)+1)*((∏ p ∈ T, ((p:ℚ)+1))*(num X:ℚ)) =
      2^b*243*(D*(X.prod:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      T,D] using congrArg (Nat.cast : ℕ → ℚ) hE
  have dpos : 0 < D := Finset.prod_pos fun p hp => by
    exact_mod_cast (prime p (Finset.mem_sdiff.mp hp).1).pos
  have eqR : R*D = ∏ p ∈ T, ((p:ℚ)+1) := by
    dsimp [R,D]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h : 0 < (p:ℚ) := by exact_mod_cast (prime p (Finset.mem_sdiff.mp hp).1).pos
    field_simp
  rw [← eqR] at e
  have e' : ((2:ℚ)^(b+7)+1)*(num X:ℚ)*R = 2^b*243*(X.prod:ℚ) := by
    apply mul_right_cancel₀ dpos.ne'
    linear_combination e
  change 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ)*R = 243*(X.prod:ℚ)
  field_simp
  rw [pow_add] at e' ⊢
  norm_num at e' ⊢
  linear_combination 128*e'

theorem excessRule {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547}:Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (_hb : 64 ≤ b+7) (hp : Prefix Q X N) : 128*num X < 243*X.prod := by
  have eqn := ratioSplit (fun p h => (hQ p h).1) hE hp
  have pos : (0:ℚ) < num X := by
    apply Nat.cast_pos.mpr
    exact List.prod_pos fun n hn => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
      omega
  have oneR : (1:ℚ) ≤ ∏ p ∈ Q \ X.toFinset,(1+1/(p:ℚ)) :=
    Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have ltP : (128:ℚ)*(num X:ℚ) < 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ) := by
    have h : (0:ℚ) < 1/2^(b+7) := by positivity
    nlinarith [mul_pos h pos]
  have bound := ltP.trans_le (le_mul_of_one_le_right (by positivity) oneR)
  rw [eqn] at bound
  exact_mod_cast bound

theorem deficitRule {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547}:Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (hb : 64 ≤ b+7) (hp : Prefix Q X N)
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (1+1/(N:ℚ))^(heads X) * ((((N:ℚ)+1)/((N:ℚ)-1))^(exp X) *
      (((N:ℚ)+1)/((N:ℚ)-3)))) (hN : 4≤N) : ¬goodUpper X N := by
  intro hg
  let t := exp X
  let e := heads X
  change 128*(2^64+1)*num X*(N+1)^(t+1+e) < 243*2^64*X.prod*(N-1)^t*(N-3)*N^e at hg
  have hc : (128:ℚ)*(2^64+1)*(num X:ℚ)*((N:ℚ)+1)^(t+1+e) <
      243*2^64*(X.prod:ℚ)*((N:ℚ)-1)^t*((N:ℚ)-3)*(N:ℚ)^e := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_sub (by omega : 1≤N), Nat.cast_sub (by omega : 3≤N),
      Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_lt (α:=ℚ)).mpr hg
  have hq : (4:ℚ) ≤ N := by exact_mod_cast hN
  have p1 : 0 < (N:ℚ)-1 := by linarith
  have p3 : 0 < (N:ℚ)-3 := by linarith
  have sharp : 128*(1+1/(2:ℚ)^64)*(num X:ℚ) *
      ((1+1/(N:ℚ))^e*((((N:ℚ)+1)/((N:ℚ)-1))^t*(((N:ℚ)+1)/((N:ℚ)-3)))) < 243*(X.prod:ℚ) := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (2:ℚ)^64*((N:ℚ)-1)^t*((N:ℚ)-3)*(N:ℚ)^e by positivity)).mp
    calc _ = (128:ℚ)*(2^64+1)*(num X:ℚ)*((N:ℚ)+1)^(t+1+e) := by
           rw [show 1+1/(N:ℚ)=((N:ℚ)+1)/(N:ℚ) by field_simp]
           rw [pow_add,pow_succ]
           simp only [div_pow]
           field_simp
           <;> ring
         _ < _ := hc
         _ = _ := by ring
  have seed : 1/(2:ℚ)^(b+7) ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)
  have major : 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ) ≤ 128*(1+1/(2:ℚ)^64)*(num X:ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have rat := ratioSplit (fun p h => (hQ p h).1) hE hp
  have bound := mul_le_mul major tail
    (Finset.prod_nonneg fun p _ => show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity) (by positivity)
  exact (not_lt_of_ge (rat ▸ bound)) sharp

end RankTwo
