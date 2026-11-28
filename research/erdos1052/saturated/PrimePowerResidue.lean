import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.ZMod.Basic
namespace ChargeIndices
open Polynomial
theorem prime_power_residue {r : ℕ} (hr : r.Prime) (odd : Odd r) (k : ℕ) :
    (cyclotomic (2*r^(k+1)) (ZMod 3)).eval 2 = r := by
  letI : Fact r.Prime := ⟨hr⟩
  have val (j : ℕ) : (2:ZMod 3)^(r^j) = -1 := by
    rw [show (2:ZMod 3)=-1 from by decide, (odd.pow (n:=j)).neg_one_pow]
  have prodEq := congrArg (Polynomial.eval (2:ZMod 3))
    (cyclotomic_prime_pow_mul_X_pow_sub_one (ZMod 3) r k)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,val] at prodEq
  have one : (cyclotomic (r^(k+1)) (ZMod 3)).eval 2 = 1 := by
    rw [show (-1:ZMod 3)-1=1 from by decide,mul_one] at prodEq
    exact prodEq
  have ndiv := Nat.not_even_iff_odd.mpr (odd.pow (n:=k+1))
  have rel := congrArg (Polynomial.eval (2:ZMod 3))
    (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (fun h => ndiv (even_iff_two_dvd.mpr h)) (ZMod 3))
  rw [expand_eval,show (2:ZMod 3)^2=1 from by decide,eval_one_cyclotomic_prime_pow,
    eval_mul,one,mul_one,Nat.mul_comm] at rel
  exact rel.symm
end ChargeIndices
#print axioms ChargeIndices.prime_power_residue
