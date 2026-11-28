import PrimePowerResidue
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Number of prime divisors of the binary exponent in the residual 243 balance

The squarefree cyclotomic residue is due to @aroth01 (board note 88733).
The successor valuation and the use of primitive multiplicative orders
are adapted from @witeg4 (see note 199581, commit f44814d9).
Taking every nonempty subset of the prime support produces distinct
seed primes. Successor uniqueness then injects these into the
available valuation at three.
-/

namespace ResidualCyclo

theorem cast_pow_neg {p e : ℕ} (h : p ∣ 2^e+1) : (2 : ZMod p)^e = -1 := by
  have hzero := (ZMod.natCast_eq_zero_iff (2^e+1) p).mpr h
  push_cast at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem prime_classes {p e : ℕ} (hp : p.Prime) (he : Odd e) (h : p ∣ 2^e+1) :
    p%8=1 ∨ p%8=3 := by
  have hepos : 0 < e := he.pos
  have hp2 : p ≠ 2 := by
    rintro rfl
    have ht := dvd_pow_self 2 hepos.ne'
    omega
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  obtain ⟨k,hk⟩ := he
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  have hpow := cast_pow_neg h
  calc
    (-2 : ZMod p) = 2 * (2:ZMod p)^e := by rw [hpow]; ring
    _ = (2:ZMod p)^(e+1) := (pow_succ' ..).symm
    _ = (2:ZMod p)^(k+1) * 2^(k+1) := by rw [← pow_add]; congr 1; omega

private theorem prime_product_one : ∀ m : ℕ, m ≠ 0 →
    (∀ p, p.Prime → p ∣ m → p%8=1) → m%8=1 := by
  apply Nat.recOnMul
  · simp
  · intro _ _; decide
  · intro p hp _ hall
    exact hall p hp dvd_rfl
  · intro x y hx hy hm hall
    rw [Nat.mul_mod,hx (left_ne_zero_of_mul hm) (fun p hp hd => hall p hp (hd.trans (dvd_mul_right ..))),
      hy (right_ne_zero_of_mul hm) (fun p hp hd => hall p hp (hd.trans (dvd_mul_left ..)))]

theorem extract {m e : ℕ} (hm : m%8=3) (he : Odd e) (hd : m ∣ 2^e+1) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p%8=3 := by
  by_contra! h
  have hh := prime_product_one m (by omega) fun p hp hd' =>
    (prime_classes hp he (hd'.trans hd)).resolve_right (h p hp hd')
  omega

end ResidualCyclo

/-! The squarefree-index residue observed in @aroth01's note 88733. -/
namespace ResidualCyclo
open Polynomial Finset

private theorem pow_eq_zero_mod_eight {p : ℕ} (hp : p.Prime) (h2 : p≠2) :
    (2 : ZMod 8)^p=0 := by
  have : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le this
  rw [hk,pow_add,show (2:ZMod 8)^3=0 from by decide,zero_mul]

theorem index_product_mod_eight (S : Finset ℕ)
    (prime : ∀ p∈S, p.Prime ∧ p≠2) :
    (cyclotomic (2 * ∏ q∈S,q) (ZMod 8)).eval 2 = 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cyclotomic_two]; decide
  | @insert p S hout ih =>
    obtain ⟨hp,h2⟩ := prime p (mem_insert_self ..)
    have hS := fun q hq => prime q (mem_insert_of_mem hq)
    have hres := ih hS
    have hpos : 0 < ∏ q∈S,q := prod_pos (fun q hq => (hS q hq).1.pos)
    have hn : ¬p∣2*(∏ q∈S,q) := by
      intro d
      rcases hp.dvd_mul.mp d with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      exact hout (((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hdiv) ▸ hq)
    have eq := congrArg (Polynomial.eval (2:ZMod 8))
      (cyclotomic_expand_eq_cyclotomic_mul hp hn (ZMod 8))
    rw [expand_eval,pow_eq_zero_mod_eight hp h2,← coeff_zero_eq_eval_zero,
      cyclotomic_coeff_zero _ (by omega),eval_mul,hres] at eq
    rw [prod_insert hout,show 2*(p*(∏ q∈S,q))=(2*(∏ q∈S,q))*p from by ring]
    exact (show ∀ z : ZMod 8, 1=z*3 → z=3 from by decide) _ eq

end ResidualCyclo

namespace ResidualCyclo
open Polynomial Finset
/-- Exact residue at two, for every odd index. -/
theorem cyclotomic_mod_eight {d : ℕ} (hd : Odd d) :
    (cyclotomic (2*d) (ZMod 8)).eval 2 = if Squarefree d then 3 else 1 := by
  by_cases sq : Squarefree d
  · rw [if_pos sq, ← Nat.prod_primeFactors_of_squarefree sq]
    apply index_product_mod_eight
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp,?_⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  rw [if_neg sq] 
  obtain ⟨p,hp,k,hk⟩ : ∃ p, p.Prime ∧ ∃ k, d=p*p*k := by
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push_neg at sq
    exact sq
  have h2 : p≠2 := by rintro rfl; obtain ⟨j,hj⟩ := hd; omega
  have hkpos : 0<k := by
    by_contra! z
    have : d=0 := by simp [hk,show k=0 from by omega]
    simp [this] at hd
  have he : 2*d=(2*(p*k))*p := by rw [hk];ring
  rw [he,← cyclotomic_expand_eq_cyclotomic hp (show p∣2*(p*k) from dvd_mul_of_dvd_right (dvd_mul_right ..) _),
    expand_eval,pow_eq_zero_mod_eight hp h2,← coeff_zero_eq_eval_zero]
  apply cyclotomic_coeff_zero
  have : 0<p*k := Nat.mul_pos hp.pos hkpos
  omega
end ResidualCyclo

namespace Residual243
open Finset
theorem balance {a b : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (c : ℕ) (hc : c.Prime) (hc5 : 5 ≤ c)
    (hE : (2 ^ a + 1) * (∏ p ∈ Q, (p+1)) = 2 ^ b * 243 * (∏ p ∈ Q, p)) :
    (2 ^ a + 1).factorization c + (∑ p ∈ Q, (p+1).factorization c) =
      (if c ∈ Q then 1 else 0) := by
  classical
  have hpQ : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp ↦ (hQ p hp).pos)
  have hsQ : 0 < ∏ p ∈ Q, (p+1) := Finset.prod_pos (fun p _ ↦ Nat.succ_pos p)
  have h2 : ((2:ℕ)^b).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_pow h)
    omega
  have h243 : (243 : ℕ).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [show (243:ℕ)=3^5 by decide]
    intro h
    have := Nat.le_of_dvd (by decide : 0<3) (hc.dvd_of_dvd_pow h)
    omega
  have hprod : (∏ p ∈ Q, p).factorization c = if c ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp ↦ (hQ p hp).ne_zero)]
    calc (∑ p ∈ Q, p.factorization c) = ∑ p ∈ Q, (if p = c then 1 else 0) := by
           apply Finset.sum_congr rfl
           intro p hp
           rw [(hQ p hp).factorization, Finsupp.single_apply]
         _ = _ := by simp
  have he := congrArg (fun n : ℕ ↦ n.factorization c) hE
  change ((2 ^ a + 1) * (∏ p ∈ Q, (p+1))).factorization c =
    (2 ^ b * 243 * (∏ p ∈ Q, p)).factorization c at he
  rw [Nat.factorization_mul (a := 2^a + 1) (by positivity) hsQ.ne',
      Nat.factorization_mul (a := 2^b * 243) (by positivity) hpQ.ne',
      Nat.factorization_mul (a := 2^b) (b := 243) (by positivity) (by decide)] at he
  simpa only [Finsupp.add_apply, h2, h243, hprod, zero_add,
    Nat.factorization_prod_apply (g := fun p : ℕ ↦ p+1) (fun p _ ↦ Nat.succ_ne_zero p)] using he

theorem closure {a b : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q := by
  intro c hc hc5 q hq hd
  have hb := balance hQ c hc hc5 hE
  have hpos : 0 < (q+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  have hle : (q+1).factorization c ≤ ∑ p ∈ Q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) hq
  have hmem : c ∈ Q := by
    by_contra h
    rw [if_neg h] at hb
    omega
  rw [if_pos hmem] at hb
  refine ⟨hmem, ?_⟩
  intro r hr hrd
  by_contra hne
  have hrpos : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) hrd
  have hrle : (r+1).factorization c ≤ ∑ p ∈ Q.erase q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hsplit := Finset.sum_erase_add Q (fun p : ℕ ↦ (p+1).factorization c) hq
  omega

theorem seed {a b c : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hc : c.Prime) (hc5 : 5 ≤ c) (hd : c ∣ 2^a+1) :
    c ∈ Q ∧ ∀ r ∈ Q, ¬ c ∣ r+1 := by
  have hv := balance hQ c hc hc5 hE
  have hpos : 0 < (2^a+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hm : c ∈ Q := by by_contra h; rw [if_neg h] at hv; omega
  refine ⟨hm,?_⟩
  rw [if_pos hm] at hv
  intro r hr h
  have hpos' : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) h
  have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization c)
    (fun _ _ ↦ Nat.zero_le _) hr
  omega

end Residual243

/-! Odd primes shared by a prime-power exponent and its unitary successor. -/
namespace UnitaryExponent
open Finset

private lemma frobenius_iter {q : ℕ} [Fact q.Prime] (y : ZMod q) (s : ℕ) :
    y^(q^s)=y := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

/-- If an odd prime divides x^a+1, its successor valuation is strictly larger
than its valuation in a.  We allow the base x to be any natural number. -/
theorem successor_valuation {q x a : ℕ} (hq : q.Prime) (odd : Odd q)
    (a0 : a≠0) (hit : q∣x^a+1) : padicValNat q a < padicValNat q (x^a+1) := by
  letI : Fact q.Prime := ⟨hq⟩
  let s := padicValNat q a
  have power : q^s ∣ a := (padicValNat_dvd_iff_le a0).mpr le_rfl
  obtain ⟨u,form⟩ := power
  have reform : a=u*q^s := by rw [form,mul_comm]
  let y := x^u
  have eq : x^a=y^(q^s) := by rw [reform,pow_mul]
  have hit' : ((y^(q^s)+1:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (eq ▸ hit)
  push_cast at hit'
  rw [frobenius_iter] at hit'
  have base : q∣y+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hit')
  have notdiv : ¬q∣y := by
    intro hy
    have z : (y:ZMod q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hy
    rw [z,zero_add] at hit'
    exact one_ne_zero hit'
  have lift := padicValNat.pow_add_pow odd (x:=y) (y:=1) base notdiv (odd.pow (n:=s))
  simp only [one_pow] at lift
  have vp : 1≤padicValNat q (y+1) :=
    (padicValNat_dvd_iff_le (by omega : y+1≠0)).mp (by simpa using base)
  have same : padicValNat q (q^s)=s := by simp [padicValNat.pow]
  rw [eq,lift,same]
  change s < _
  omega

theorem square_dvd {q x a : ℕ} (hq : q.Prime) (odd : Odd q) (a0 : a≠0)
    (qa : q∣a) (hit : q∣x^a+1) : q^2∣x^a+1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have exp : 1≤padicValNat q a := (padicValNat_dvd_iff_le a0).mp (by simpa using qa)
  have val := successor_valuation hq odd a0 hit
  exact (padicValNat_dvd_iff_le (by omega : x^a+1≠0)).mpr (by omega)

end UnitaryExponent

/-! The cyclotomic divisibility and order argument below is adapted from @witeg4,
board note 199581, commit f44814d9d3f17f41b2b79141728ffe5577259bbb. -/
namespace OrderBudget
open Polynomial Finset ResidualCyclo
/-- An even-index cyclotomic factor divides the plus binomial at its half-index. -/
theorem half_factor {e : ℕ} (he : 0<e) :
    cyclotomic (2*e) ℤ ∣ (X:ℤ[X])^e+1 := by
  have pos : 0<2*e := by omega
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / ((2*e:ℕ):ℂ))
  have prim : IsPrimitiveRoot z (2*e) := Complex.isPrimitiveRoot_exp (2*e) pos.ne'
  rw [cyclotomic_eq_minpoly prim pos]
  apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral pos)
  have sq : (z^e)^2=1 := by
    rw [← pow_mul,Nat.mul_comm e 2]
    exact prim.pow_eq_one
  have neg := (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt he.ne' (by omega))
  simpa using add_eq_zero_iff_eq_neg.mpr neg

/-- Any prime divisor of such a component reaches the full dyadic seed. -/
theorem reaches_seed {m e q : ℕ} (odd : Odd m) (em : e∣m)
    (h : (q:ℤ)∣(cyclotomic (2*e) ℤ).eval 2) : q∣2^m+1 := by
  have ep : 0<e := Nat.pos_of_dvd_of_pos em (Nat.pos_of_ne_zero (by rintro rfl; simp at odd))
  have ev := Polynomial.eval_dvd (x:=(2:ℤ)) (half_factor ep)
  have small : q∣2^e+1 := by
    have integer : (q:ℤ)∣(2:ℤ)^e+1 := by simpa using h.trans ev
    exact_mod_cast integer
  obtain ⟨k,rfl⟩ := em
  have ko := (Nat.odd_mul.mp odd).2
  rw [pow_mul]
  exact small.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^e) 1)

theorem primitive_order {a d p : ℕ} (ha : Odd a) (hd : d∣a)
    (hp : p.Prime) (h2 : p≠2)
    (cop : ∀ q, q.Prime → q ∣ a → ¬q ∣ 2^a+1)
    (fac : (p:ℤ)∣(cyclotomic (2*d) ℤ).eval 2) : 2*d=orderOf (2:ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hbad : ¬p∣2*d := by
    intro h
    rcases hp.dvd_mul.mp h with t|t
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp t)
    · exact cop _ hp (t.trans hd) (reaches_seed ha hd fac)
  letI : NeZero ((2*d:ℕ):ZMod p) := ⟨fun h => hbad ((ZMod.natCast_eq_zero_iff ..).mp h)⟩
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*d) (ZMod p)).eval 2=0
  have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at lift
  simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr fac)

theorem special_at_subset {a : ℕ} (ha : Odd a)
    (cop : ∀ q, q.Prime → q ∣ a → ¬q ∣ 2^a+1)
    (S : Finset ℕ) (sub : S⊆a.primeFactors) (ne : S.Nonempty) :
    ∃ p, p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p ∧
      2*(∏ q∈S,q) = orderOf (2:ZMod p) := by
  let d := ∏ q∈S,q
  have primes (q) (h : q∈S) := Nat.prime_of_mem_primeFactors (sub h)
  have odd24 (q) (h : q∈S) : q≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors (sub h)))
  have div : d∣a := (Finset.prod_dvd_prod_of_subset S a.primeFactors id sub).trans (Nat.prod_primeFactors_dvd a)
  have hdodd := (Nat.odd_mul.mp (show Odd (d*(a/d)) from by rw [Nat.mul_div_cancel' div]; exact ha)).1
  have dp : 0<d := prod_pos fun q hq => (primes q hq).pos
  have dg : 1<d := by
    obtain ⟨q,hq⟩ := ne
    exact (primes q hq).one_lt.trans_le (Nat.le_of_dvd dp (Finset.dvd_prod_of_mem id hq))
  let z := (cyclotomic (2*d) ℤ).eval 2
  have positive : 0<z := Polynomial.cyclotomic_pos' _ (by decide : (1:ℤ)<2)
  have mod8 : (z:ZMod 8) = 3 := by
    have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 8)) (cyclotomic (2*d) ℤ) 2
    rw [Polynomial.map_cyclotomic_int] at lift
    exact lift.symm.trans (by simpa [d] using index_product_mod_eight S (fun q hq => ⟨primes q hq,odd24 q hq⟩))
  have hzcast : (z.toNat:ℤ) = z := Int.toNat_of_nonneg positive.le
  have modnat : z.toNat%8=3 := by
    have hz8 : (z.toNat:ZMod 8) = 3 := by exact_mod_cast (show ((z.toNat:ℤ):ZMod 8)=3 from by rwa [hzcast])
    simpa [show (3:ZMod 8).val = 3 from by decide] using congrArg ZMod.val hz8
  have zdvd : z.toNat ∣ 2^d+1 := by
    have hdv := Polynomial.eval_dvd (x:=(2:ℤ)) (half_factor dp)
    have hZ : (z.toNat:ℤ)∣(2:ℤ)^d+1 := by simpa [hzcast,z] using hdv
    exact_mod_cast hZ
  obtain ⟨p,hp,hdiv,h8⟩ := extract modnat hdodd zdvd
  have hf : (p:ℤ)∣z := by rw [← hzcast];exact_mod_cast hdiv
  have order := primitive_order ha div hp (by omega) cop hf
  have five : 5≤p := by
    by_contra! h
    have eq : p=3 := by omega
    subst p
    have ord3 : orderOf (2:ZMod 3) ≤ 2 := orderOf_le_of_pow_eq_one (by decide) (by decide)
    omega
  exact ⟨p,hp,reaches_seed ha div hf,h8,five,order⟩
end OrderBudget

namespace OrderBudget
open Finset
theorem count_special {a : ℕ} (ha : Odd a)
    (cop : ∀ q, q.Prime → q ∣ a → ¬q ∣ 2^a+1) :
    ∃ R : Finset ℕ, R.card+1=2^a.primeFactors.card ∧
      ∀ p∈R, p.Prime ∧ p∣2^a+1 ∧ p%8=3 ∧ 5≤p := by
  classical
  let D := a.primeFactors.powerset.erase ∅
  have hs {S} (h : S ∈ D) : S ⊆ a.primeFactors := mem_powerset.mp (mem_of_mem_erase h)
  have pick (S : Finset ℕ) (h : S ∈ D) := special_at_subset ha cop S (hs h)
    (Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase h))
  let f := fun S => if h : S∈D then (pick S h).choose else 0
  have good (S) (h : S∈D) : (f S).Prime ∧ f S∣2^a+1 ∧ f S%8=3 ∧ 5≤f S ∧
      2*(∏ q∈S,q)=orderOf (2:ZMod (f S)) := by
    let P (q : ℕ) : Prop := q.Prime ∧ q∣2^a+1 ∧ q%8=3 ∧ 5≤q ∧
      2*(∏ t∈S,t)=orderOf (2:ZMod q)
    have eq : f S = (pick S h).choose := dif_pos h
    exact Eq.mpr (congrArg P eq) (pick S h).choose_spec
  have inj : (D : Set (Finset ℕ)).InjOn f := by
    intro S hS U hU eq
    have l := (good S hS).2.2.2.2
    have r := (good U hU).2.2.2.2
    rw [eq] at l
    have pr : ∏ q∈S,q = ∏ q∈U,q := by omega
    have same := congrArg Nat.primeFactors pr
    rwa [Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (hs hS hq)),
      Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (hs hU hq))] at same
  refine ⟨D.image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj]
    change (a.primeFactors.powerset.erase ∅).card + 1 = _
    rw [Finset.card_erase_add_one (mem_powerset.mpr (empty_subset ..)),card_powerset]
  · rintro p hp
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := good S hS
    exact ⟨h₁,h₂,h₃,h₄⟩
end OrderBudget

namespace GeneralCapacity
open Residual243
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

def openPrefix (X : Finset ℕ) : Finset ℕ :=
  X.filter (fun q => ∀ p ∈ X, ¬ q ∣ p+1)

/-- Every binary source either uses its own slot or has a unique charged prime
factor of its successor. Internal sources of residue one use an eligible open slot. -/
theorem capacity_at (L : ℕ) {a b : ℕ} {Q X R : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hX : X ⊆ Q)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → L≤p)) :
    R.card ≤ (∑ q ∈ Q \ X, (q+1).factorization 3) +
      ((openPrefix X).filter (fun q => q%3=2)).card +
      ((openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ L≤p)).card := by
  classical
  let A := (Q \ X).filter (fun q => q%3=2)
  let B := (openPrefix X).filter (fun q => q%3=2)
  let C := (openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ L≤p)
  have src (p) (hp : p ∈ R) : p ∈ Q ∧ ∀ r ∈ Q, ¬p ∣ r+1 :=
    seed hQ hE (hR p hp).1 (hR p hp).2.2.2.1 (hR p hp).2.1
  have assign (p) (hp : p ∈ R) : ∃ q ∈ A ∪ B ∪ C,
      q=p ∨ (q.Prime ∧ 5≤q ∧ q ∣ p+1) := by
    obtain ⟨prime,_,mod8,_,h44⟩ := hR p hp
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
      · exact mem_union_right _ (mem_filter.mpr ⟨po,by omega,mod8,h44 (by omega)⟩)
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
        obtain ⟨qq,unique⟩ := closure hQ hE q hq h5 p pq hd'
        refine ⟨q,mem_union_left _ ?_,Or.inr ⟨hq,h5,hd'⟩⟩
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
    rcases h₁ with ep | ⟨hq,h5,hd⟩ <;> rcases h₂ with er | ⟨_,_,hd'⟩
    · exact ep.symm.trans er
    · exact False.elim ((src p hp).2 r (src r hr).1 (ep ▸ hd'))
    · exact False.elim ((src r hr).2 p (src p hp).1 (er ▸ hd))
    · exact ((closure hQ hE _ hq h5 p (src p hp).1 hd).2 r (src r hr).1 hd').symm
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
  change R.card ≤ _ + B.card + C.card
  omega

end GeneralCapacity

namespace OrderBudget
open Finset
theorem residual_rank {Q : Finset ℕ} {a b : ℕ} (ha : Odd a) (no3 : ¬3∣a)
    (hQ : ∀ p∈Q,p.Prime)
    (hE : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) :
    2^a.primeFactors.card ≤ 1+∑ p∈Q,(p+1).factorization 3 := by
  classical
  have cop (q) (hq : Nat.Prime q) (qa : q∣a) (hit : q∣2^a+1) : False := by
    have h2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr qa)
    have h3 : q≠3 := by rintro rfl;exact no3 qa
    have h5 : 5≤q := by have := hq.two_le; obtain ⟨j,hj⟩ := hq.odd_of_ne_two h2; omega
    have square := UnitaryExponent.square_dvd hq (hq.odd_of_ne_two h2) ha.pos.ne' qa hit
    have val := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp square
    have ledger := Residual243.balance hQ q hq h5 hE
    change 2 ≤ (2^a+1).factorization q at val
    split_ifs at ledger <;> omega
  obtain ⟨R,card,spots⟩ := count_special ha cop
  have cap := GeneralCapacity.capacity_at 0 (X:=∅) hQ (empty_subset Q) hE (R:=R) (by
    intro p hp;obtain ⟨pr,hd,mod8,large⟩ := spots p hp;exact ⟨pr,hd,mod8,large,by omega⟩)
  simp [GeneralCapacity.openPrefix] at cap
  omega
end OrderBudget
namespace OrderBudget
theorem at_most_two_prime_factors {Q : Finset ℕ} {a b : ℕ} (ha : Odd a)
    (h3 : ¬3∣a) (hQ : ∀ p∈Q,p.Prime)
    (ledger : ∑ p∈Q,(p+1).factorization 3 = 4)
    (E : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) :
    a.primeFactors.card ≤ 2 := by
  by_contra! many
  have lower : 2^3 ≤ 2^a.primeFactors.card :=
    Nat.pow_le_pow_right (by decide) many
  have bound := residual_rank ha h3 hQ E
  rw [ledger] at bound
  omega
end OrderBudget
#print axioms OrderBudget.at_most_two_prime_factors


namespace ChargeCapacity
open Residual243
open Finset

/-- The prime-factor lemma from the upstream R1.H2.R1 reduction. -/
theorem capacity_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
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

def openPrefix (X : Finset ℕ) : Finset ℕ :=
  X.filter (fun q => ∀ p ∈ X, ¬ q ∣ p+1)

/-- Every binary source either uses its own slot or has a unique charged prime
factor of its successor. Internal sources of residue one use an eligible open slot. -/
theorem capacity_at (L : ℕ) {a b : ℕ} {Q X R : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hX : X ⊆ Q)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^a+1 ∧ (p%3=2 ∨ p%8=3) ∧ 5≤p ∧ (p%3=1 → L≤p)) :
    R.card ≤ (∑ q ∈ Q \ X, (q+1).factorization 3) +
      ((openPrefix X).filter (fun q => q%3=2)).card +
      ((openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ L≤p)).card := by
  classical
  let A := (Q \ X).filter (fun q => q%3=2)
  let B := (openPrefix X).filter (fun q => q%3=2)
  let C := (openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ L≤p)
  have src (p) (hp : p ∈ R) : p ∈ Q ∧ ∀ r ∈ Q, ¬p ∣ r+1 :=
    seed hQ hE (hR p hp).1 (hR p hp).2.2.2.1 (hR p hp).2.1
  have assign (p) (hp : p ∈ R) : ∃ q ∈ A ∪ B ∪ C,
      q=p ∨ (q.Prime ∧ 5≤q ∧ q ∣ p+1) := by
    obtain ⟨prime,_,mod8,_,h44⟩ := hR p hp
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
      · exact mem_union_right _ (mem_filter.mpr ⟨po,by omega,mod8.resolve_left p2,h44 (by omega)⟩)
    · by_cases p2 : p%3=2
      · exact ⟨p,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨pq,px⟩,p2⟩)),Or.inl rfl⟩
      · have mod8 := mod8.resolve_left p2
        obtain ⟨q,hq,hd,hm⟩ := capacity_prime_mod3 ((p+1)/4) (by omega)
        have he : p+1=4*((p+1)/4) := by omega
        have h5 : 5≤q := by
          by_contra! h
          have := hq.two_le
          have eq : q=2 := by omega
          rw [eq] at hd
          omega
        have hd' : q ∣ p+1 := he ▸ dvd_mul_of_dvd_right hd 4
        obtain ⟨qq,unique⟩ := closure hQ hE q hq h5 p pq hd'
        refine ⟨q,mem_union_left _ ?_,Or.inr ⟨hq,h5,hd'⟩⟩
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
    rcases h₁ with ep | ⟨hq,h5,hd⟩ <;> rcases h₂ with er | ⟨_,_,hd'⟩
    · exact ep.symm.trans er
    · exact False.elim ((src p hp).2 r (src r hr).1 (ep ▸ hd'))
    · exact False.elim ((src r hr).2 p (src p hp).1 (er ▸ hd))
    · exact ((closure hQ hE _ hq h5 p (src p hp).1 hd).2 r (src r hr).1 hd').symm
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
  change R.card ≤ _ + B.card + C.card
  omega

end ChargeCapacity
namespace ChargeIndices
open Finset Polynomial OrderBudget

theorem charged_divisor {a d : ℕ} (ha : Odd a) (hd : d∣a) (large : 1<d)
    (cop : ∀ q, q.Prime → q∣a → ¬q∣2^a+1)
    (kind : Squarefree d ∨ ∃ r k : ℕ, r.Prime ∧ r%3=2 ∧ d=r^(k+1)) :
    ∃ p, p.Prime ∧ p∣2^a+1 ∧ (p%3=2 ∨ p%8=3) ∧ 5≤p ∧ 2*d=orderOf (2:ZMod p) := by
  rcases kind with sq|⟨r,k,hr,mod3,rfl⟩
  · have sub : d.primeFactors ⊆ a.primeFactors := Nat.primeFactors_mono hd ha.pos.ne'
    have ne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr large
    obtain ⟨p,hp,div,mod8,five,ord⟩ := special_at_subset ha cop d.primeFactors sub ne
    rw [Nat.prod_primeFactors_of_squarefree sq] at ord
    exact ⟨_,hp,div,Or.inr mod8,five,ord⟩
  have hrOdd : Odd r := hr.odd_of_ne_two (by
    rintro rfl
    have : 2∣a := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hd
    exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr this))
  let z := (cyclotomic (2*r^(k+1)) ℤ).eval 2
  have positive : 0<z := cyclotomic_pos' _ (by decide : (1:ℤ)<2)
  have cast : (z.toNat:ℤ) = z := Int.toNat_of_nonneg positive.le
  have hz3 : (z.toNat:ZMod 3) = 2 := by
    have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 3)) (cyclotomic (2*r^(k+1)) ℤ) 2
    rw [Polynomial.map_cyclotomic_int] at lift
    have hz : (z:ZMod 3) = r := lift.symm.trans (by simpa using prime_power_residue hr hrOdd k)
    have hr3 : (r:ZMod 3) = 2 := ZMod.val_injective 3 (by simpa [show (2:ZMod 3).val=2 from by decide] using mod3)
    exact_mod_cast (show ((z.toNat:ℤ):ZMod 3)=2 from by rw [cast,hz,hr3])
  have m3 : z.toNat%3=2 := by simpa [show (2:ZMod 3).val=2 from by decide] using congrArg ZMod.val hz3
  obtain ⟨p,hp,pd,pm⟩ := ChargeCapacity.capacity_prime_mod3 z.toNat m3
  have fac : (p:ℤ)∣z := by rw [← cast];exact_mod_cast pd
  have seed := reaches_seed ha hd fac
  have h2 : p≠2 := by rintro rfl; have := dvd_pow_self 2 ha.pos.ne';omega
  have five : 5≤p := by have := hp.two_le; omega
  exact ⟨_,hp,seed,Or.inl pm,five,primitive_order ha hd hp h2 cop fac⟩

theorem count_indices {Q D : Finset ℕ} {a b : ℕ} (ha : Odd a) (h3 : ¬3∣a)
    (hQ : ∀ p∈Q,p.Prime)
    (E : (2^a+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p))
    (indices : ∀ d∈D, d∣a ∧ 1<d ∧
      (Squarefree d ∨ ∃ r k : ℕ, r.Prime ∧ r%3=2 ∧ d=r^(k+1))) :
    D.card ≤ ∑ p∈Q,(p+1).factorization 3 := by
  classical
  have cop (q) (hq : Nat.Prime q) (qa : q∣a) (hit : q∣2^a+1) : False := by
    have h2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr qa)
    have h5 : 5≤q := by
      have n3 : q≠3 := by rintro rfl; exact h3 qa
      have := hq.two_le; obtain ⟨j,hj⟩ := hq.odd_of_ne_two h2; omega
    have square := UnitaryExponent.square_dvd hq (hq.odd_of_ne_two h2) ha.pos.ne' qa hit
    have val := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp square
    change 2 ≤ (2^a+1).factorization q at val
    have bal := Residual243.balance hQ q hq h5 E
    split_ifs at bal <;> omega
  have pick (d) (h : d∈D) := charged_divisor ha (indices d h).1 (indices d h).2.1 cop (indices d h).2.2
  let f := fun d => if h : d∈D then (pick d h).choose else 0
  have good (d) (h : d∈D) :
      (f d).Prime ∧ f d∣2^a+1 ∧ (f d%3=2 ∨ f d%8=3) ∧ 5≤f d ∧ 2*d=orderOf (2:ZMod (f d)) := by
    let P (p : ℕ) := p.Prime ∧ p∣2^a+1 ∧ (p%3=2 ∨ p%8=3) ∧ 5≤p ∧ 2*d=orderOf (2:ZMod p)
    have eq : f d = (pick d h).choose := dif_pos h
    exact Eq.mpr (congrArg P eq) (pick d h).choose_spec
  have inj : (D : Set ℕ).InjOn f := by
    intro d hd e he eq
    have v := (good d hd).2.2.2.2
    rw [eq] at v
    have := (good e he).2.2.2.2
    omega
  have cap := ChargeCapacity.capacity_at 0 (X:=∅) hQ (empty_subset Q) E (R:=D.image f) (by
    intro p hp; obtain ⟨d,h,rfl⟩ := mem_image.mp hp
    obtain ⟨pr,div,mod,five,_⟩ := good d h
    exact ⟨pr,div,mod,five,by omega⟩)
  simpa [ChargeCapacity.openPrefix, Finset.card_image_of_injOn inj] using cap
end ChargeIndices
#print axioms ChargeIndices.count_indices
