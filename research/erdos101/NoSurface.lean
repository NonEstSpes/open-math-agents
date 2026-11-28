import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A quantitative bound for plane-curve critical points via the Sylvester determinant, and pruning of collinear triples. Coordinates follow the bivariate equivalence in @DPS0340's parent. -/

namespace CurveCoords
open MvPolynomial
open scoped Polynomial
abbrev Bi := MvPolynomial (Fin 2) ℝ
noncomputable def E : Bi ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans
    ((finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℝ (Fin 1))))
@[simp] theorem EC (r : ℝ) : E (C r) = Polynomial.C (Polynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes];rfl
@[simp] theorem EX0 : E (X 0) = Polynomial.C Polynomial.X := by
  dsimp [E]
  have sw : renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) (X 0) = X 1 := by simp [renameEquiv_apply,rename_X]
  rw [sw,show (1 : Fin 2) = Fin.succ 0 by rfl,finSuccEquiv_X_succ]
  change Polynomial.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom (Polynomial.C (X 0))=_
  rw [Polynomial.map_C];congr 1
  change (uniqueAlgEquiv ℝ (Fin 1)) (monomial (Finsupp.single 0 1) 1)=Polynomial.X
  rw [uniqueAlgEquiv_monomial];ext k;simp [Polynomial.coeff_monomial,Polynomial.coeff_X,eq_comm]
@[simp] theorem EX1 : E (X 1)=Polynomial.X := by
  dsimp [E]
  have sw : renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) (X 1)=X 0 := by simp [renameEquiv_apply,rename_X]
  rw [sw,finSuccEquiv_X_zero];simp
theorem eval_E (Q : Bi) (z : Fin 2 → ℝ) :
    ((E Q).map (Polynomial.evalRingHom (z 0))).eval (z 1) = eval z Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]
theorem deriv_E (Q : Bi) : (E Q).derivative = E (pderiv 1 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [Polynomial.derivative_mul,Derivation.leibniz,hp,pderiv_X] <;> ring
theorem unique_degree (P : MvPolynomial (Fin 1) ℝ) :
    ((uniqueAlgEquiv ℝ (Fin 1)) P).natDegree ≤ P.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  apply coeff_eq_zero_of_totalDegree_lt
  have h : i ≠ 0 := by omega
  simpa [Finsupp.support_single_ne_zero _ h] using hi
theorem degree_E (Q : Bi) : (E Q).natDegree ≤ Q.totalDegree := by
  let w := renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) Q
  change ((finSuccEquiv ℝ 1 w).map _).natDegree ≤ _
  apply Polynomial.natDegree_map_le.trans
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans_eq (totalDegree_renameEquiv _ _)
theorem coeff_degree_E (Q : Bi) (i : ℕ) : ((E Q).coeff i).natDegree ≤ Q.totalDegree := by
  let w := renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) Q
  change (((finSuccEquiv ℝ 1 w).map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).coeff i).natDegree ≤ _
  rw [Polynomial.coeff_map]
  apply (unique_degree _).trans
  by_cases zero : (finSuccEquiv ℝ 1 w).coeff i=0
  · simp [zero]
  have lim := totalDegree_coeff_finSuccEquiv_add_le w i zero
  have eq : w.totalDegree=Q.totalDegree := totalDegree_renameEquiv _ _
  omega
end CurveCoords


namespace CurveBounds
open Polynomial Finset Equiv.Perm
open scoped Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]
theorem degree_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (D : ℕ)
    (hm : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ Fintype.card ι * D := by
  classical
  rw [Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff,true_and,Function.comp_apply,Multiset.mem_map,exists_imp,Finset.mem_univ_val]
  intro g
  calc
    _ ≤ (∏ i, M (g i) i).natDegree := by
      rcases Int.units_eq_one_or (sign g) with sg | sg
      · rw [sg,one_smul]
      · rw [sg,Units.neg_smul,one_smul,natDegree_neg]
    _ ≤ ∑ i, (M (g i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : ι, D := sum_le_sum fun i _ => hm (g i) i
    _ = _ := by simp

theorem degree_resultant (f g : (R[X])[X]) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m+n)*D := by
  change (sylvester f g m n).det.natDegree ≤ _
  apply (degree_det _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases <;> simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]
  all_goals split <;> first | exact hf _ | exact hg _ | simp

end CurveBounds
namespace CurveBounds
open Polynomial Finset
open scoped Polynomial
variable {f : (ℝ[X])[X]}
theorem specialization_ne_zero (prim : f.IsPrimitive) (x : ℝ) :
    f.map (evalRingHom x) ≠ 0 := by
  intro h0
  apply not_isUnit_X_sub_C x (prim _ ((C_dvd_iff_dvd_coeff _ _).mpr ?_))
  intro i
  apply dvd_iff_isRoot.mpr
  have eq := congrArg (fun g : ℝ[X] => g.coeff i) h0
  simpa [Polynomial.IsRoot,coeff_map] using eq

theorem critical_eliminant (irr : Irreducible f) (deg : f.natDegree≠0)
    (D : ℕ) (bd : ∀ i, (f.coeff i).natDegree ≤ D) :
    ∃ r : ℝ[X], r≠0 ∧ r.natDegree ≤ (2*f.natDegree)*D ∧
      ∀ x y : ℝ, (f.map (evalRingHom x)).eval y=0 →
        (f.derivative.map (evalRingHom x)).eval y=0 → r.eval x=0 := by
  classical
  let ι := algebraMap ℝ[X] (FractionRing ℝ[X])
  have inj := FaithfulSMul.algebraMap_injective ℝ[X] (FractionRing ℝ[X])
  have prim := irr.isPrimitive deg
  have irrK : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map prim).mp irr
  have cop : IsCoprime (f.map ι) (f.derivative.map ι) := by
    rw [←Polynomial.derivative_map]; exact irrK.separable
  let r := f.resultant f.derivative
  refine ⟨r,?_,?_,?_⟩
  · intro h0
    apply Polynomial.resultant_ne_zero _ _ cop
    change (f.map ι).resultant (f.derivative.map ι) (f.map ι).natDegree (f.derivative.map ι).natDegree = 0
    rw [natDegree_map_eq_of_injective inj f,natDegree_map_eq_of_injective inj f.derivative, resultant_map_map]
    change ι r=0
    rw [h0,map_zero]
  · apply (degree_resultant f f.derivative _ _ D bd ?_).trans
    · apply Nat.mul_le_mul_right
      have := natDegree_derivative_lt deg
      omega
    · intro i
      rw [coeff_derivative]
      apply (natDegree_mul_le ..).trans
      rw [←Nat.cast_one (R:=ℝ[X]),←Nat.cast_add,Polynomial.natDegree_natCast,Nat.add_zero];exact bd (i+1)
  · intro x y hx hy
    obtain ⟨u,v,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl deg)
    have z := congrArg (fun W : (ℝ[X])[X] => (W.map (evalRingHom x)).eval y) eq
    simpa [r,hx,hy] using z.symm

theorem card_critical (irr : Irreducible f) (deg : f.natDegree≠0)
    (D : ℕ) (bd : ∀ i, (f.coeff i).natDegree ≤ D) (S : Finset (ℝ × ℝ))
    (hs : ∀ z ∈ S, (f.map (evalRingHom z.1)).eval z.2=0 ∧
                     (f.derivative.map (evalRingHom z.1)).eval z.2=0) :
    S.card ≤ (2*f.natDegree*D)*f.natDegree := by
  classical
  obtain ⟨r,r0,rd,hit⟩ := critical_eliminant irr deg D bd
  let A := r.roots.toFinset
  let B (x : ℝ) := (f.map (evalRingHom x)).roots.toFinset.image (Prod.mk x)
  have sub : S ⊆ A.biUnion B := by
    intro z hz
    obtain ⟨a,b⟩ := hs z hz
    exact mem_biUnion.mpr ⟨z.1,Multiset.mem_toFinset.mpr ((mem_roots r0).mpr (hit _ _ a b)),
      mem_image.mpr ⟨z.2,Multiset.mem_toFinset.mpr ((mem_roots (specialization_ne_zero (irr.isPrimitive deg) _)).mpr a),rfl⟩⟩
  calc
    _ ≤ (A.biUnion B).card := card_le_card sub
    _ ≤ ∑ x∈A,(B x).card := card_biUnion_le
    _ ≤ ∑ _x∈A,f.natDegree := by
      apply sum_le_sum; intro x _
      exact card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
    _ = A.card*f.natDegree := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans rd))
end CurveBounds

namespace CurveBridge
open EuclideanGeometry CurveCoords CurveBounds Finset
open scoped Polynomial
theorem nonconstant_y {F : Bi} (irr : Irreducible F) {a b : ℝ²}
    (ha : MvPolynomial.eval (fun i => a i) F=0) (hb : MvPolynomial.eval (fun i => b i) F=0)
    (diff : a 0 ≠ b 0) : (E F).natDegree≠0 := by
  intro zero
  let r := (E F).coeff 0
  have ef : E F=Polynomial.C r := Polynomial.eq_C_of_natDegree_eq_zero zero
  have ei : Irreducible (E F) := (MulEquiv.irreducible_iff E).mpr irr
  rw [ef] at ei
  have ri : Irreducible r := by
    refine ⟨fun h => ei.not_isUnit (h.map Polynomial.C),?_⟩
    intro u v uv
    have eq : Polynomial.C r=Polynomial.C u*Polynomial.C v := by rw [←map_mul,uv]
    exact (ei.isUnit_or_isUnit eq).imp Polynomial.isUnit_C.mp Polynomial.isUnit_C.mp
  have root {x : ℝ²} (hx : MvPolynomial.eval (fun i => x i) F=0) : r.IsRoot (x 0) := by
    rw [←eval_E,ef] at hx
    simpa [Polynomial.IsRoot] using hx
  exact diff (ri.subsingleton_isRoot (root ha) (root hb))

theorem count_bad {F : Bi} (irr : Irreducible F) (pos : (E F).natDegree≠0)
    {d : ℕ} (deg : F.totalDegree ≤ d) {S : Finset ℝ²}
    (van : ∀ p ∈ S, MvPolynomial.eval (fun i => p i) F=0) :
    (S.filter (fun p => MvPolynomial.eval (fun i => p i) (MvPolynomial.pderiv 1 F)=0)).card ≤ 2*d*d*d := by
  classical
  let B := S.filter (fun p => MvPolynomial.eval (fun i => p i) (MvPolynomial.pderiv 1 F)=0)
  let z (p : ℝ²) := (p 0,p 1)
  have inj : Function.Injective z := by
    intro p q h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have ei : Irreducible (E F) := (MulEquiv.irreducible_iff E).mpr irr
  have points := card_critical ei pos d (fun i => (coeff_degree_E F i).trans deg) (B.image z) (by
    intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hs,hc⟩ := mem_filter.mp hp
    change ((E F).map (Polynomial.evalRingHom (p 0))).eval (p 1)=0 ∧
      ((E F).derivative.map (Polynomial.evalRingHom (p 0))).eval (p 1)=0
    rw [deriv_E,eval_E,eval_E];exact ⟨van _ hs,hc⟩)
  rw [card_image_of_injective _ inj] at points
  have ed := (degree_E F).trans deg
  exact points.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ed)) ed)
end CurveBridge

namespace PruneCurve
open EuclideanGeometry Finset
open scoped Classical
theorem bound {S B : Finset ℝ²} (T : Finset (S × S × S))
    (linj : (T : Set (S × S × S)).InjOn fun t => line[ℝ,(t.1 : ℝ²),(t.2.1 : ℝ²)])
    (geo : ∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
      (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ Collinear ℝ ({(t.1 : ℝ²),(t.2.1 : ℝ²),(t.2.2 : ℝ²)} : Set ℝ²)) :
    ∃ U ⊆ T, T.card ≤ U.card+3*B.card*S.card ∧
      ∀ t ∈ U, (t.1 : ℝ²)∉B ∧ (t.2.1 : ℝ²)∉B ∧ (t.2.2 : ℝ²)∉B := by
  classical
  let X := S × S × S
  let a : X → ℝ² := fun t => t.1
  let b : X → ℝ² := fun t => t.2.1
  let c : X → ℝ² := fun t => t.2.2
  have l13 {t:X} (ht : t∈T) : line[ℝ,a t,c t]=line[ℝ,a t,b t] := by
    obtain ⟨ab,ac,_,col⟩ := geo t ht
    have sep : a t ≠ b t := fun h => ab (congrArg (fun z : ℝ² => z 0) h)
    have sep' : a t ≠ c t := fun h => ac (congrArg (fun z : ℝ² => z 0) h)
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) _ sep'
    exact col.mem_affineSpan_of_mem_of_ne (by simp [a]) (by simp [b]) (by simp [c]) sep
  have pair (u v : X → ℝ²) (vs : ∀ t, v t∈S)
      (inject : ∀ t∈T, ∀ t'∈T, u t=u t' → v t=v t' → t=t') :
      (T.filter (fun t => u t∈B)).card ≤ B.card*S.card := by
    rw [←card_product]
    apply card_le_card_of_injOn (fun t => (u t,v t))
    · intro t ht;exact mem_product.mpr ⟨(mem_filter.mp ht).2,vs _⟩
    · intro t ht t' ht' eq
      exact inject _ (mem_filter.mp ht).1 _ (mem_filter.mp ht').1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have inj {t:X} (ht : t∈T) {t':X} (ht' : t'∈T) (ha : a t=a t') (hb : b t=b t') : t=t' := by
    apply linj ht ht';change line[ℝ,a t,b t]=line[ℝ,a t',b t'];rw [ha,hb]
  have ha := pair a b (fun t => t.2.1.property) (fun _ h _ h' => inj h h')
  have hb := pair b a (fun t => t.1.property) (fun _ h _ h' hb ha => inj h h' ha hb)
  have hc := pair c a (fun t => t.1.property) (by
    intro t h t' h' hc ha;apply linj h h'
    change line[ℝ,a t,b t]=line[ℝ,a t',b t'];rw [←l13 h,←l13 h',ha,hc])
  let W := (T.filter (fun t => a t∈B) ∪ T.filter (fun t => b t∈B)) ∪ T.filter (fun t => c t∈B)
  have hW : W ⊆ T := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hwc : W.card ≤ (B.card*S.card+B.card*S.card)+B.card*S.card :=
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ha hb)) hc)
  refine ⟨T \ W,sdiff_subset,?_,?_⟩
  · have sum := card_sdiff_add_card_eq_card hW;rw [Nat.mul_assoc];omega
  · intro t ht
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ht
    simpa [W,hm,a,b,c,not_or,and_assoc] using hn
end PruneCurve
open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial
theorem CurvePruning.prunes : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro d δ hδ
  let K := 2*d*d*d
  obtain ⟨N,hN⟩ := exists_nat_gt ((6:ℝ)*K/δ)
  refine ⟨max 1 N,?_⟩
  intro n hn S hSn F irr _ deg van T dense inj geom
  have npos : 0 < n := lt_of_lt_of_le (by decide : 0<1) ((le_max_left 1 N).trans hn)
  have Tpos : 0<T.card := by
    have pn : (0:ℝ)<n := by exact_mod_cast npos
    exact_mod_cast (show (0:ℝ)<T.card from lt_of_lt_of_le (by positivity) dense)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp Tpos
  have outerPos := CurveBridge.nonconstant_y irr (van _ t.1.property) (van _ t.2.1.property) (geom t ht).1
  let B := S.filter (fun p => MvPolynomial.eval (fun i => p i) (MvPolynomial.pderiv 1 F)=0)
  have bcard : B.card ≤ K := CurveBridge.count_bad irr outerPos deg van
  obtain ⟨U,hU,loss,good⟩ := PruneCurve.bound (B:=B) T inj geom
  refine ⟨U,hU,?_,?_⟩
  · have nl : (N:ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
    have lb := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN nl)
    have small := Nat.mul_le_mul (Nat.mul_le_mul_left 3 bcard) hSn
    have bound : (T.card:ℝ) ≤ U.card + 3*(K:ℝ)*n := by exact_mod_cast (loss.trans (Nat.add_le_add_left small _))
    have nn : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr lb)) nn]
  · intro t ht
    obtain ⟨a,b,c⟩ := good t ht
    simpa [B,t.1.property,t.2.1.property,t.2.2.property] using And.intro a (And.intro b c)



namespace Cubic101
open MvPolynomial

noncomputable def cubic : MvPolynomial (Fin 2) ℝ := X 1 - X 0 ^ 3

theorem cubic_irreducible : Irreducible cubic := by
  let e := (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv ℝ 1)
  apply (MulEquiv.irreducible_iff e).mp
  have e₁ : e (X 1) = Polynomial.X := by
    change finSuccEquiv ℝ 1 (rename (Equiv.swap (0 : Fin 2) 1) (X 1)) = _
    rw [rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  have e₀ : e (X 0) = Polynomial.C (X (0 : Fin 1)) := by
    change finSuccEquiv ℝ 1 (rename (Equiv.swap (0 : Fin 2) 1) (X 0)) = _
    rw [rename_X, Equiv.swap_apply_left]
    exact finSuccEquiv_X_succ (j := (0 : Fin 1))
  rw [cubic, map_sub, map_pow, e₀, e₁, ← map_pow]
  exact Polynomial.irreducible_X_sub_C _

theorem cubic_degree : cubic.totalDegree = 3 := by
  rw [cubic, sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt,
    totalDegree_neg, totalDegree_X_pow]
  rw [totalDegree_neg, totalDegree_X_pow, totalDegree_X]
  decide

theorem cubic_eval (p : Fin 2 → ℝ) : eval p cubic = p 1 - p 0 ^ 3 := by
  simp [cubic]

theorem cubic_eval_zero {p : Fin 2 → ℝ} (h : p 1 = p 0 ^ 3) : eval p cubic = 0 := by
  rw [cubic_eval, h, sub_self]

end Cubic101


namespace Cubic101
open EuclideanGeometry

def point (x : ℝ) : ℝ² := !₂[x,x^3]

@[simp] theorem point_zero (x : ℝ) : point x 0 = x := rfl
@[simp] theorem point_one (x : ℝ) : point x 1 = x^3 := rfl

theorem third_mem {x y : ℝ} (hxy : x < y) :
    point (-x-y) ∈ line[ℝ,point x,point y] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(-x-y-x)/(y-x),?_⟩
  ext i
  fin_cases i <;>
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  · change ((-x-y-x)/(y-x))*(y-x)+x = -x-y
    field_simp [ne_of_gt (sub_pos.mpr hxy)]
    <;> ring
  · change ((-x-y-x)/(y-x))*(y^3-x^3)+x^3 = (-x-y)^3
    field_simp [ne_of_gt (sub_pos.mpr hxy)]
    <;> ring

private theorem positive_intersection {x y w : ℝ} (hx : 0<x) (hy : 0<y) (hw : 0<w)
    (hm : point w ∈ line[ℝ,point x,point y]) : w=x ∨ w=y := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have h0 := congrArg (fun p : ℝ² => p 0) ht
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, point_zero, point_one] at h0 h1
  have h : (w-x)*(w-y)*(w+x+y)=0 := by linear_combination (x^2+x*y+y^2)*h0-h1
  have hprod := (mul_eq_zero.mp h).resolve_right (by linarith)
  simpa only [mul_eq_zero,sub_eq_zero] using hprod

theorem line_inj {x y u v : ℝ} (hx : 0<x) (hxy : x<y) (hu : 0<u) (huv : u<v)
    (eq : line[ℝ,point x,point y] = line[ℝ,point u,point v]) : x=u ∧ y=v := by
  have hxm := left_mem_affineSpan_pair ℝ (point x) (point y)
  have hym := right_mem_affineSpan_pair ℝ (point x) (point y)
  rw [eq] at hxm hym
  have h₁ := positive_intersection hu (hu.trans huv) hx hxm
  have h₂ := positive_intersection hu (hu.trans huv) (hx.trans hxy) hym
  rcases h₁ with h | h <;> rcases h₂ with j | j <;> constructor <;> linarith

end Cubic101

open EuclideanGeometry Finset
open scoped Classical
namespace Cubic101

theorem dense_family (m : ℕ) (hm : 0 < m) (c : ℝ → ℝ²)
    (coord : ∀ x, c x 0 = x)
    (col : ∀ {x y : ℝ}, x<y → Collinear ℝ ({c x,c y,c (-x-y)} : Set ℝ²))
    (same : ∀ {x y u v : ℝ}, 0<x → x<y → 0<u → u<v →
      line[ℝ,c x,c y]=line[ℝ,c u,c v] → x=u ∧ y=v) :
    ∃ S : Finset ℝ², S.card ≤ 8*m ∧ (∀ p∈S, ∃ x, p=c x) ∧
      ∃ T : Finset (S × S × S), T.card=m^2 ∧
      (T : Set (S × S × S)).InjOn (fun t => line[ℝ,(t.1 : ℝ²),(t.2.1 : ℝ²)]) ∧
      (∀ t∈T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
        (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ Collinear ℝ ({(t.1 : ℝ²),(t.2.1 : ℝ²),(t.2.2 : ℝ²)} : Set ℝ²)) := by
  classical
  let Z := Icc (-3*(m:ℤ)) (2*(m:ℤ))
  let S := Z.image (fun z : ℤ => c z)
  have bounds : S.card ≤ 8*m := by
    apply Finset.card_image_le.trans
    dsimp [Z]; rw [Int.card_Icc]; omega
  refine ⟨S,bounds,?_,?_⟩
  · intro p hp; obtain ⟨z,_,rfl⟩ := mem_image.mp hp; exact ⟨_,rfl⟩
  let point (z : ℤ) (hz : z∈Z) : ↥S := ⟨c z,mem_image.mpr ⟨z,hz,rfl⟩⟩
  let X (i : Fin m) : ℤ := i.val+1
  let Y (j : Fin m) : ℤ := (m:ℤ)+j.val+1
  have ix (i : Fin m) : X i∈Z := by apply mem_Icc.mpr; dsimp [X]; have := i.isLt; omega
  have iy (j : Fin m) : Y j∈Z := by apply mem_Icc.mpr; dsimp [Y]; have := j.isLt; omega
  have iz (i j : Fin m) : -X i-Y j∈Z := by
    apply mem_Icc.mpr; dsimp [X,Y]; have := i.isLt; have := j.isLt; omega
  let triple (k : Fin m × Fin m) : S × S × S :=
    (point (X k.1) (ix _),point (Y k.2) (iy _),point (-X k.1-Y k.2) (iz ..))
  let T := univ.image triple
  have cp (i : Fin m) : 0 < ((X i : ℤ) : ℝ) := by dsimp [X]; positivity
  have xy (i j : Fin m) : ((X i : ℤ) : ℝ) < ((Y j : ℤ) : ℝ) := by
    exact_mod_cast (show X i < Y j from by dsimp [X,Y]; have := i.isLt; omega)
  have eqidx {k l : Fin m × Fin m}
      (hx : ((X k.1 : ℤ) : ℝ) = (X l.1 : ℤ))
      (hy : ((Y k.2 : ℤ) : ℝ) = (Y l.2 : ℤ)) : k=l := by
    have x : X k.1=X l.1 := by exact_mod_cast hx
    have y : Y k.2=Y l.2 := by exact_mod_cast hy
    dsimp [X,Y] at x y
    apply Prod.ext <;> apply Fin.ext <;> omega
  have lineinj {k l} (eq : line[ℝ,((triple k).1 : ℝ²),((triple k).2.1 : ℝ²)] =
      line[ℝ,((triple l).1 : ℝ²),((triple l).2.1 : ℝ²)]) : k=l := by
    obtain ⟨ex,ey⟩ := same (cp _) (xy _ _) (cp _) (xy _ _) eq
    exact eqidx ex ey
  refine ⟨T,?_,?_,?_⟩
  · have inj : Function.Injective triple := by
      intro k l eq; apply lineinj; rw [eq]
    change (univ.image triple).card=_
    rw [card_image_of_injective _ inj]
    simp [sq]
  · intro t ht u hu eq
    obtain ⟨k,_,rfl⟩ := mem_image.mp ht
    obtain ⟨l,_,rfl⟩ := mem_image.mp hu
    exact congrArg triple (lineinj eq)
  · intro t ht; obtain ⟨k,_,rfl⟩ := mem_image.mp ht
    have hxy := xy k.1 k.2
    have hx := cp k.1
    dsimp [triple,point]
    push_cast
    simp only [coord]
    exact ⟨ne_of_lt hxy,by linarith,by linarith,col hxy⟩
end Cubic101
namespace Cubic101
open EuclideanGeometry MvPolynomial
open scoped Classical
theorem refute_extraction : ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1 := by
  intro H
  obtain ⟨N,all⟩ := H 3 (1/64) (by norm_num)
  let m := N+1
  have hm : 0<m := Nat.succ_pos _
  have curveCol {x y : ℝ} (hxy : x<y) :
      Collinear ℝ ({point x,point y,point (-x-y)} : Set ℝ²) := by
    have := third_mem hxy
    have h := collinear_insert_of_mem_affineSpan_pair this
    apply h.subset
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
    tauto
  obtain ⟨S,sz,graph,T,card,inj,triples⟩ :=
    dense_family m hm point (fun _ => rfl) (fun h => curveCol h)
      (fun ha hab hb hbc eq => line_inj ha hab hb hbc eq)
  have density : (1/64:ℝ)*(↑(8*m) : ℝ)^2 ≤ T.card := by
    rw [card]; push_cast; nlinarith
  have chart := all (8*m) (by dsimp [m];omega) S sz cubic cubic_irreducible
    (by rw [cubic_degree];decide) cubic_degree.le (by
      intro p hp; obtain ⟨x,rfl⟩ := graph p hp
      exact cubic_eval_zero rfl) T density inj triples
  obtain ⟨_,r,α,β,γ,_,_,_,hr,_,_,_,_,_,_,_,_,_,_,_,avoid,_⟩ := chart
  have h0 : (0:ℝ)∈Set.Ioo (-r) r := ⟨by linarith,hr⟩
  have hhalf : r/2∈Set.Ioo (-r) r := ⟨by linarith,by linarith⟩
  have ne : (!₂[(0:ℝ),α 0] : ℝ²) ≠ !₂[r/2,α (r/2)] := by
    intro eq
    have val := congrArg (fun p : ℝ² => p 0) eq
    change (0:ℝ)=r/2 at val
    linarith
  exact avoid ⊤ !₂[0,α 0] !₂[r/2,α (r/2)] !₂[0,β 0] ne
    (by trivial) (by trivial) (by trivial) 0 h0 (r/2) hhalf 0 h0
    (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)
end Cubic101
theorem CurvePruning.no_surface : ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.H2 := fun h => Cubic101.refute_extraction (OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.main CurvePruning.prunes h)
#print axioms CurvePruning.no_surface
