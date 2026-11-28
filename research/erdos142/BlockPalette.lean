import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Composing progression-free block covers

In arbitrary radix L, the carries in a three-term progression are eliminated
by recording the parity of the block index. The local cover may vary with the
block. This generalizes the separated-offset construction in project note #208124.
The AP characterization is due to @mucoucah and reproduced from the Erdos142
lower reduction R2.H1.R1.H2.R1 by @YevhenDiachenko0.
-/

namespace BlockPalette
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


def MiddleFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = 2*y → x = y

theorem midpoint_iff (A : Finset ℕ) : (A : Set ℕ).IsAPOfLengthFree 3 ↔ MiddleFree A := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, apFree_iff (by decide : 1 < 3)]
  constructor
  · intro h x hx y hy z hz he
    by_contra! hxy
    by_cases hlt : x < y
    · apply h
      refine ⟨x,y-x,by omega,?_⟩
      intro i hi
      interval_cases i <;> try simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero]
      · exact hx
      · rw [show x+(y-x)=y by omega]; exact hy
      · rw [show x+2*(y-x)=z by omega]; exact hz
    · apply h
      refine ⟨z,y-z,by omega,?_⟩
      intro i hi
      interval_cases i <;> try simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero]
      · exact hz
      · rw [show z+(y-z)=y by omega]; exact hy
      · rw [show z+2*(y-z)=x by omega]; exact hx
  · rintro h ⟨a,d,hd,hs⟩
    have hx : a ∈ A := by simpa using hs 0 (by decide)
    have hy : a+d ∈ A := by simpa using hs 1 (by decide)
    have hz : a+2*d ∈ A := by simpa using hs 2 (by decide)
    have := h _ hx _ hy _ hz (by omega)
    omega

theorem split_midpoint {L x y z : ℕ} (hL : 0 < L) (eqn : x+z=2*y)
    (parity : (x/L)%2 = (z/L)%2) :
    x/L + z/L = 2*(y/L) ∧ x%L + z%L = 2*(y%L) := by
  have ex := Nat.div_add_mod x L
  have ey := Nat.div_add_mod y L
  have ez := Nat.div_add_mod z L
  have mx := Nat.mod_lt x hL
  have my := Nat.mod_lt y hL
  have mz := Nat.mod_lt z hL
  have u : x/L + z/L ≤ 2*(y/L)+1 := by
    by_contra! hn
    have hn' := Nat.mul_le_mul_left L (show 2*(y/L)+2 ≤ x/L+z/L by omega)
    simp only [Nat.mul_add, Nat.mul_left_comm L 2, Nat.mul_comm L 2] at hn'
    omega
  have v : 2*(y/L) ≤ x/L+z/L+1 := by
    by_contra! hn
    have hn' := Nat.mul_le_mul_left L (show x/L+z/L+2 ≤ 2*(y/L) by omega)
    simp only [Nat.mul_add, Nat.mul_left_comm L 2, Nat.mul_comm L 2] at hn'
    omega
  have eq : x/L+z/L=2*(y/L) := by omega
  have scale := congrArg (L * ·) eq
  change L*(x/L+z/L)=L*(2*(y/L)) at scale
  simp only [Nat.mul_add, Nat.mul_left_comm L 2] at scale
  exact ⟨eq,by omega⟩

theorem weighted_cover {L q : ℕ} (r : Fin q → ℕ) (hL : 0 < L) (S : Finset ℕ)
    (I : Fin q → Finset ℕ) (J : (i : Fin q) → ℕ → Fin (r i) → Finset ℕ)
    (hi : ∀ i, ((I i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (hj : ∀ i k j, ((J i k j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (hS : ∀ x ∈ S, ∃ i j, x/L ∈ I i ∧ x%L ∈ J i (x/L) j) :
    ∃ B : Fin (2*(∑ i, r i)) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let e : (Fin 2 × (Σ i : Fin q, Fin (r i))) ≃ Fin (2*(∑ i, r i)) :=
    Fintype.equivFinOfCardEq (by simp)
  let C (k : Fin 2 × (Σ i : Fin q, Fin (r i))) := S.filter fun x =>
    (x/L)%2 = k.1.val ∧ x/L ∈ I k.2.1 ∧ x%L ∈ J k.2.1 (x/L) k.2.2
  refine ⟨fun n => C (e.symm n),?_,?_⟩
  · intro x hx
    obtain ⟨i,j,hi',hj'⟩ := hS x hx
    let k : Fin 2 × (Σ i : Fin q, Fin (r i)) := (⟨(x/L)%2,Nat.mod_lt _ (by decide)⟩,⟨i,j⟩)
    exact Finset.mem_biUnion.mpr ⟨e k,Finset.mem_univ _,by
      rw [e.symm_apply_apply]; exact Finset.mem_filter.mpr ⟨hx,rfl,hi',hj'⟩⟩
  · intro n
    let k := e.symm n
    refine ⟨Finset.filter_subset _ _,(midpoint_iff _).mpr ?_⟩
    intro x hx y hy z hz he
    obtain ⟨_,px,ix,jx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,_,iy,jy⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,pz,iz,jz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hq,hr⟩ := split_midpoint hL (show x+z=2*y by omega) (px.trans pz.symm)
    have hxy := (midpoint_iff _).mp (hi k.2.1) _ ix _ iy _ iz (by omega)
    have hzy : z/L = y/L := by omega
    change x%L ∈ J k.2.1 (x/L) k.2.2 at jx
    change z%L ∈ J k.2.1 (z/L) k.2.2 at jz
    rw [hxy] at jx
    rw [hzy] at jz
    have hrem := (midpoint_iff _).mp (hj k.2.1 (y/L) k.2.2) _ jx _ jy _ jz (by omega)
    have ex := Nat.div_add_mod x L
    have ey := Nat.div_add_mod y L
    rw [hxy,hrem] at ex
    omega

theorem cover {L q r : ℕ} (hL : 0 < L) (S : Finset ℕ)
    (I : Fin q → Finset ℕ) (J : ℕ → Fin r → Finset ℕ)
    (hi : ∀ i, ((I i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (hj : ∀ k j, ((J k j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (hS : ∀ x ∈ S, ∃ i j, x/L ∈ I i ∧ x%L ∈ J (x/L) j) :
    ∃ B : Fin (2*(q*r)) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  have hnum : (∑ _i : Fin q, r) = q*r := by simp [Finset.sum_const]
  rw [←hnum]
  exact weighted_cover (fun _ => r) hL S I (fun _ => J) hi (fun _ => hj) hS

/-- A progression-free set of occupied block indices and progression-free residue
fibers give the registry cover, with absolute witness D=2. -/
theorem independent_digits {L N : ℕ} (hL : 0 < L) (S : Finset ℕ)
    (hSN : S ⊆ Finset.Icc 1 N) (I : Finset ℕ) (J : ℕ → Finset ℕ)
    (hi : (I : Set ℕ).IsAPOfLengthFree 3)
    (hj : ∀ k, ((J k : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (hS : ∀ x ∈ S, x/L ∈ I ∧ x%L ∈ J (x/L)) :
    ∃ (q : ℕ) (B : Fin q → Finset ℕ), S ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ)^2 * S.card ≤ (2 : ℝ)^3 * N := by
  obtain ⟨B,hcov,hfree⟩ := cover (q:=1) (r:=1) hL S (fun _ => I) (fun k _ => J k)
    (fun _ => hi) (fun k _ => hj k) (fun x hx => ⟨0,0,hS x hx⟩)
  refine ⟨2,B,hcov,fun i => ⟨(hfree i).1.trans hSN,(hfree i).2⟩,?_⟩
  have bound : S.card ≤ N := by simpa using Finset.card_le_card hSN
  have bound' : (S.card : ℝ) ≤ N := by exact_mod_cast bound
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) N]

/-- One color can fail even for three points with one macro and one micro color. -/
theorem parity_is_needed :
    let S : Finset ℕ := {1,2,3}
    let D : Finset ℕ := {0,1}
    (D : Set ℕ).IsAPOfLengthFree 3 ∧
    (∀ x ∈ S, x/2 ∈ D ∧ x%2 ∈ D) ∧ ¬(S : Set ℕ).IsAPOfLengthFree 3 := by
  dsimp only
  constructor
  · apply (midpoint_iff _).mpr
    intro x hx y hy z hz he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy hz
    omega
  constructor
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  · intro h
    have absurd := (midpoint_iff _).mp h 1 (by decide) 2 (by decide) 3 (by decide) (by decide)
    omega

end BlockPalette
#print axioms BlockPalette.weighted_cover
#print axioms BlockPalette.independent_digits
