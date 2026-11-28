import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Real.Basic
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic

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
#print axioms Cubic101.refute_extraction
