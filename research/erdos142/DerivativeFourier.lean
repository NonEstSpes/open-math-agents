import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic
namespace Cube142
open Finset Complex
open scoped ComplexConjugate
variable {p : ℕ} [NeZero p]

noncomputable def spec (g : ZMod p → ℝ) (k : ZMod p) : ℂ :=
  ∑ x, (g x : ℂ) * ZMod.stdAddChar (x*k)

noncomputable def corr (g : ZMod p → ℝ) (s : ZMod p) : ℝ :=
  ∑ x, g x * g (x+s)

private theorem conj_char (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv]

private theorem orth (t : ZMod p) :
    (∑ k, ZMod.stdAddChar (t*k)) = if t=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

theorem squared (g : ZMod p → ℝ) (k : ZMod p) :
    ((‖spec g k‖^2 : ℝ):ℂ) =
      ∑ x, ∑ y, (g x:ℂ)*(g y:ℂ)*ZMod.stdAddChar ((y-x)*k) := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp only [spec, map_sum, map_mul, Complex.conj_ofReal, conj_char, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

theorem parseval (g : ZMod p → ℝ) :
    ∑ k, ‖spec g k‖^2 = (p:ℝ)*∑ x, (g x)^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, squared]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, ∑ y, (g x:ℂ)*(g y:ℂ)*(∑ k, ZMod.stdAddChar ((y-x)*k)) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]; simp_rw [mul_sum]
    _ = _ := by
      simp_rw [orth,sub_eq_zero,mul_ite,mul_zero]
      simp [Finset.mul_sum, ←sq, mul_comm]

theorem correlation_spectrum (g : ZMod p → ℝ) (k : ZMod p) :
    spec (corr g) k = ((‖spec g k‖^2 : ℝ):ℂ) := by
  rw [squared]
  unfold spec corr
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro s
  simp

end Cube142
namespace Cube142
open Finset
variable {p : ℕ} [NeZero p]

theorem derivative_energy (g : ZMod p → ℝ) (bound : ∀ x, |g x|≤1) :
    ∃ k : ZMod p, ∑ s, (corr g s)^2 ≤ (p:ℝ)*‖spec g k‖^2 := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image univ (fun k => ‖spec g k‖^2) univ_nonempty
  refine ⟨k,?_⟩
  have individual (k : ZMod p) : ‖spec (corr g) k‖^2=(‖spec g k‖^2)^2 := by
    rw [correlation_spectrum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have gsmall : ∑ x, (g x)^2 ≤ (p:ℝ) := calc
    _ ≤ ∑ _x : ZMod p, (1:ℝ) := by
      apply sum_le_sum;intro x _
      have ⟨lo,hi⟩ := abs_le.mp (bound x)
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+g x by linarith)]
    _ = _ := by simp [ZMod.card]
  have hp : (0:ℝ)<p := Nat.cast_pos.mpr (NeZero.pos p)
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ hp
  calc
    _ = ∑ s, ‖spec (corr g) s‖^2 := (parseval _).symm
    _ = ∑ s, (‖spec g s‖^2)^2 := by simp_rw [individual]
    _ ≤ ∑ s, ‖spec g s‖^2 * ‖spec g k‖^2 := by
      apply sum_le_sum
      intro s hs
      rw [sq (‖spec g s‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hk s hs) (sq_nonneg _)
    _ = ((p:ℝ) * ∑ x, (g x)^2) * ‖spec g k‖^2 := by rw [←sum_mul,parseval]
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gsmall hp.le) (sq_nonneg _)

theorem cube2_eq (g : ZMod p → ℝ) :
    (∑ x, ∑ s, ∑ t, (g x*g (x+s))*(g (x+t)*g (x+t+s))) = ∑ s, (corr g s)^2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have tr (x : ZMod p) :
      (∑ t, g (x+t)*g (x+t+s)) = corr g s := by
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp_rw [←mul_sum,tr]
  rw [←sum_mul,sq]
  rfl

end Cube142
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  classical
  intro p inst f hf
  let g := fun h x : ZMod p => f x * f (x+h)
  have small (h x : ZMod p) : |g h x|≤1 := by
    dsimp [g]; rw [abs_mul]
    simpa using mul_le_mul (hf x) (hf (x+h)) (abs_nonneg _) zero_le_one
  choose ξ freq using fun h => Cube142.derivative_energy (g h) (small h)
  refine ⟨ξ,?_⟩
  rw [Finset.sum_comm]
  calc
    _ = ∑ h, ∑ s, (Cube142.corr (g h) s)^2 := by
      apply Finset.sum_congr rfl
      intro h _
      rw [←Cube142.cube2_eq]
      apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro s _
      apply Finset.sum_congr rfl;intro t _
      simp only [g,add_left_comm,add_comm]
      ring
    _ ≤ ∑ h, (p:ℝ)*‖Cube142.spec (g h) (ξ h)‖^2 := Finset.sum_le_sum (fun h _ => freq h)
    _ = _ := by
      rw [←Finset.mul_sum]
      simp only [Cube142.spec,g,ZMod.stdAddChar_apply,ZMod.toCircle_apply]

