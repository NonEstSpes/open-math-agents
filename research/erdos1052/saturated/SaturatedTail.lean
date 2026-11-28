import Saturation
import CheckFrontierTail
namespace Saturation
open Finset

theorem strip_bound (T O U D : Finset ℕ) (N k t : ℕ) (hN : 4≤N)
    (hQ : ∀ p∈T,p.Prime) (hge : ∀ p∈T,N≤p)
    (hv : (∑ p∈T,(p+1).factorization 3) ≤ k)
    (child : ∀ c, c.Prime → 5≤c → ∀ p∈T, c∣p+1 →
      (c∈T ∨ c∈O) ∧ ∀ r∈T, c∣r+1 → r=p)
    (dT : D⊆T) (number : D.card ≤ t) (uO : U⊆O)
    (sources : ∀ c∈D, ∀ r∈T, ¬c∣r+1)
    (reserved : ∀ c∈U, ∀ r∈T \ D, ¬c∣r+1) :
    (∏ p∈T,(1+1/(p:ℚ))) ≤
      (1+1/(N:ℚ))^t * ((((N:ℚ)+1)/((N:ℚ)-1))^(O.card-U.card+k) *
      (((N:ℚ)+1)/((N:ℚ)-3))) := by
  classical
  have subset := sdiff_subset (s:=T) (t:=D)
  have tail := FrontierTail.bound (T \ D) (O \ U) N k hN
    (fun p hp => hQ p (subset hp)) (fun p hp => hge p (subset hp))
    ((sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)).trans hv)
    (by
      intro c hc h5 p hp hd
      obtain ⟨either,unique⟩ := child c hc h5 p (subset hp) hd
      refine ⟨?_,fun r hr => unique r (subset hr)⟩
      rcases either with h|h
      · exact Or.inl (mem_sdiff.mpr ⟨h,fun cd => sources c cd p (subset hp) hd⟩)
      · exact Or.inr (mem_sdiff.mpr ⟨h,fun cu => reserved c cu p hp hd⟩))
  rw [card_sdiff_of_subset uO] at tail
  have pos : 0 < (N:ℚ) := by exact_mod_cast (by omega : 0<N)
  have heads : (∏ p∈D,(1+1/(p:ℚ))) ≤ (1+1/(N:ℚ))^t := by
    apply le_trans ?_ (pow_le_pow_right₀ (show 1≤1+1/(N:ℚ) by linarith [show (0:ℚ) ≤ 1/N by positivity]) number)
    rw [← prod_const]
    apply prod_le_prod (fun p _ => by positivity)
    intro p hp
    have ge : (N:ℚ) ≤ p := by exact_mod_cast hge p (dT hp)
    exact add_le_add_right (one_div_le_one_div_of_le pos ge) _
  rw [← prod_sdiff dT (f:=fun p:ℕ => 1+1/(p:ℚ)),mul_comm]
  exact mul_le_mul heads tail (prod_nonneg fun _ _ => by positivity) (by positivity)

end Saturation
#print axioms Saturation.strip_bound
