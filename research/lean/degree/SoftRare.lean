import SoftTouch

/-!
# An edge distribution giving each admissible family little mass
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable [Fintype V] {i j : Index l}

theorem rare_step (ht : Twin H) (hq : 0 < q) (hu : q ≤ 1) (hb : 0 ≤ b) (hl : 9 ≤ l)
    (ha : ample V q b n l) {μ : Average H} (hr : Rare μ q (b*(1+↑(2:ℕ))/q^2) n) :
    Rare (blend μ n (show 0 < l by omega)) q b (n+1) := by
  intro B _ h
  rw [blend_value]
  by_cases hc : center V l ∈ B
  · rw [flag,if_pos hc]
    exact add_le_add le_rfl (center_part μ hq hb hl ha h hc)
  rw [flag,if_neg hc,zero_add,div_le_iff₀ (by have := (show 0 < l by omega); positivity)]
  rw [mul_sum]
  have h' : b ≤ b*(1+↑(2:ℕ))/q^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ hq.le hu).trans (by norm_num)) hb
  refine (sum_le_sum (g:=fun _ => (1:ℝ)+1/(1+b)) ?_).trans_eq ?_
  · intro i _
    exact (hr _ (filter_subset ..) ((patch H i).limited ht hq hb h)).trans
      (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith)))
  rw [sum_const,card_univ,card_index,nsmul_eq_mul,Nat.cast_mul,mul_comm]

end
end Flagship.Containers.Routing.Soft.Families
