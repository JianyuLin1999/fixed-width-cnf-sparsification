import LiftTiles

/-!
# From almost all large holes to a positive test probability at every smaller size
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def almostEvery (G : Host n) (d k : ℕ) : Prop :=
  16 * (∑ U ∈ layer n k, mark (¬available G d U)) ≤ (layer n k).card

theorem perm_bad_one (ha : almostEvery G d k) (hp : reserve H d k)
    (hd : 0 < d) (hk : k ≤ n) (ht : s+t*d = k) (hs : S.card = s) :
    16 * (∑ σ : Equiv.Perm (Fin n),
      mark (¬available (G ∪ relabel H σ) d (S.map σ.toEmbedding))) ≤ permCount n := by
  obtain ⟨U,hu,he⟩ := large_extension (G:=G) hp hd ht hs
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun σ _ => mark_order (mt (he σ)))) (by norm_num : (0:ℝ) ≤ 16)) ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (layer n k).card from Nat.cast_pos.mpr (layer_pos hk))
  rw [mul_left_comm,uniform_sum hu (fun U => mark (¬available G d U)),mul_left_comm,
    mul_comm ((layer n k).card:ℝ)]
  exact mul_le_mul_of_nonneg_left ha (permCount_pos n).le

theorem perm_bad (ha : almostEvery G d k) (hp : reserve H d k)
    (hd : 0 < d) (hk : k ≤ n) (ht : s+t*d = k) :
    (∑ σ : Equiv.Perm (Fin n), mark (¬abundant (G ∪ relabel H σ) d s)) ≤
      permCount n * (1/4) := by
  have hs : s ≤ n := by omega
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (layer n s).card from Nat.cast_pos.mpr (layer_pos hs))
  rw [mul_sum]
  have h (σ : Equiv.Perm (Fin n)) (_ : σ ∈ univ) := scarce_count (G ∪ relabel H σ) d s
  refine (sum_le_sum h).trans ?_
  conv_lhs =>
    arg 2; ext σ; rhs
    rw [← layer_sum σ s (fun U => mark (¬available (G ∪ relabel H σ) d U))]
  rw [←mul_sum,sum_comm]
  have hh := sum_le_sum (s:=layer n s) (fun S hS =>
    perm_bad_one ha hp hd hk ht (mem_powersetCard.mp hS).2)
  rw [←mul_sum,sum_const,nsmul_eq_mul] at hh
  linarith

theorem perm_bad_general (ha : almostEvery G d k)
    (hd : 0 < d) (hk : k ≤ n) (ht : s+t*d = k) (H : Host n) :
    (∑ σ : Equiv.Perm (Fin n), mark (¬abundant (G ∪ relabel H σ) d s)) ≤
      permCount n * (1/4 + mark (¬reserve H d k)) := by
  by_cases h : reserve H d k
  · simpa only [mark,if_neg (not_not.mpr h),add_zero] using perm_bad ha h hd hk ht
  refine (sum_le_sum fun _ _ => mark_upper _).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mark,if_pos h]
  exact mul_le_mul_of_nonneg_left (by norm_num) (permCount_pos _).le


end
end Flagship.Containers.Routing.Universality.Pivot
