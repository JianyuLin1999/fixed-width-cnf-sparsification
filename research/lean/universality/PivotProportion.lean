import PivotMatching

/-!
# An expected failure bound for a proportion and a simultaneous grid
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


theorem mark_join {ι : Type*} (L : Finset ι) (P : ι → Prop) :
    mark (¬∀ i ∈ L, P i) ≤ ∑ i ∈ L, mark (¬P i) := by
  by_cases h : ∀ i ∈ L, P i
  · rw [mark,if_neg (not_not.mpr h)]
    exact sum_nonneg (fun _ _ => mark_nonneg _)
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact (mark_upper _).trans ((show (1:ℝ) ≤ mark (¬P i) by simp [he]).trans
    (single_le_sum (fun i _ => mark_nonneg (¬P i)) hi))

theorem scarce_count (G : Host n) (d s : ℕ) :
    (layer n s).card * mark (¬abundant G d s) ≤
      4 * ∑ U ∈ layer n s, mark (¬available G d U) := by
  by_cases h : abundant G d s
  · rw [mark,if_neg (not_not.mpr h),mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mark_nonneg _)
  rw [mark,if_pos h,mul_one]
  have he : (∑ U ∈ layer n s, mark (¬available G d U)) =
      (((layer n s).filter (fun U => ¬available G d U)).card:ℝ) := by
    rw [←sum_boole]
    refine sum_congr rfl fun U _ => ?_
    by_cases h' : available G d U <;> simp [h']
  rw [he]
  unfold abundant at h
  have hu := card_filter_add_card_filter_not (s:=layer n s) (available G d)
  exact_mod_cast (show (layer n s).card ≤
    4 * ((layer n s).filter (fun U => ¬available G d U)).card by omega)

theorem proportion_loss (hs : s ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : ∀ U ∈ layer n s, coin (layer n d) p (fun R =>
      mark (¬available (packed R) d U)) ≤ x) :
    coin (layer n d) p (fun R => mark (¬abundant (packed R) d s)) ≤ 4*x := by
  have h := coin_mono hp hp' (W:=layer n d) (fun R _ => scarce_count (packed R) d s)
  rw [coin_factor,coin_factor,
    coin_sum (layer n s) (layer n d) p (fun U R => mark (¬available (packed R) d U))] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (layer_pos hs) : (0:ℝ) < (layer n s).card)
  refine h.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum ht).trans_eq
    (by rw [sum_const,nsmul_eq_mul])) (by norm_num)

end
end Flagship.Containers.Routing.Universality.Pivot
