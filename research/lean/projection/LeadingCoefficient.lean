import ChosenMatrices

/-!
# Leading order for bounded-incidence inputs, including false positives
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

variable {I L R A B : Type} [Fintype I] [Nonempty I] [Fintype L] [Fintype R] [Nonempty L]
    [Nonempty R] {P : Side A L} {Q : Side B R}

theorem leading [DecidableEq ((I → A) × (I → B))] (h : Regime ρ (size I) w (size L) (size R) D)
    (hp : P.Block w (blockRate w)) (hq : Q.Block w (blockRate w))
    (dict : Finset (Finset ((I → A) × (I → B))))
    (hc : (dict.card:ℝ) ≤ Real.exp (capacity ρ (size I) (size L) (size R))) :
    ∃ H : Matrix (I × L) (I × R), (H.card:ℝ) ≤ size I*size L*size R ∧
      ∀ W ∈ dict, Inaccurate (cut ρ (size I) w) (accuracy ρ (size I) w)
        (pairs (P.product I) (Q.product I) H) W := by
  let u := optionTest ρ (size I) w (size L) (size R) D (Fintype.card L) (Fintype.card R)
  have hv : Valid u (I × L) (I × R) :=
    h.test (size_prod _ _) (size_prod _ _) rfl rfl
  have hl : Local (P.product I) (Q.product I) (size I)⁻¹ (size I*w)
      (surcharge (size I) w) (Real.exp (-(ρ/4)*(size I*w))) u :=
    local_of_blocks (I:=I) (u:=u) hp hq h.slots.le h.low_exp rfl h.small_beta
  have ht := (hl.reduce (mul_pos h.tp h.slots).le h.sparse_le).sharpen (accuracy ρ (size I) w)
  exact choose_matrix ht (hv.sharpen (Real.exp_pos _)) h.sparse_pos h.pos.le h.nonneg
    (h.sparse_failure (size_prod _ _) (size_prod _ _))
    (h.sparse_over (size_prod _ _) (size_prod _ _)) dict (h.strong_gap (by positivity) hc)

def menus (I L R : Type) [Fintype I] [Fintype L] [Fintype R] :=
  Flagship.Projected.small (univ : Matrix (I × L) (I × R))
    (Fintype.card I*Fintype.card L*Fintype.card R)

omit [Nonempty I] [Nonempty L] [Nonempty R] in
theorem menus_iff {H : Matrix (I × L) (I × R)} :
    H ∈ menus I L R ↔ (H.card:ℝ) ≤ size I*size L*size R := by
  rw [menus,Flagship.Projected.mem_small,and_iff_right (subset_univ _),size,size,size]
  norm_cast

theorem menus_count (I L R : Type) [Fintype I] [Nonempty I] [Fintype L] [Fintype R] :
    ((menus I L R).card:ℝ) ≤ Real.exp ((size I*size L*size R)*(1+Real.log (size I))) := by
  rw [menus,Flagship.Projected.card_small,card_univ]
  have ht : 1 ≤ size I := by unfold size; exact_mod_cast Fintype.card_pos (α:=I)
  have hu : (Fintype.card ((I × L) × (I × R)):ℝ) ≤ size I*size L*size R*size I := by
    rw [← size,size_prod,size_prod,size_prod]
    exact le_of_eq (by ring)
  refine le_trans (Flagship.Grouping.tilted ht hu _) ?_
  apply le_of_eq
  push_cast
  unfold size
  congr 1
  ring

end
end Robust
