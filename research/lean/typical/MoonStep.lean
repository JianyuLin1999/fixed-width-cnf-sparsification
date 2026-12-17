import LocalizedSquare

/-!
# The deterministic deletion step for forbidden sets of bounded rank
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


theorem few_repairs {v : Fin n} (hr : Ranked (h+1) F) (hf : Free F X)
    (hb : ¬Free F (insert v X)) :
    (X.filter (fun u => Free F (insert v (X.erase u)))).card ≤ h := by
  obtain ⟨Y,hy,hy',hv⟩ := blocked hr hf hb
  have hw := (mem_row.mp hv).2
  refine le_trans (card_le_card ?_) (Nat.le_of_lt_succ hy')
  intro u hu
  by_contra hn
  exact (mem_filter.mp hu).2 (insert v Y) hw (insert_subset_insert v (fun w hw =>
    mem_erase.mpr ⟨by rintro rfl;exact hn hw,hy hw⟩))

theorem pointwise_moon (hr : Ranked (h+1) F) (hi : h ≤ i+1)
    (hx : X.card = i+1) (v : Fin n) :
    ((i:ℝ)+1) * (val F X * avg X (fun u => val F (insert v (X.erase u)))) ≤
      h*val F X+((i:ℝ)+1-h)*val F (insert v X) := by
  have hi' : (h:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hi
  by_cases hf : Free F X
  · rw [val,flag_yes hf,one_mul,mul_one]
    by_cases hb : Free F (insert v X)
    · rw [show val F (insert v X) = 1 from flag_yes hb,mul_one]
      have he : avg X (fun u => val F (insert v (X.erase u))) ≤ 1 :=
        avg_le zero_le_one fun _ _ => flag_le _
      linarith [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ i+1)]
    rw [show val F (insert v X) = 0 from flag_no hb,mul_zero,add_zero]
    have he : ((i:ℝ)+1) = X.card := by rw [hx];push_cast;rfl
    have hp : (X.card:ℝ) ≠ 0 := by rw [hx];positivity
    rw [he,avg,mul_div_cancel₀ _ hp]
    unfold val
    rw [flag_sum]
    exact Nat.cast_le.mpr (few_repairs hr hf hb)
  rw [show val F X = 0 from flag_no hf,zero_mul,mul_zero,mul_zero,zero_add]
  exact mul_nonneg (by linarith) (flag_nn _)

theorem moon_step (ha : Uniform A j) (hi : i+1 < j)
    (hr : Ranked (h+1) F) (hh : h ≤ i+1) :
    ((i:ℝ)+1) * twin A i (val F) ≤
      h*law A (i+1) (val F)+((i:ℝ)+1-h)*law A (i+2) (val F) := by
  rw [twin,←tip_mul,←tip_before ha hi,←tip_next ha hi,←tip_mul,←tip_mul,←tip_add]
  exact tip_mono ha hi fun X hx v _ => pointwise_moon hr hh hx v

end
end Typical.Survival
