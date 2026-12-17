import VertexSamples
import MarginalSize

/-!
# Cost of prescribing a few vertices in a short clique
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}


theorem root_step (n i : ℕ) : ((i:ℝ)+1)*ideal n 2 0 (i+1) =
    Links.ratio i*n*ideal n 2 0 i := by
  have he := ideal_split n 2 i 1
  rw [show ideal n 2 i 1 = Extensions.volume n 2 i 1 / (Nat.factorial 1:ℝ) from rfl,volume_one (by decide : 0 < 2),Nat.factorial_one,Nat.cast_one,div_one,
    Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one,loss,
    show 2 - 1 = 1 by decide,Nat.choose_one_right] at he
  rw [← he,Links.ratio]
  ring

theorem pin_ideal (hn : 0 < n) (hs : s ≤ i) (hi : i ≤ t) :
    ideal n 2 0 (i-s) ≤ ((t:ℝ)*2^t/n)^s * ideal n 2 0 i := by
  induction s with
  | zero => simp
  | succ s ih =>
    let k := i-(s+1)
    have he : i-s = k+1 := by unfold k; omega
    have hk : k+1 ≤ t := by omega
    have h₁ : ((k:ℝ)+1)*2^k ≤ (t:ℝ)*2^t := by
      exact mul_le_mul (by exact_mod_cast hk)
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    have hr : (n:ℝ)*ideal n 2 0 k = ((k:ℝ)+1)*2^k*ideal n 2 0 (k+1) := by
      rw [mul_right_comm,mul_assoc]
      have h := root_step n k
      rw [Links.ratio] at h
      field_simp at h
      linarith
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (n:ℝ),hr]
    exact mul_le_mul_of_nonneg_right h₁ (ideal_pos hn _ _ _).le

def pinned (H : Graph n 2) (i : ℕ) (Y : Point n) :=
  (layer i H).filter fun X => Y ⊆ X

theorem pin_count (H : Graph n 2) (i : ℕ) (Y : Point n) :
    (pinned H i Y).card ≤ (layer (i-Y.card) H).card := by
  have hi : pinned H i Y ⊆ (layer (i-Y.card) H).image (Y ∪ ·) := by
    intro X hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨X \ Y,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono sdiff_subset).trans (mem_filter.mp hm).2⟩,
        by rw [card_sdiff_of_subset hy,hc]⟩,union_sdiff_of_subset hy⟩
  exact (card_le_card hi).trans card_image_le

theorem pin_bound (hn : 0 < n) (ha : Accurate j q e H) (he : e ≤ 1/2)
    (ht : t ≤ q) (hj : t ≤ j) (hi : i ≤ t) (Y : Point n) :
    ((pinned H i Y).card:ℝ) ≤ 2*((t:ℝ)*2^t/n)^Y.card*ideal n 2 0 i := by
  by_cases h : Y.card ≤ i
  · apply (Nat.cast_le.mpr (pin_count H i Y)).trans
    apply (ha.small (by omega) (by omega) he hn).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pin_ideal hn h hi) (by norm_num)
  have hem : pinned H i Y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hx
    exact h ((card_le_card (mem_filter.mp hx).2).trans_eq (uniform_layer _ _ _ (mem_filter.mp hx).1))
  rw [hem,card_empty,Nat.cast_zero]
  have := ideal_pos hn 2 0 i
  positivity

end
end Typical.Survival
