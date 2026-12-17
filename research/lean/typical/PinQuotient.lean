import PinsTogether

/-!
# Cardinal identities for rooted counts and their prices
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


theorem pin_grows (H : Graph n 2) (j : ℕ) (Y : Point n) :
    (pinned H j Y).card ≤ (grows H Y (j-Y.card)).card := by
  have hi : pinned H j Y ⊆ (grows H Y (j-Y.card)).image (Y ∪ ·) := by
    intro X hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨X \ Y,mem_grows.mpr
      ⟨by rw [card_sdiff_of_subset hy,hc],disjoint_left.mpr (fun _ hn hm => (mem_sdiff.mp hm).2 hn),?_⟩,union_sdiff_of_subset hy⟩
    rw [fresh,union_sdiff_of_subset hy]
    exact sdiff_subset.trans (mem_filter.mp hm).2
  exact (card_le_card hi).trans card_image_le

theorem pin_present (hx : (pinned H j Y).Nonempty) : Y ∈ layer Y.card H ∧ Y.card ≤ j := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(edges_mono h₂).trans
    (mem_filter.mp h₃).2⟩,rfl⟩,(card_le_card h₂).trans_eq h₄⟩

def unitPrice (n j i : ℕ) := factor i * ((j:ℝ)/n)^i
def pinPrice (n j i : ℕ) := (j.choose i:ℝ)/ideal n 2 0 i

theorem pin_price (hn : 0 < n) (hj : i ≤ j) :
    ideal n 2 i (j-i) = pinPrice n j i * ideal n 2 0 j := by
  have hh := ideal_split n 2 i (j-i)
  rw [Nat.add_sub_of_le hj] at hh
  rw [pinPrice,div_mul_eq_mul_div,eq_div_iff (ideal_pos hn _ _ _).ne',mul_comm]
  exact hh

theorem pin_formula (n j i : ℕ) :
    pinPrice n j i = factor i * ((i.factorial:ℝ)*j.choose i/(n:ℝ)^i) := by
  rw [pinPrice,ideal,volume_root (by decide : 0 < 2),factor,div_div_eq_mul_div,
    div_div_eq_mul_div]
  ring

theorem pin_nominal (n j i : ℕ) : pinPrice n j i ≤ unitPrice n j i := by
  rw [pin_formula,unitPrice,div_pow]
  apply mul_le_mul_of_nonneg_left _ (factor_pos _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := Nat.descFactorial_le_pow j i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h

theorem pin_discount (n : ℕ) (hj : 0 < j) (ht : i ≤ j) (hi : i ≤ h) :
    (1-(h:ℝ)^2/j)*unitPrice n j i ≤ pinPrice n j i := by
  have hl := factorial_lower hj ht
    (show (i:ℝ)^2 ≤ (h:ℝ)^2/j * j by rw [div_mul_cancel₀ _ (by positivity)];gcongr)
  rw [unitPrice,div_pow,pin_formula,mul_left_comm,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by positivity)) (factor_pos _).le

end
end Typical.Survival
