import SmallCenters
import Split

/-!
# The probability law of a uniform unordered subsample
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Blocks

variable {ι : Type*} {K : Finset ι} {f g : ι → ℝ} {d : ℝ}

def avg (K : Finset ι) (f : ι → ℝ) := (∑ x ∈ K, f x) / K.card

theorem avg_mono (h : ∀ x ∈ K, f x ≤ g x) : avg K f ≤ avg K g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_congr (h : ∀ x ∈ K, f x = g x) : avg K f = avg K g := by
  rw [avg,avg,sum_congr rfl h]

theorem avg_nn (h : ∀ x ∈ K, 0 ≤ f x) : 0 ≤ avg K f :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem avg_le (hd : 0 ≤ d) (h : ∀ x ∈ K, f x ≤ d) : avg K f ≤ d := by
  by_cases hk : K.Nonempty
  · rw [avg,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hk)),mul_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul K f d h
  simp [avg,not_nonempty_iff_eq_empty.mp hk,hd]

theorem avg_const (hk : K.Nonempty) (d : ℝ) : avg K (fun _ => d) = d := by
  rw [avg,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr (card_pos.mpr hk)).ne']

theorem avg_abs (K : Finset ι) (f : ι → ℝ) :
    |avg K f| ≤ avg K (fun x => |f x|) := by
  rw [avg,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem avg_add (K : Finset ι) (f g : ι → ℝ) :
    avg K (fun x => f x+g x) = avg K f + avg K g := by
  rw [avg,sum_add_distrib,add_div]; rfl

theorem avg_sub (K : Finset ι) (f g : ι → ℝ) :
    avg K (fun x => f x-g x) = avg K f - avg K g := by
  rw [avg,sum_sub_distrib,sub_div]; rfl

theorem avg_mul (K : Finset ι) (d : ℝ) (f : ι → ℝ) :
    avg K (fun x => d*f x) = d*avg K f := by rw [avg,← mul_sum,mul_div_assoc]; rfl

theorem avg_sum {κ : Type*} (K : Finset ι) (R : Finset κ) (f : ι → κ → ℝ) :
    avg K (fun x => ∑ y ∈ R, f x y) = ∑ y ∈ R, avg K (fun x => f x y) := by
  simp only [avg,← sum_div]; rw [sum_comm]

theorem nested_sum (X : Point n) (f : Point n → ℝ) (hs : s ≤ i) :
    ∑ Y ∈ X.powersetCard i, ∑ Z ∈ Y.powersetCard s, f Z =
      ((X.card-s).choose (i-s):ℝ) * ∑ Z ∈ X.powersetCard s, f Z := by
  have h (Y) (hy : Y ∈ X.powersetCard i) :
      ∑ Z ∈ Y.powersetCard s, f Z = ∑ Z ∈ X.powersetCard s, if Z ⊆ Y then f Z else 0 := by
    rw [← sum_filter]
    have he : Y.powersetCard s = (X.powersetCard s).filter (· ⊆ Y) := by
      ext Z
      simp only [mem_powersetCard,mem_filter]
      exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hy).1,h.2⟩,h.1⟩,
        fun h => ⟨h.2,h.1.2⟩⟩
    rw [he]
  rw [sum_congr rfl h,sum_comm,mul_sum]
  refine sum_congr rfl fun Z hz => ?_
  obtain ⟨hz,hc⟩ := mem_powersetCard.mp hz
  rw [← sum_filter,sum_const,nsmul_eq_mul,superset_count hz (hc.le.trans hs),hc]

theorem avg_nested (f : Point n → ℝ) (hs : s ≤ i) (hi : i ≤ X.card) :
    avg (X.powersetCard i) (fun Y => ∑ Z ∈ Y.powersetCard s, f Z) =
      (i.choose s:ℝ) * avg (X.powersetCard s) f := by
  have hp : (0:ℝ) < X.card.choose s := Nat.cast_pos.mpr (Nat.choose_pos (hs.trans hi))
  have hq : (0:ℝ) < X.card.choose i := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have h : (X.card.choose i:ℝ) * i.choose s = X.card.choose s * ((X.card-s).choose (i-s):ℝ) := by
    exact_mod_cast Nat.choose_mul hs
  rw [avg,avg,nested_sum X f hs,card_powersetCard,card_powersetCard]
  field_simp
  linear_combination -(∑ Z ∈ X.powersetCard s, f Z) * h

end
end Typical.Survival
