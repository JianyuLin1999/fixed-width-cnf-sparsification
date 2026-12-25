import MixMasked

/-!
# A threshold for positive branch probabilities
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {f g : I → ℝ} {B : Finset I}

def value (J : Finset I) (a f : I → ℝ) := exp (∑ i ∈ J, a i * log (f i))

theorem value_pos (J : Finset I) (a f : I → ℝ) : 0 < value J a f := exp_pos _

theorem scale_value (hf : ∀ i ∈ J, 0 < f i) (hg : ∀ i ∈ J, 0 < g i) (a : I → ℝ) :
    value J a (fun i => f i * g i) = value J a f * value J a g := by
  rw [value,value,value,←exp_add,←sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i hi => by rw [log_mul (hf i hi).ne' (hg i hi).ne',mul_add]

theorem choose_low (ht : 0 < t) (hu : t < 1) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hf : ∀ i ∈ J, 0 ≤ f i ∧ f i ≤ 1)
    (hd : (∑ i ∈ J, a i * increment t (f i)) = b)
    (hl : 1-t < exp (-b)) :
    ∃ B ⊆ J, (∑ i ∈ B, a i) < 1 ∧ (∀ i ∈ J, i ∉ B → 0 < f i) ∧
      exp (-b) ≤ 1-t + t * value J a (fun i => if i ∈ B then 1 else f i) := by
  have hn := fun i hi => inc_nonneg ht.le hu (hf i hi).1 (hf i hi).2
  have hb : 0 ≤ b := hd ▸ sum_nonneg fun i hi => mul_nonneg (ha i hi) (hn i hi)
  obtain ⟨y,hy,hi,he,hm⟩ := threshold ht hu hb hl
  let B := J.filter (fun i => b < increment t (f i))
  have hy' : ∀ i ∈ J, i ∉ B → y ≤ f i :=
    fun i hj hn' => hm _ (hf i hj).1 (not_lt.mp fun he' => hn' (mem_filter.mpr ⟨hj,he'⟩))
  refine ⟨B,filter_subset _ _,exceptional ha hn hd,fun i hj hh => hy.trans_le (hy' i hj hh),?_⟩
  rw [←he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (masked_sum ht hu ha hf hd hy hi he hy') ht.le) _

end
end Flagship.Containers.Routing.Rounding.Mixture
