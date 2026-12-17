import LostVertex

/-!
# A mixed-sample estimate that costs nothing extra for large marks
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


def rowBudget (n t : ℕ) (e : ℝ) :=
  2*((t:ℝ)*2^t/n)*(2^t * exceptionalSize t e)

theorem Calibrated.free_count (hc : Calibrated H j t x e)
    (hi : i ≤ t) (hl : rowBudget n t e ≤ e) (F : Finset (Point n)) :
    ((rare H F t i h e).card:ℝ) ≤ e * ideal n 2 0 i := by
  have hn := hc.size
  have he := hc.error
  have hp := ideal_pos hn 2 0 i
  by_cases hi' : i = 0
  · have he' : rare H F t i h e = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨_,_,hw⟩ := mem_biUnion.mp hx
      obtain ⟨Y,_,hy⟩ := mem_biUnion.mp hw
      obtain ⟨hX,hY,he⟩ := mem_filter.mp hy
      obtain ⟨B,_,hb⟩ := center_exceptions hc.size hc.common hc.nonnegative hc.error
        (by linarith [hc.small]) hc.comparison hc.square hi F Y
      obtain ⟨v,_,hv,_⟩ := hb X (uniform_layer H _ _ hX) hY he
      exact (card_pos.mpr ⟨v,hv⟩).ne' ((uniform_layer H _ _ hX).trans hi')
    rw [he',card_empty,Nat.cast_zero]
    positivity
  have hu := hc.accurate.small (i:=i-1) (by omega) (by have := hc.length;omega) hc.small hn
  have hv := pin_ideal hn (by omega : 1 ≤ i) hi
  rw [pow_one] at hv
  apply (hc.reinsert hi F h).trans
  apply (mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_left hv (by norm_num)))
    (mul_nonneg (by positivity) (size_pos _ _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hp.le)
  unfold rowBudget
  exact le_of_eq (by ring)

theorem Margins.wide_budget (m : Margins n j t h β γ σ Z) :
    rowBudget n t ((Z^3)⁻¹) ≤ (Z^3)⁻¹ := by
  have hn := m.size
  have hz := m.zpos
  have ht : 40*(t:ℝ)^2 ≤ Z^2 := by
    have h₀ : 16*(t:ℝ)^2 ≤ Z := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) m.shorter _) (by norm_num)).trans
        (m.polyBound (show 2 ≤ 4 by decide))
    nlinarith [m.big]
  have h₂ := m.pow_bound (show 1 ≤ h+2 by omega)
  rw [pow_one] at h₂
  have hh : 40*(t:ℝ)^2*((2:ℝ)^t)^3*Z^9 ≤ n :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul ht (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity))
      (by positivity)).trans (by rw [←pow_add,←pow_add]; exact m.nPower (by decide))
  rw [rowBudget,exceptionalSize,inv_pow,div_inv_eq_mul]
  field_simp
  linarith only [hh]

end
end Typical.Survival
