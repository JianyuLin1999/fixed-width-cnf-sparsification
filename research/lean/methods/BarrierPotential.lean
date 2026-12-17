import BarrierBlockCost

/-!
# The sum of normalized advances and its support
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def stageCost (l h : ℕ) := ∑ i ∈ range h, due l i

def advance (l i k : ℕ) : ℝ := (due l i:ℝ) * length i k / 2^i

def reached (l h k : ℕ) := ∑ i ∈ range h, advance l i k

def touched (h s k : ℕ) := (range h).filter fun i => 2^i < k ∧ s < 2*2^i

theorem small_support (hk : k ≤ 2*s) (h : ℕ) : (touched h s k).card ≤ 2 := by
  by_cases hn : (touched h s k).Nonempty
  · let i := (touched h s k).min' hn
    have hi := (mem_filter.mp (min'_mem _ hn)).2.2
    change s < 2*2^i at hi
    have he : touched h s k ⊆ Icc i (i+1) := by
      intro j hj
      have ht := (mem_filter.mp hj).2.1
      refine mem_Icc.mpr ⟨min'_le _ _ hj,?_⟩
      by_contra! hh
      have h₁ := Nat.pow_le_pow_right (show (2:ℕ)>0 by norm_num)
        (show i+2 ≤ j by omega)
      rw [pow_add] at h₁
      omega
    apply (card_le_card he).trans
    rw [Nat.card_Icc];omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty];omega

theorem start_cost (l h : ℕ) : reached l h 1 = 0 := by
  apply sum_eq_zero
  intro i _
  have hi : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by norm_num)
  have he : length i 1 = 0 := by unfold length;omega
  simp [advance,he]

theorem final_cost (hk : 2^h ≤ k) (l : ℕ) :
    reached l h k = stageCost l h := by
  rw [stageCost,Nat.cast_sum,reached]
  apply sum_congr rfl
  intro i hi
  have hh := Nat.pow_le_pow_right (show (2:ℕ)>0 by norm_num)
    (show i+1 ≤ h from mem_range.mp hi)
  rw [pow_succ'] at hh
  have he : length i k = 2^i := by unfold length;omega
  rw [advance,he,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)]

end
end Flagship.Containers.Routing.RatioBound.Barrier
