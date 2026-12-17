import BarrierPotential

/-!
# Variable exposure and the total cost of a uniform schedule
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem Transition.advance_bound (g : Transition n k s p q t a M) (hd : (2:ℝ)^l ≤ q*n)
    (h : ℕ) : reached l h k - reached l h s ≤ 720*(a/q) := by
  have hx := g.down
  have hw := g.wage
  have hk := g.half
  have h₁ : reached l h k - reached l h s =
      ∑ i ∈ touched h s k, (advance l i k-advance l i s) := by
    rw [reached,reached,←sum_sub_distrib]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hn' : ¬ (2^i < k ∧ s < 2*2^i) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    have he : length i k = length i s := by unfold length;omega
    simp [advance,he]
  rw [h₁]
  calc
    _ ≤ ∑ _i ∈ touched h s k, 360*(a/q) := by
      apply sum_le_sum
      intro i hi
      have hh := (mem_filter.mp hi).2.2
      have ht := g.toll (show k ≤ 4*2^i by omega) hd
      have hd' := length_mono hx.le i
      have he : (length i k:ℝ)-length i s ≤ k-(s:ℝ) := by
        rw [←Nat.cast_sub hd'.1,←Nat.cast_sub hx.le]
        exact_mod_cast hd'.2
      rw [advance,advance,←sub_div,←mul_sub,div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
        (ht.trans_eq (by ring))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hs : ((touched h s k).card:ℝ) ≤ 2 := by exact_mod_cast small_support hk h
      linarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ a/q)]

/-- No restriction on the times of successive estimates other than the range
    encoded in each transition. The total time is the sum of their exposures. -/
inductive Schedule (n : ℕ) (p q M : ℝ) : ℕ → ℝ → Prop where
  | first : Schedule n p q M 1 0
  | stride {k s : ℕ} {a t x : ℝ} (plan : Schedule n p q M s x)
    (g : Transition n k s p q t a M) : Schedule n p q M k (x+a)

theorem Schedule.potential (hs : Schedule n p q M k x) (hd : (2:ℝ)^l ≤ q*n)
    (h : ℕ) : reached l h k ≤ 720*(x/q) := by
  induction hs with
  | first => simp [start_cost]
  | stride _ g ih =>
    rw [add_div];linarith [g.advance_bound hd h]

theorem lower_schedule (hs : Schedule n p q M k x) (hd : (2:ℝ)^l ≤ q*n)
    (hk : 2^h ≤ k) : (stageCost l h:ℝ) ≤ 720*(x/q) := by
  rw [←final_cost hk]
  exact hs.potential hd h

end
end Flagship.Containers.Routing.RatioBound.Barrier
