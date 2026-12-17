import BarrierMatch

/-!
# Quadratic cost at polynomial cover price
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem quadratic (hh : 2*s ≤ h) (hl : 3*s ≤ l) : s*s ≤ stageCost l h := by
  calc
    _ = ∑ _i ∈ Ico s (2*s), s := by
      rw [sum_const,Nat.card_Ico,smul_eq_mul,show 2*s-s=s by omega]
    _ ≤ ∑ i ∈ Ico s (2*s), due l i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hj⟩ := mem_Ico.mp hi
      have ht : i < 2^i := Nat.lt_two_pow_self
      unfold due;omega
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro i hi
      exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le hh)

theorem polynomial_price (hs : Schedule n p q M k x)
    (hd : (2:ℝ)^(3*s) ≤ q*n) (hk : 2^(2*s) ≤ k) (hp : x ≤ p/4) (hq : 0 < q) :
    (s:ℝ)^2 ≤ 180*(p/q) := by
  apply le_trans _ (budget hs hd hk hp hq)
  rw [pow_two]
  exact_mod_cast quadratic (s:=s) le_rfl le_rfl

theorem saturation (hl : 2^h + h ≤ l) : stageCost l h + 1 = 2^h := by
  induction h with
  | zero => simp [stageCost]
  | succ h ih =>
    rw [pow_succ] at hl ⊢
    have hs := ih (by omega)
    rw [stageCost,sum_range_succ,due]
    unfold stageCost at hs
    omega

end
end Flagship.Containers.Routing.RatioBound.Barrier
