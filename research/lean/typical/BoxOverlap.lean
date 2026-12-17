import BoxWeight

/-!
# Separating an exponential intersection penalty into its coordinates
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}


open Real

theorem area_gap (S : Finset J) (r : J → ℕ) (hs : 1 ≤ s)
    (h : ∀ j, 1 ≤ r j) (ht : ∀ j, r j ≤ s) :
    (∏ j ∈ S, r j) ≤ 1 + s^(S.card-1) * ∑ j ∈ S, (r j - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,add_tsub_cancel_right,sum_insert hi]
    have hb := prod_le_pow_card S r s (fun j _ => ht j)
    have hd : s^(S.card-1) ≤ s^S.card := Nat.pow_le_pow_right hs (by omega)
    calc
      _ = (∏ j ∈ S, r j) + (r i - 1)*(∏ j ∈ S, r j) := by
        rw [add_comm,←add_one_mul, Nat.sub_add_cancel (h i)]
      _ ≤ (1 + s^S.card * ∑ j ∈ S, (r j - 1)) + (r i - 1)*s^S.card := by
        exact Nat.add_le_add (ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _))
          (Nat.mul_le_mul_left _ hb)
      _ = _ := by ring

def bump (L : ℝ) (r : ℕ) := (r:ℝ) * exp (L * (r-1:ℝ))

theorem bump_nn (L : ℝ) (r : ℕ) : 0 ≤ bump L r := by unfold bump; positivity

theorem product_gap [Fintype J] (r : J → ℕ) (hs : 1 ≤ s) (hL : 0 ≤ L)
    (ht : ∀ j, r j ≤ s) :
    (↑(∏ j, r j):ℝ) * exp (L * ↑(∏ j, r j)) ≤
    exp L * ∏ j, bump (L*(s:ℝ)^(Fintype.card J-1)) (r j) := by
  by_cases h : ∀ j, 1 ≤ r j
  · have he : (↑(∏ j, r j):ℝ) ≤ 1 + (s:ℝ)^(Fintype.card J-1) * ∑ j, ((r j:ℝ)-1) := by
      have hx := Nat.cast_le (α:=ℝ) |>.mpr (area_gap univ r hs h ht)
      simp only [card_univ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,
        Nat.cast_sub (h _),Nat.cast_one] at hx
      exact hx
    simp only [bump,prod_mul_distrib,←exp_sum,←mul_sum]
    rw [mul_left_comm (exp L) _ (exp _),←exp_add,←Nat.cast_prod]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    refine (mul_le_mul_of_nonneg_left he hL).trans ?_
    exact le_of_eq (by ring)
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ j) (show r j = 0 by omega),Nat.cast_zero,zero_mul]
  exact mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => bump_nn _ _)

theorem partial_gap [Fintype J] (r : J → ℕ) (i : J) (hL : 0 ≤ L) (ht : ∀ j, r j ≤ s) :
    (↑(∏ j, r j):ℝ) * exp (L * ↑(∏ j, r j)) ≤
    (s:ℝ)^Fintype.card J * exp (L*(s:ℝ)^(Fintype.card J-1)*r i) := by
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · have hb := prod_le_pow_card univ r s (fun j _ => ht j)
    rw [card_univ] at hb
    exact_mod_cast hb
  rw [exp_le_exp,mul_assoc L]
  have hb := Nat.mul_le_mul_right (r i) (prod_le_pow_card (univ.erase i) r s (fun j _ => ht j))
  rw [prod_erase_mul _ _ (mem_univ _),card_erase_of_mem (mem_univ _),card_univ] at hb
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hL

end
end Typical.Boxes
