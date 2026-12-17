import StackPins

/-!
# The cost of avoiding a fixed list of local labels
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


def survives (D : Finset (Core k d g)) (m : Mode k d g w l) :=
  match m with
  | .inl s => univ.filter fun i => (s.2.1 i, s.2.2 i) ∈ D
  | .inr _ => ∅

def penalty (D : Finset (Core k d g)) (m : Mode k d g w l) :=
  Real.exp (-((survives D m).card:ℝ))

def liftAll (y : Digits k g w) : Word k g w := fun i => lift (y i)

theorem penalty_eq (hk : 0 < k) (D : Finset (Core k d g))
    {z : Plan k d w} (hz : z ∈ plans k d w) (b : Flags k d w l) (y : Digits k g w) :
    penalty D (Sum.inl (b,z,y)) = wordCost w D (-1) (active z (liftAll y)) := by
  rw [word_formula (plan_inj hk hz)]
  have he (i : Fin w) :
      weight w D (-1) (z i) (liftAll y i) =
      if (z i,y i) ∈ D then Real.exp (-1) else 1 := by
    by_cases h : (z i,y i) ∈ D <;> simp [liftAll,letter_full,h]
  simp_rw [he]
  rw [← prod_filter,prod_const,← Real.exp_nat_mul,mul_neg_one]
  rfl

theorem plan_penalty (hk : 0 < k) (D : Finset (Core k d g))
    {z : Plan k d w} (hz : z ∈ plans k d w) (b : Flags k d w l) :
    ∑ y : Digits k g w, penalty D (Sum.inl (b,z,y)) ≤
      ∑ x : Word k g w, wordCost w D (-1) (active z x) := by
  have h : Function.Injective (@liftAll k g w) :=
    fun _ _ he => funext fun i => lift_inj (congrFun he i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image liftAll))
    (fun _ _ _ => (Real.exp_pos _).le))
  rw [sum_image h.injOn]
  exact le_of_eq (sum_congr rfl fun y _ => penalty_eq hk D hz b y)

theorem seed_penalty (hk : 0 < k) (hr : Room k g w) (hd : 18*Mixing.rank k w ≤ d)
    (D : Finset (Core k d g)) :
    ∑ m ∈ seeds k d g w l, fee (Sum.inl m)*penalty D (Sum.inl m) ≤
      Real.exp (5-Side.portion D/2*w)*
        ∑ m ∈ seeds k d g w l, fee (Sum.inl m) := by
  rw [seeds,sum_product,sum_product,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_product,sum_product]
  have hh := (sum_le_sum (fun z hz => plan_penalty hk D hz b)).trans (ordinary hr hk hd D)
  simp only [fee,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [normalization,size] at hh
  have he : Fintype.card (Digits k g w) = Fintype.card (Digit k g)^w := by
    simp [Digits]
  rw [he,Nat.cast_pow]
  have h₁ : 0 ≤ digitFee k g ^ w := by unfold digitFee norm; positivity
  exact (mul_le_mul_of_nonneg_left hh h₁).trans_eq (by ring)

end
end Robust.Explicit
