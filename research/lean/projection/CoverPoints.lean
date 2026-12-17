import DigitPins

/-!
# Point inclusion bound on every block, averaged over ordinary and damaged records
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


def pin (l : ℕ) (z : Plan k d w) (p : Fin w × Fin k) (a : Fin g) : Var k d g w l :=
  .inr (pool (z p.1) p.2,a)

theorem point_count {z : Plan k d w} (hz : z ∈ plans k d w)
    (b : Flags k d w l) (Q : Zeros k d g w l) :
    (g:ℝ)^Q.card * (∑ y : Digits k g w, if Q ⊆ sites (Sum.inl (b,z,y)) then (1:ℝ) else 0) ≤
      (Fintype.card (Digits k g w):ℝ) := by
  have hi (i j : Fin w × Fin k) (a b : Fin g)
      (he : pin l z i a = pin l z j b) : i = j ∧ a = b := by
    have h := Sum.inr.inj he
    have hh := congrArg Prod.fst h
    exact ⟨Prod.ext (different_slots hz hh) (congrArg Prod.fst hh),congrArg Prod.snd h⟩
  have hh := pins Q (pin l z) hi
  rw [Fintype.card_congr (Equiv.curry (Fin w) (Fin k) (Fin g))] at hh
  refine le_trans (le_of_eq (congrArg ((g:ℝ)^Q.card * ·) ?_)) hh
  refine Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun y => ?_
  have he : sites (Sum.inl (b,z,y)) =
      univ.image (fun p : Fin w × Fin k => pin l z p (y p.1 p.2)) := by
    ext v
    simp [sites,live,cores,coreSet,point,pin]
  rw [he]
  congr 4
  exact Subsingleton.elim _ _

theorem seed_mass (Q : Zeros k d g w l) :
    (g:ℝ)^Q.card *
      (∑ m ∈ seeds k d g w l, if Q ⊆ sites (Sum.inl m) then fee (Sum.inl m) else 0) ≤
      ∑ m ∈ seeds k d g w l, fee (Sum.inl m) := by
  rw [seeds,sum_product,sum_product,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_product,sum_product,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have ha : 0 ≤ (digitFee k g)^w := by unfold digitFee norm; positivity
  have hb := mul_le_mul_of_nonneg_right (point_count hz b Q) ha
  rw [mul_assoc,sum_mul] at hb
  simpa only [ite_mul,one_mul,zero_mul,fee,sum_const,nsmul_eq_mul,card_univ] using hb

theorem local_pins (Q : Zeros k d g w l) :
    (g:ℝ)^Q.card *
      (∑ m ∈ modes k d g w l, if Q ⊆ sites m then fee m else 0) ≤
      Robust.mass fee (modes k d g w l) := by
  by_cases h : Q = ∅
  · simp [h,Robust.mass]
  rw [Robust.mass,modes,sum_disjSum,sum_disjSum,mul_add]
  refine add_le_add (seed_mass Q) ?_
  simp [sites,live,h,fee]

end
end Robust.Explicit
