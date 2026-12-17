import Assignments

/-!
# A quadratic lower bound on the area of a list of anchors
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n k : ℕ} {H R : Graph n 2} {x z q d : ℝ} {S : Point n}
variable {I : Finset (Graph n 2)} {F : Graph n 2 → Point n}

def bill (z q : ℝ) (k : ℕ) := (k:ℝ)*z/4 - (k.choose 2:ℝ)*q/16

@[simp] theorem bill_zero (z q : ℝ) : bill z q 0 = 0 := by simp [bill]
@[simp] theorem bill_one (z q : ℝ) : bill z q 1 = z/4 := by
  norm_num [bill,Nat.choose_eq_zero_of_lt (by decide : 1 < 2)]

theorem bill_step (z q : ℝ) (k : ℕ) :
    bill z q (k+1) = bill z q k + (z/4-k*q/16) := by
  unfold bill
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  push_cast
  ring

def Billed (H : Graph n 2) (k : ℕ) (z q : ℝ) (R : Graph n 2) (S : Point n) : Prop :=
  S.card ≤ k ∧ bill z q S.card * n.choose 2 ≤ ((occupied H R S).card:ℝ)

def Small (I : Finset (Graph n 2)) (d : ℝ) :=
  ∀ R ∈ I, (R.card:ℝ) ≤ d*n.choose 2

theorem area (H : Graph n 2) (S : Point n) (hr : (R.card:ℝ) ≤ d*n.choose 2) :
    ((occupied H R S).card:ℝ) ≤ d*n.choose 2 :=
  (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hr

theorem billed_empty (H : Graph n 2) (k : ℕ) (z q : ℝ) (R : Graph n 2) :
    Billed H k z q R ∅ := by
  simp [Billed]

theorem valid_empty (I : Finset (Graph n 2)) {P : Graph n 2 → Point n → Prop}
    (hp : ∀ R ∈ I, P R ∅) : Valid I P (fun _ => ∅) :=
  ⟨fun _ _ _ _ _ => disjoint_empty_left _,hp⟩

theorem billed_step (hn : 2 ≤ n) (hr : (R.card:ℝ) ≤ d*n.choose 2)
    (hd : d < bill z q (k+1)) (h : Billed H k z q R S)
    (v : Fin n) (hv : v ∉ S)
    (he : ((occupied H R S).card:ℝ) + (z/4 - S.card*q/16)*n.choose 2 ≤
        ((occupied H R (insert v S)).card:ℝ)) :
    Billed H k z q R (insert v S) := by
  have hp : bill z q (insert v S).card * n.choose 2 ≤ ((occupied H R (insert v S)).card:ℝ) := by
    rw [card_insert_of_notMem hv,bill_step,add_mul]
    exact (add_le_add h.2 le_rfl).trans he
  refine ⟨?_,hp⟩
  by_contra! ht
  have ha : (insert v S).card = k+1 := by
    rw [card_insert_of_notMem hv] at ht ⊢
    have := h.1
    omega
  rw [ha] at hp
  exact (mul_lt_mul_of_pos_right hd (Nat.cast_pos.mpr (Nat.choose_pos hn))).not_ge
    (hp.trans (area H _ hr))

theorem first_round (hn : 2 ≤ n) (hs : Small I d)
    (hd : d < bill z q (k+1)) (ha : Advance H I x z q) :
    ∃ G, Valid I (Billed H k z q) G ∧ (n:ℝ) ≤ (I.biUnion G).card + x*n :=
  saturate (valid_empty I (fun R _ => billed_empty H k z q R)) ha
    (fun R hr _ hp => billed_step hn (hs R hr) hd hp)

end
end Typical.FirstWindow
