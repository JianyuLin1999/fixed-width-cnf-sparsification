import DegreeReveal

/-!
# Two bounds on the decrease in a single potential
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}
variable {cost : Finset V → ℝ} {U Y : Finset V}

/-- The first bound pays for a probability step. The second pays for a region
where too many of the original large edges would have to be bought. -/
def Accounts (H : Graph V) (W : Finset V) (m : ℕ) (q δ : ℝ)
    (cost : Finset V → ℝ) : Prop :=
  ∀ C ⊆ W, ∀ A ⊆ C,
    12*m*q/δ * ((C.card:ℝ) - A.card) ≤ cost C - cost A ∧
    4*q^m/δ * (((induced (largeAt H ∅ m) C).card:ℝ) -
      (induced (largeAt H ∅ m) A).card) ≤ cost C - cost A

theorem Accounts.short_step (h : Accounts H W m q δ cost) (hc : C ⊆ W) (hs : S ⊆ C)
    (hm : 0 < m) (hd : 0 < δ) (hq : 0 < q) :
    Decision.Pays cost S C (3*δ/4) (3*m*q) 3 := by
  have hu : (3-3*δ/4)*(3*(m:ℝ)*q) ≤ 3*δ/4*(1+3*m*q)*(12*m*q/δ) := by
    field_simp
    nlinarith [show 0 ≤ (m:ℝ)*q*δ by positivity,sq_nonneg ((m:ℝ)*q)]
  intro A hA
  have hb := h C hc (S ∪ A) (union_subset hs (hA.trans sdiff_subset))
  have hp : 0 ≤ 3*δ/4*(1+3*(m:ℝ)*q) := by positivity
  refine (Decision.linear _ S C hs hu A hA).trans ?_
  exact mul_le_mul_of_nonneg_left ((le_of_eq (mul_sub _ _ _).symm).trans hb.1) hp

theorem Accounts.long_step (h : Accounts H W m q δ cost) (hc : C ⊆ W) (hs : S ⊆ C)
    (hd : 0 < δ) (hq : 0 < q) (hp : ∀ I, P I → Legal H I)
    (hb : B ⊆ C \ S)
    (hn : δ*B.card < 4*q^m*(induced (largeAt H S m) (S ∪ B)).card) :
    Partition P cost (fun _ Y => Y ⊂ C) S C := by
  let G := largeAt H ∅ m
  have hg : ∀ I, P I → Legal G I := fun I hi E he => hp I hi E (mem_filter.mp he).1
  refine reveal_cell subset_union_left (union_subset hs (hb.trans sdiff_subset)) hg ?_
  intro Y hy hj
  have hu : induced (largeAt H S m) (S ∪ B) ⊆ induced G (S ∪ B) :=
    filter_subset_filter _ (long_only H S m)
  have hr : ((induced (largeAt H S m) (S ∪ B)).card:ℝ) ≤
      (induced G C).card - ((induced G Y).card:ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (Nat.add_le_add_right (card_le_card hu) _).trans hj
  have hb' : ((S ∪ B).card:ℝ) ≤ S.card + (B.card:ℝ) := by
    exact_mod_cast card_union_le S B
  refine lt_of_le_of_lt (by linarith only [hb'] : ((S ∪ B).card:ℝ)-S.card ≤ B.card)
    (lt_of_lt_of_le ?_ (h C hc Y hy).2)
  rw [div_mul_eq_mul_div,lt_div_iff₀ hd]
  exact (by linarith only [hn] : (B.card:ℝ) * δ <
    4*q^m*(induced (largeAt H S m) (S ∪ B)).card).trans_le
    (mul_le_mul_of_nonneg_left hr (by positivity))

end
end Flagship.Containers.Routing.Degree
