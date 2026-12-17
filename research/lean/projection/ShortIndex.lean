import UnboundedRate

/-!
# A joint catalogue for unbounded-width projection and charged widths
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


def entry (n k : ℕ) (x δ : ℝ) (l : Label) :=
  if l.2.1 ≤ l.2.2 ∧ inexpensive n k l.2.1 l.2.2 x δ
    then shortBook n l.2.1 (lengthCut n k l.2.1 x) l.2.2 else ∅

def catalogue (n k : ℕ) (x δ : ℝ) :=
  menu n k (entry n k x δ) ∪ Budget.variableBook n k x δ

theorem in_entry (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : a ≤ p) (h : inexpensive n k a p x δ) :
    shortBook n a (lengthCut n k a x) p ⊆ catalogue n k x δ := by
  have hp := h.cap hn hk hx hxn hd hd'
  intro U hu
  refine mem_union_left _ (mem_biUnion.mpr
    ⟨(0,a,p),Typical.Budget.chosen.mpr ⟨Nat.zero_le _,ha.trans hp,hp⟩,?_⟩)
  simp only [entry,if_pos (And.intro ha h)]
  exact hu

theorem menu_count (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (he : 3*((k:ℝ)+1)*n ≤ δ*demand n k x) :
    ((menu n k (entry n k x δ)).card:ℝ) ≤ Real.exp ((enlargement k+7)*δ*demand n k x) := by
  have he' : (n:ℝ) ≤ δ*demand n k x := by
    linarith only [he,Nat.cast_nonneg (α:=ℝ) n,show 0 ≤ (k:ℝ)*n by positivity]
  have h : ∀ l ∈ choices n k, ((entry n k x δ l).card:ℝ) ≤
      Real.exp ((enlargement k+6)*δ*demand n k x) := by
    intro l _
    unfold entry
    split
    · next h => exact h.2.description hn hk hx hxn hd h.1 he'
    simp only [card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le
  refine (pay _ h).trans
    ((mul_le_mul_of_nonneg_right (Budget.label_count k hn) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he]

theorem catalogue_count (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 3*((k:ℝ)+1)*n ≤ δ*demand n k x) :
    ((catalogue n k x δ).card:ℝ) ≤ Real.exp ((enlargement k+8)*δ*demand n k x) := by
  have hone : 1 ≤ δ*demand n k x := by
    linarith only [he,show (1:ℝ) ≤ n by exact_mod_cast hn,show 0 ≤ (k:ℝ)*n by positivity]
  have h₁ := menu_count hn hk hx hxn hd he
  have h₂ := Budget.variable_count hn hk hx hxn hd hd' he
  have ha : 4*δ*demand n k x ≤ (enlargement k+7)*δ*demand n k x := by
    linarith only [hone,mul_le_mul_of_nonneg_right (enlargement_ge k) (zero_le_one.trans hone)]
  have h₃ := add_le_add h₁ (h₂.trans (Real.exp_le_exp.mpr ha))
  rw [← two_mul] at h₃
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  refine h₃.trans ((mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hone]

end
end Robust.Wide
