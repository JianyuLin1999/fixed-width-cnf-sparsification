import ExplicitInput

/-!
# Charging the extra clauses to one state coordinate or a repeated pool
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


variable [Fintype V] [Fintype X] {s : ℕ}

def completeWith (f : X → Finset V) (s : ℕ) :=
  (univ ×ˢ univ.powersetCard s).image (fun p => f p.1 ∪ p.2)

theorem complete_size (f : X → Finset V) (s : ℕ) :
    (completeWith f s).card ≤ Fintype.card X * Fintype.card V ^ s := by
  refine card_image_le.trans ?_
  rw [card_product,card_powersetCard,card_univ,card_univ]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

theorem complete_mem {f : X → Finset V} {Z : Finset V} {x : X} (hx : f x ⊆ Z)
    (hs : s = Z.card - (f x).card) : Z ∈ completeWith f s := by
  exact mem_image.mpr ⟨(x,Z \ f x),mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr
    ⟨subset_univ _,(card_sdiff_of_subset hx).trans hs.symm⟩⟩,union_sdiff_of_subset hx⟩

def stateClause (g : ℕ) (s : State k d w × Fin l) : Zeros k d g w l := {Sum.inl s}
def pointPair (w l : ℕ) (s : Pool k d × Fin g × Fin g) : Zeros k d g w l :=
  {Sum.inr (s.1,s.2.1),Sum.inr (s.1,s.2.2)}

theorem check_count :
    (forbidden k (bases k d g w l k)).card ≤
      Fintype.card (State k d w) * l * Fintype.card (Var k d g w l)^(k-1)
      + Fintype.card (Pool k d) * (g*g) * Fintype.card (Var k d g w l)^(k-2) := by
  let A := completeWith (stateClause (k:=k) (d:=d) (w:=w) (l:=l) g) (k-1)
  let B := completeWith (pointPair (k:=k) (d:=d) (g:=g) w l) (k-2)
  have hh : forbidden k (bases k d g w l k) ⊆ A ∪ B := by
    intro Z hz
    obtain ⟨hc,hn⟩ := mem_forbidden.mp hz
    by_cases hs : ∃ s, Sum.inl s ∈ Z
    · obtain ⟨s,hs⟩ := hs
      apply mem_union_left
      exact complete_mem (x:=s) (singleton_subset_iff.mpr hs) (by simp [stateClause,hc])
    have he : ¬ OK Z := fun ho => hn (base_iff.mpr (Or.inl ho))
    unfold OK at he
    push Not at he
    obtain ⟨a,ha,b,hb,he⟩ := he
    rcases a with a|⟨p,i⟩
    · exact (hs ⟨_,ha⟩).elim
    rcases b with b|⟨q,j⟩
    · exact (hs ⟨_,hb⟩).elim
    simp only [Pair,Classical.not_imp] at he
    obtain ⟨rfl,hne⟩ := he
    have hd : (Sum.inr (p,i) : Var k d g w l) ≠ Sum.inr (p,j) := by simp [hne]
    apply mem_union_right
    exact complete_mem (x:=(p,i,j)) (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [hc,pointPair,card_pair hd])
  refine (card_le_card hh).trans ((card_union_le _ _).trans ?_)
  have h₁ := complete_size (stateClause (k:=k) (d:=d) (w:=w) (l:=l) g) (k-1)
  have h₂ := complete_size (pointPair (k:=k) (d:=d) (g:=g) w l) (k-2)
  simpa only [Fintype.card_prod,Fintype.card_fin,A,B] using! Nat.add_le_add h₁ h₂

theorem clause_count :
    (forbidden k (solutions k d g w l)).card ≤
      Fintype.card (Core k d g) + (forbidden k (bases k d g w l k)).card := by
  have he : forbidden k (solutions k d g w l) ⊆
      univ.image coreSet ∪ forbidden k (bases k d g w l k) := by
    intro Z hz
    obtain ⟨hc,hn⟩ := mem_forbidden.mp hz
    by_cases hb : Z ∈ bases k d g w l k
    · have hh : label Z ≠ ∅ := fun he => hn (mem_filter.mpr ⟨hb,he⟩)
      obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hh
      exact mem_union_left _ (mem_image.mpr ⟨u,mem_univ _,eq_of_subset_of_card_le
        (label_iff.mp hu) (by rw [hc,core_size])⟩)
    exact mem_union_right _ (mem_forbidden.mpr ⟨hc,hb⟩)
  refine (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact card_image_le.trans_eq card_univ

end
end Robust.Explicit
