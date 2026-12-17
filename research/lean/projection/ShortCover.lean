import BranchBudget

/-!
# An exact short-clause cover before projecting any variables
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


variable {F : CNF V} {A : Clause V} {z : ℝ}

theorem cover_aux (hw : 0 < w) (hz : 1 ≤ z) (hn : (tall w F).card + A.card ≤ u)
    (hp : F.card ≤ p) (hf : within F A) (Q : Clause V) :
    ∃ B : Finset (Record V), (B.card:ℝ) ≤ potential z w (tall w F).card A.card ∧
      (∀ R ∈ B, Width R.1 w ∧ R.1.card ≤ p) ∧
      ∀ y, meets (F,Q) y ↔ ∃ R ∈ B, meets R y := by
  induction u using Nat.strong_induction_on generalizing F A Q with
  | h u ih =>
  by_cases hs : Width F w
  · exact ⟨{(F,Q)},by simpa using potential_one hz hw A.card (tall w F).card,
      by simpa using And.intro hs hp,by simp⟩
  unfold Width at hs
  push Not at hs
  obtain ⟨C,hc,hh⟩ := hs
  obtain ⟨U,_,hu,he⟩ := exists_subsuperset_card_eq (empty_subset C) (by simp) hh.le
  have h₁ := keep_tall (mem_filter.mpr ⟨hc,hh⟩) he
  have h₂ := trim_tall F U w
  have ha : U ⊆ A := hu.trans (hf C hc)
  have h₃ : (A \ U).card + w ≤ A.card := (le_of_eq (he ▸ card_sdiff_add_card_eq_card ha))
  obtain ⟨B,hb,hb',hB⟩ := ih _ (by omega : (tall w (keep F C U)).card + A.card < u)
    le_rfl ((keep_card hc U).trans hp) (keep_in hf hc hu) Q
  obtain ⟨D,hd,hd',hD⟩ := ih _ (by omega : (tall w (trimAll F U)).card + (A \ U).card < u)
    le_rfl (card_image_le.trans hp) (trim_in hf U) (Q ∪ U)
  refine ⟨B ∪ D,?_,?_,?_⟩
  · have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le B D)
    rw [Nat.cast_add] at ht
    exact ht.trans ((add_le_add hb hd).trans (branches hz hw h₁ h₂ h₃))
  · intro R hr
    exact (mem_union.mp hr).elim (hb' R) (hd' R)
  intro y
  rw [split_sat hu,hB,hD]
  simp only [mem_union]
  grind

theorem short_cover [Fintype V] (F : CNF V) (hw : 0 < w) (hz : 1 ≤ z) :
    ∃ B : Finset (Record V), (B.card:ℝ) ≤ potential z w F.card (Fintype.card V * 2) ∧
      (∀ R ∈ B, Width R.1 w ∧ R.1.card ≤ F.card) ∧
      ∀ y, Sat F y ↔ ∃ R ∈ B, meets R y := by
  obtain ⟨B,hb,hc,he⟩ := cover_aux hw hz le_rfl (le_refl F.card)
    (A:=univ) (fun _ _ => subset_univ _) ∅
  have ha : (univ : Finset (Lit V)).card = Fintype.card V * 2 := by simp [Lit]
  exact ⟨B,hb.trans (potential_mono hz (card_filter_le _ _) ha.le),hc,
    by simpa only [meets,missed,notMem_empty,false_implies,implies_true,and_true] using he⟩

end
end Robust.Wide
