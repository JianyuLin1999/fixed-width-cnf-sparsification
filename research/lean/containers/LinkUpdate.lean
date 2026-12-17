import MarkedGrowth

/-!
# A hereditary condition on the number of vertices that cannot be inserted
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


theorem legal_tail (hx : Legal H X) : Legal (tails H X) Y ↔ Legal H (X ∪ Y) := by
  constructor
  · intro h E he hu
    exact h (E \ X) (is_tail.mpr ⟨⟨_,he,rfl⟩,sdiff_nonempty.mpr (hx E he)⟩) (cut.mpr hu)
  · intro h F hf hu
    obtain ⟨E,he,rfl⟩ := (is_tail.mp hf).1
    exact h E he (cut.mp hu)

theorem block_tail (hx : Legal H X) :
    blocked (tails H X) W Y = blocked H W (X ∪ Y) := by
  ext v
  simp only [blocked,mem_filter,legal_tail hx,union_insert]

theorem thinLinks.shift (ht : thinLinks H W q x d) (hx : Legal H X) (hd : 0 ≤ d) :
    thinLinks (tails H X) W q (x+d*X.card) d := by
  intro Y hy
  rw [block_tail hx]
  refine (ht _ ((legal_tail hx).mp hy)).trans ?_
  have h : ((X ∪ Y).card : ℝ) ≤ X.card + (Y.card:ℝ) := by
    exact_mod_cast card_union_le X Y
  nlinarith [mul_le_mul_of_nonneg_left h hd]

theorem ranked.shift (hr : ranked H W r) (X : Finset V) : ranked (tails H X) W r := by
  intro F hf
  obtain ⟨⟨E,he,rfl⟩,hn⟩ := is_tail.mp hf
  exact ⟨hn,sdiff_subset.trans (hr E he).2.1,(card_le_card sdiff_subset).trans (hr E he).2.2⟩

theorem advanced (hr : ranked H W r) (A : Graph V) (X : Finset V) (s : ℕ) :
    advance H A X s ⊆ tails H X ∧ ranked (advance H A X s) W s := by
  have h : advance H A X s ⊆ tails H X := fun E he =>
    trim_subset _ (mem_filter.mp he).1
  exact ⟨h,fun F hf => ⟨((hr.shift X) _ (h hf)).1,((hr.shift X) _ (h hf)).2.1,
    (mem_filter.mp hf).2.1⟩⟩

theorem lift_advance (hx : Legal H X) (ha : A ⊆ H) (hG : Covers G (advance H A X s)) :
    Covers (delayed H A X s ∪ G) A := by
  have hc := cover_move (s := s) hx ha
  constructor
  · intro E he
    obtain ⟨F,hf,hu⟩ := hc.1 E he
    rcases mem_union.mp hf with h|h
    · exact ⟨F,mem_union_left _ h,hu⟩
    · obtain ⟨D,hd,hh⟩ := hG.1 F h
      exact ⟨D,mem_union_right _ hd,hh.trans hu⟩
  · intro E he
    rcases mem_union.mp he with h|h
    · exact hc.2 E (mem_union_left _ h)
    · obtain ⟨hn,F,hf,hE⟩ := hG.2 E h
      obtain ⟨U,hu,hF⟩ := (hc.2 F (mem_union_right _ hf)).2
      exact ⟨hn,U,hu,hE.trans hF⟩

end
end Flagship.Containers.Routing
