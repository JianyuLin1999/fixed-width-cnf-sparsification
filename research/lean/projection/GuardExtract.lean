import GuardSyntax

/-!
# Only one compulsory implication per edge and a set of terminal edges
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


theorem extract [Nonempty V] (hu : ∀ E ∈ H, E.card = k) (h : Exact H F) :
    ∃ A f, Anchored H A f ∧ H.card + A.card ≤ F.card := by
  choose! G hG h₀ v hv h₁ using fun E (he : E ∈ H) => clause_for hu h he
  let R := H.image G
  have hr : R ⊆ F := image_subset_iff.mpr hG
  have he : R.card = H.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    rw [← h₀ a ha,hab,h₀ b hb]
  choose! g hg hg' using fun (C : Clause V) (hC : C ∈ F) (hf : ∃ Z, fails C Z) =>
    covers_edge h.1 hC (Classical.choose_spec hf)
  let A := ((F \ R).image g) ∩ H
  refine ⟨A,v,⟨inter_subset_right,hv,?_⟩,?_⟩
  · intro Z hz ha E hE hZ
    have hn : Z ∉ models F := fun hm => mem_independent.mp (h.1 ▸ hm) E hE hZ
    obtain ⟨C,hC,hf⟩ := has_failure.mp hn
    by_cases hm : C ∈ R
    · obtain ⟨U,hU,rfl⟩ := mem_image.mp hm
      have hs : U ⊆ Z := (h₀ U hU) ▸ supported hf
      exact hf (v U,false) (h₁ U hU) (by simp [bits,hz U hU hs])
    · exact ha (g C) (mem_inter.mpr ⟨mem_image_of_mem _ (mem_sdiff.mpr ⟨hC,hm⟩),
        hg C hC ⟨Z,hf⟩⟩) ((hg' C hC ⟨Z,hf⟩).trans (supported hf))
  · have hh : A.card ≤ (F \ R).card := (card_le_card inter_subset_left).trans card_image_le
    have h₃ := card_sdiff_add_card_eq_card hr
    omega

end
end Robust.Guards
