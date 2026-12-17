import GuardTrade

/-!
# Leaving an arbitrary subset of terminal clauses in their original form
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


def mixed (H A B : Finset (Finset V)) (f : Finset V → V) :=
  ((H \ B).image (extend f false) ∪ (A \ B).image (extend f true)) ∪ inputs B

omit [Fintype V] in
theorem copied_fails : fails (copyClause id E) Z ↔ E ⊆ Z := by
  constructor
  · intro h v hv
    simpa [bits] using h (id v,true) (mem_image_of_mem (fun v => (id v,true)) hv)
  intro h m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  simp [bits,h hv]

theorem mixed_models (ha : Anchored H A f) (hb : B ⊆ A) :
    models (mixed H A B f) = independent H := by
  ext Z
  rw [mem_independent]
  constructor
  · intro h
    have h₀ (E : Finset V) (he : E ∈ B) : ¬ E ⊆ Z :=
      fun hh => avoids h (mem_union_right _ (mem_image_of_mem (copyClause id) he)) (copied_fails.mpr hh)
    have h₁ (E : Finset V) (he : E ∈ H) (hh : E ⊆ Z) : f E ∈ Z := by
      by_contra hn
      exact avoids h (mem_union_left _ (mem_union_left _ (mem_image_of_mem (extend f false)
        (mem_sdiff.mpr ⟨he,fun hh' => h₀ E hh' hh⟩)))) (extend_fails.mpr ⟨hh,by simp [bits,hn]⟩)
    apply ha.2.2 Z h₁
    intro E he hh
    exact avoids h (mem_union_left _ (mem_union_right _ (mem_image_of_mem (extend f true)
      (mem_sdiff.mpr ⟨he,fun hh' => h₀ E hh' hh⟩))))
        (extend_fails.mpr ⟨hh,by simp [bits,h₁ E (ha.1 he) hh]⟩)
  intro hz
  by_contra hn
  obtain ⟨C,hC,hf⟩ := has_failure.mp hn
  rcases mem_union.mp hC with hh | hh
  · rcases mem_union.mp hh with h | h <;> obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    · exact hz E (mem_sdiff.mp hE).1 (extend_fails.mp hf).1
    exact hz E (ha.1 (mem_sdiff.mp hE).1) (extend_fails.mp hf).1
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hh
  exact hz E (ha.1 (hb hE)) (copied_fails.mp hf)

omit [Fintype V] in
theorem mixed_size (hu : ∀ E ∈ H, E.card = k) (ha : Anchored H A f) (hb : B ⊆ A) :
    (mixed H A B f).card ≤ H.card + (A.card-B.card) ∧
    Width (mixed H A B f) (k+1) ∧ ((mixed H A B f) ∩ inputs H).card ≤ B.card := by
  let R := (H \ B).image (extend f false) ∪ (A \ B).image (extend f true)
  have hh : ∀ C ∈ R, C.card = k+1 := by
    intro C hc
    have he (E : Finset V) (h : E ∈ H) (b : Bool) : (extend f b E).card = k+1 := by
      rw [extend_card (ha.2.1 E h),hu E h]
    rcases mem_union.mp hc with h | h <;> obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    · exact he E (mem_sdiff.mp hE).1 _
    exact he E (ha.1 (mem_sdiff.mp hE).1) _
  have h₀ (C : Clause V) (hc : C ∈ inputs H) : C.card = k := by
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hc
    rw [copy_size Function.injective_id,hu E hE]
  refine ⟨?_,?_,?_⟩
  · refine (card_union_le R _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le).trans ?_)
    rw [card_sdiff_of_subset hb,add_right_comm,card_sdiff_add_card_eq_card (hb.trans ha.1)]
  · intro C hc
    rcases mem_union.mp hc with h | h
    · exact (hh C h).le
    exact (h₀ C (image_mono _ (hb.trans ha.1) h)).le.trans (Nat.le_succ _)
  refine (card_le_card (t:=inputs B) ?_).trans card_image_le
  intro C hc
  obtain ⟨h,h'⟩ := mem_inter.mp hc
  exact (mem_union.mp h).resolve_left (fun he => by have h₁ := hh C he; have h₂ := h₀ C h'; omega)

end
end Robust.Guards
