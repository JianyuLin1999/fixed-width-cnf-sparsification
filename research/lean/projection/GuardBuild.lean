import GuardExtract

/-!
# Exact normal form at width one above the input
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


def extend (f : Finset V → V) (b : Bool) (E : Finset V) :=
  insert (f E,b) (copyClause id E)

omit [Fintype V] in
theorem extend_fails {b : Bool} :
    fails (extend f b E) Z ↔ E ⊆ Z ∧ bits Z (f E) ≠ b := by
  rw [fails,extend,forall_mem_insert]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨?_,h⟩
    intro v hv
    simpa [bits] using hh (id v,true) (mem_image_of_mem (fun v => (id v,true)) hv)
  · rintro ⟨h,hh⟩
    refine ⟨hh,?_⟩
    intro m hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    simp [bits,h hv]

omit [Fintype V] in
theorem extend_card (hv : f E ∉ E) (b : Bool) :
    (extend f b E).card = E.card+1 := by
  rw [extend,card_insert_of_notMem,copy_size Function.injective_id]
  simp [copyClause,hv]

def code (H A : Finset (Finset V)) (f : Finset V → V) :=
  H.image (extend f false) ∪ A.image (extend f true)

theorem decode_code (ha : Anchored H A f) : models (code H A f) = independent H := by
  ext Z
  rw [mem_independent]
  constructor
  · intro hz
    apply ha.2.2 Z
    · intro E hE he
      by_contra hv
      exact avoids hz (mem_union_left _ (mem_image_of_mem (extend f false) hE))
        (extend_fails.mpr ⟨he,by simp [bits,hv]⟩)
    · intro E hE he
      by_cases hv : f E ∈ Z
      · exact avoids hz (mem_union_right _ (mem_image_of_mem (extend f true) hE))
          (extend_fails.mpr ⟨he,by simp [bits,hv]⟩)
      exact avoids hz (mem_union_left _ (mem_image_of_mem (extend f false) (ha.1 hE)))
        (extend_fails.mpr ⟨he,by simp [bits,hv]⟩)
  · intro hz
    by_contra hn
    obtain ⟨C,hC,hf⟩ := has_failure.mp hn
    rcases mem_union.mp hC with h | h <;> obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    · exact hz E hE (extend_fails.mp hf).1
    exact hz E (ha.1 hE) (extend_fails.mp hf).1

theorem build (hu : ∀ E ∈ H, E.card = k) (ha : Anchored H A f) :
    ∃ F, Exact H F ∧ (∀ C ∈ F, C.card = k+1) ∧ F.card ≤ H.card+A.card := by
  have he (E : Finset V) (he : E ∈ H) (b : Bool) : (extend f b E).card = k+1 :=
    (extend_card (ha.2.1 E he) b).trans (by rw [hu E he])
  have hf : ∀ C ∈ code H A f, C.card = k+1 := by
    intro C hc
    rcases mem_union.mp hc with h | h <;> obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    · exact he E hE _
    exact he E (ha.1 hE) _
  refine ⟨_,⟨decode_code ha,disjoint_left.mpr ?_⟩,hf,
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)⟩
  intro C hC h
  obtain ⟨E,hE,rfl⟩ := mem_image.mp h
  have hc := hf _ hC
  rw [copy_size Function.injective_id,hu E hE] at hc
  omega

theorem normal_form [Nonempty V] (hu : ∀ E ∈ H, E.card = k) (p : ℕ) :
    (∃ F, Exact H F ∧ F.card ≤ p) ↔
      ∃ A f, Anchored H A f ∧ H.card + A.card ≤ p := by
  constructor
  · rintro ⟨F,hF,hp⟩
    obtain ⟨A,f,ha,h⟩ := extract hu hF
    exact ⟨A,f,ha,h.trans hp⟩
  rintro ⟨A,f,ha,hp⟩
  obtain ⟨F,hF,_,h⟩ := build hu ha
  exact ⟨F,hF,h.trans hp⟩

end
end Robust.Guards
