import BoxCompiler

/-!
# One implication for each incidence suffices for ordinary binary projection
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]


def guards (B : Book X) : CNF (X ⊕ B) :=
  B.attach.biUnion fun S => S.val.image fun i => {(.inr S,false),(.inl i,true)}

def topLayer (B : Book X) (D : System X) : CNF (X ⊕ B) :=
  D.image fun T => (B.attach.filter fun S => S.val ∈ T).image fun S => (.inr S,true)

omit [Fintype X] in
theorem guards_ok (B : Book X) (x : Assignment X) (w : Assignment B) :
    Sat (guards B) (Sum.elim x w) ↔ ∀ S : B, w S = true → validSide S.val x := by
  constructor
  · intro h S hs i hi
    obtain ⟨l,hl,he⟩ := h _ (mem_biUnion.mpr ⟨S,mem_attach _ _,mem_image_of_mem _ hi⟩)
    rcases mem_insert.mp hl with rfl|h'
    · change w S = false at he
      simp [hs] at he
    obtain rfl := mem_singleton.mp h'
    exact he
  intro h C hc
  obtain ⟨S,_,hc⟩ := mem_biUnion.mp hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  cases hw : w S
  · exact ⟨_,mem_insert_self _ _,hw⟩
  exact ⟨_,mem_insert_of_mem (mem_singleton_self _),h S hw i hi⟩

omit [Fintype X] in
theorem top_ok (B : Book X) (D : System X) (x : Assignment X) (w : Assignment B) :
    Sat (topLayer B D) (Sum.elim x w) ↔ ∀ T ∈ D, ∃ S : B, S.val ∈ T ∧ w S = true := by
  simp [Sat,topLayer]

omit [Fintype X] in
theorem binary_ok {B : Book X} {D : System X} (hb : Based D B k) (x : Assignment X) :
    x ∈ Proj (guards B ∪ topLayer B D) ↔ passesAll D x := by
  have ht : ∀ w : Assignment B, Sat (guards B ∪ topLayer B D) (Sum.elim x w) ↔
      Sat (guards B) (Sum.elim x w) ∧ Sat (topLayer B D) (Sum.elim x w) := by
    intro w
    simp only [Sat,mem_union,or_imp,forall_and]
  change (∃ w, Sat _ (Sum.elim x w)) ↔ _
  simp only [ht,guards_ok,top_ok]
  constructor
  · rintro ⟨w,hw,h⟩ T hT
    obtain ⟨S,hS,he⟩ := h T hT
    exact ⟨S.val,hS,hw S he⟩
  intro h
  refine ⟨fun S => decide (validSide S.val x),fun S he => of_decide_eq_true he,?_⟩
  intro T hT
  obtain ⟨S,hS,he⟩ := h T hT
  exact ⟨⟨S,(hb T hT).1 hS⟩,hS,decide_eq_true he⟩

omit [Fintype X] in
theorem binary_size {B : Book X} (hs : thinBook B m) :
    (guards B).card ≤ B.card*m := by
  unfold guards
  apply card_biUnion_le.trans
  trans ∑ _ ∈ B.attach, m
  · exact sum_le_sum fun S _ => card_image_le.trans (hs S.val S.property)
  simp

omit [Fintype X] in
theorem binary_width {B : Book X} {D : System X} (hb : Based D B k) (hk : 2 ≤ k) :
    Width (guards B ∪ topLayer B D) k := by
  intro C hc
  rcases mem_union.mp hc with h|h
  · obtain ⟨S,_,h'⟩ := mem_biUnion.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    simpa
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  apply card_image_le.trans
  have he : (B.attach.filter fun S => S.val ∈ T).image Subtype.val ⊆ T := by
    intro _ h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hS).2
  have h' := card_le_card he
  rw [card_image_of_injective _ Subtype.val_injective] at h'
  exact h'.trans (hb _ hT).2

omit [Fintype X] in
theorem compile_two {B : Book X} {D : System X} {F : CNF X}
    (hb : Based D B 2) (hs : thinBook B m) (hm : 1 ≤ m) (he : ∀ x, passesAll D x ↔ Sat F x) :
    Realizes F 2 (B.card*m) (D.card + 4*(B.card*m)) := by
  refine ⟨B,inferInstance,guards B ∪ topLayer B D,?_,?_,binary_width hb le_rfl,?_,by omega⟩
  · simpa using Nat.mul_le_mul_left B.card hm
  · apply (card_union_le _ _).trans
    have h₁ := binary_size hs
    have h₂ : (topLayer B D).card ≤ D.card := card_image_le
    omega
  exact Set.ext fun x => (binary_ok hb x).trans (he x)

theorem compile_all {B : Book X} {D : System X} {F : CNF X}
    (hb : Based D B k) (hs : thinBook B m) (hm : 1 ≤ m) (hw : 2 ≤ k)
    (he : ∀ x, passesAll D x ↔ Sat F x) :
    Realizes F k (B.card*m) (D.card+4*(B.card*m)) := by
  rcases hw.eq_or_lt with h|h
  · subst k;exact compile_two hb hs hm he
  exact compile_unique hb hs h he

end
end Typical.Boxes
