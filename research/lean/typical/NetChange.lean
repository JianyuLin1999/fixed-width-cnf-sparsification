import WireRules

/-!
# Relabeling gates and collecting the input wires of a computation
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}


def reads (N : Net I G) [Fintype G] : Finset (Port I G) :=
  insert N.2 ((univ.image fun g => (N.1 g).2.1) ∪
    (univ.image fun g => (N.1 g).2.2))

theorem reads_card (N : Net I G) [Fintype G] :
    (reads N).card ≤ 2*Fintype.card G + 1 := by
  apply (card_insert_le _ _).trans
  rw [two_mul]
  gcongr
  apply (card_union_le _ _).trans
  simpa using Nat.add_le_add (card_image_le (s:=univ) (f:=fun g => (N.1 g).2.1))
    (card_image_le (s:=univ) (f:=fun g => (N.1 g).2.2))

def relocate (f : I → J) (e : G ≃ H) (N : Net I G) : Net J H :=
  let r := Sum.map (Sum.map (id:Bool → Bool) f) e
  (fun h => let t := N.1 (e.symm h)
            (t.1,r t.2.1,r t.2.2),r N.2)

theorem relocate_rule (N : Net I G) (f : I → J) (e : G ≃ H) (g : G) :
    (relocate f e N).1 (e g) =
      ((N.1 g).1, (Sum.map (Sum.map (id:Bool → Bool) f) e (N.1 g).2.1),
        (Sum.map (Sum.map (id:Bool → Bool) f) e (N.1 g).2.2)) := by simp [relocate]

def agrees (p : Port I G) (f : I → J) (x : I → Bool) (y : J → Bool) : Prop :=
  ∀ i, p = .inl (.inr i) → x i = y (f i)

theorem map_value {p : Port I G} {x : I → Bool} {y : J → Bool} {f : I → J}
    (e : G ≃ H) (a : H → Bool) (h : agrees p f x y) :
    port x (a ∘ e) p = port y a (Sum.map (Sum.map id f) e p) := by
  rcases p with (_|i)|_
  · rfl
  · exact h i rfl
  · rfl

theorem relocates [Fintype G] (N : Net I G) {f : I → J} (e : G ≃ H)
    (x : I → Bool) (y : J → Bool) (ha : ∀ p ∈ reads N, agrees p f x y)
    (b : H → Bool) :
    (Runs (relocate f e N) y b ↔ Runs N x (b ∘ e)) ∧
      port y b (relocate f e N).2 = port x (b ∘ e) N.2 := by
  have h (g : G) : step y b ((relocate f e N).1 (e g)) =
      step x (b ∘ e) (N.1 g) := by
    rw [relocate_rule,step,step,map_value e b (ha (N.1 g).2.1 (by
      exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ g))))),
      map_value e b (ha (N.1 g).2.2 (by
      exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ g)))))]
  refine ⟨⟨fun h' g => (h' (e g)).trans (h g),?_⟩,
    (map_value e b (ha N.2 (mem_insert_self _ _))).symm⟩
  intro h' u
  obtain ⟨g,rfl⟩ := e.surjective u
  exact (h' g).trans (h g).symm

end
end Typical.Circuit
