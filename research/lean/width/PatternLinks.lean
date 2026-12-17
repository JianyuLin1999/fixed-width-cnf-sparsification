import PatternLibrary

/-!
# Compiling a family of rectangular groups of clauses

A pair (S,C) stands for the clauses l ∨ C with l in S. One signed
column clause suffices once the common conjunction for S is present.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} {k : ℕ}

abbrev Links (X : Type) := Finset (Clause X × Clause X)

def models (x : Assignment X) (L : Links X) :=
  ∀ p ∈ L, (∀ l ∈ p.1, x l.1 = l.2) ∨ holds x p.2

structure Ledger (G : Library X) (k : ℕ) (F : CNF X) (L : Links X) : Prop where
  named : ∀ p ∈ L, p.1 ∈ G.words
  narrow : ∀ p ∈ L, p.2.card+1 ≤ k
  exact : ∀ x, Sat F x ↔ models x L

namespace Library
variable (G : Library X)

def link (p : Clause X × Clause X) : Clause G.Realized :=
  if h : p.1 ∈ G.words then insert (pos (⟨p.1,h⟩ : G.Key)) (p.2.image left) else ∅

def output (k : ℕ) (L : Links X) : CNF G.Realized :=
  G.setup k ∪ L.image G.link

theorem link_spec (x : Assignment X) (y : Assignment G.Key)
    (p : Clause X × Clause X) (h : p.1 ∈ G.words) :
    holds (Sum.elim x y) (G.link p) ↔ y ⟨p.1,h⟩ = true ∨ holds x p.2 := by
  rw [link,dif_pos h,holds,exists_mem_insert]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l,hl,h'⟩
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
    exact ⟨r,hr,h'⟩
  rintro ⟨r,hr,h'⟩
  exact ⟨left r,mem_image_of_mem _ hr,h'⟩

theorem output_spec (k : ℕ) (L : Links X) (x : Assignment X) (y : Assignment G.Key) :
    Sat (G.output k L) (Sum.elim x y) ↔
      Sat (G.setup k) (Sum.elim x y) ∧ ∀ p ∈ L, holds (Sum.elim x y) (G.link p) := by
  rw [output,sat_union]
  apply and_congr_right
  intro _
  constructor
  · exact fun h p hp => h _ (mem_image_of_mem _ hp)
  intro h C hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  exact h p hp

theorem output_count (k : ℕ) (L : Links X) :
    (G.output k L).card ≤ 3*G.words.card + L.card :=
  (card_union_le _ _).trans (Nat.add_le_add (G.count k) card_image_le)

theorem output_unique (hk : 3 ≤ k) (L : Links X) : Projected.Unique (G.output k L) := by
  intro x y z hy hz
  exact (G.determined hk ((G.output_spec _ _ _ _).mp hy).1).trans
    (G.determined hk ((G.output_spec _ _ _ _).mp hz).1).symm

end Library

variable {G : Library X} {L : Links X} {F : CNF X}

theorem Ledger.width (h : Ledger G k F L) (hk : 2 ≤ k) : Width (G.output k L) k := by
  apply width_union (G.width hk)
  intro C hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  rw [Library.link,dif_pos (h.named p hp)]
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans (h.narrow p hp))

theorem Ledger.projects (h : Ledger G k F L) :
    Proj (G.output k L) = {x | Sat F x} := by
  ext x
  change (∃ y, Sat (G.output k L) (Sum.elim x y)) ↔ Sat F x
  rw [h.exact]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hs,hp⟩ := (G.output_spec _ _ _ _).mp hy
    intro p hm
    have ht := (G.link_spec x y p (h.named p hm)).mp (hp p hm)
    exact ht.imp_left fun he => (G.eval_true _ _).mp ((G.reflects hs _).1 he)
  intro hm
  refine ⟨G.eval x,(G.output_spec _ _ _ _).mpr ⟨G.works k x,?_⟩⟩
  intro p hp
  apply (G.link_spec _ _ _ (h.named p hp)).mpr
  exact (hm p hp).imp_left fun ht => (G.eval_true _ _).mpr ht

end
end Flagship.Grouping
