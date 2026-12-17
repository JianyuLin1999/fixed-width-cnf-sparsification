import LongOrCopied

/-!
# The actual positive input and literal retention under an error budget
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

open Flagship.Projected Typical Filter
variable {Y A : Type} {β δ ε : ℝ} {t m : ℕ}


def original (k t w : ℕ) := replica k (board k t w) id

theorem original_size (k t w : ℕ) : (original k t w).card = cost k t w :=
  replica_size Function.injective_id _

theorem original_models (hk : 2 ≤ k) (t w : ℕ) : models (original k t w) = board k t w :=
  replica_models (board_uniform hk)

def intersection (F G : CNF V) := F ∩ G

theorem replica_width [Fintype V] (k : ℕ) (Z : Finset (Finset V)) :
    ∀ C ∈ replica k Z id, C.card = k ∧ ∀ m ∈ C, m.2 = true := by
  intro C hc
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hc
  refine ⟨(copy_size Function.injective_id U).trans (mem_forbidden.mp hu).1,?_⟩
  intro m hm
  obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  rfl

theorem original_width (k t w : ℕ) :
    ∀ C ∈ original k t w, C.card = k ∧ ∀ m ∈ C, m.2 = true := replica_width _ _

theorem retention (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    (J : Finset Y) (F : Y → CNF (Board k t w)) (hf : ∀ i ∈ J, Width (F i) k)
    (hδ : 0 ≤ δ) (h : ready k t w β J.card δ)
    (hh : (distance (J.biUnion fun i => models (F i)) (models (original k t w)):ℝ) ≤
      δ*(models (original k t w)).card) :
    ∃ i ∈ J, (1-2*β)*(original k t w).card < ((intersection (F i) (original k t w)).card:ℝ) := by
  rw [original_models hk] at hh
  obtain ⟨i,hi,he⟩ := copied_or_long hk hw hb hb' hgap he J F hδ h hh
  rw [exact_alt (hf i hi)] at he
  exact ⟨i,hi,by rw [original_size]; exact he⟩

theorem projected_retention (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    {B : Y → Type} [∀ i, Fintype (B i)] (J : Finset Y) (F : (i : Y) → CNF (Board k t w ⊕ B i))
    (hf : ∀ i ∈ J, Width (F i) k)
    (hδ : 0 ≤ δ) (h : ready k t w β (witnesses J B) δ)
    (hh : (distance (J.biUnion fun i => project (F i)) (models (original k t w)):ℝ) ≤
      δ*(models (original k t w)).card) :
    ∃ i ∈ J, (1-2*β)*(original k t w).card <
      ((intersection (F i) (replica k (board k t w) Sum.inl)).card:ℝ) := by
  rw [original_models hk] at hh
  obtain ⟨i,hi,he⟩ := projected_copies hk hw hb hb' hgap he J F hδ h hh
  rw [exact_alt (hf i hi)] at he
  exact ⟨i,hi,by rw [original_size]; exact he⟩

end
end Robust.Explicit
