import ClockRank

/-!
# Copies with a shared set of vertices
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def tag (A : Finset V) (j : ℕ) : V ↪ V × ℕ :=
  ⟨fun v => (v,if v ∈ A then j else 0),fun _ _ h => congrArg Prod.fst h⟩

def band (j : ℕ) : V ↪ V × ℕ :=
  ⟨fun v => (v,j),fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem fst_tag (A : Finset V) (j : ℕ) (i : V) : (tag A j i).1 = i := rfl
theorem tag_val (A : Finset V) (j : ℕ) (i : V) :
    tag A j i = (i,if i ∈ A then j else 0) := rfl

omit [DecidableEq V] in
theorem band_val (j : ℕ) (i : V) : band j i = (i,j) := rfl

omit [DecidableEq V] in
@[simp] theorem fst_band (j : ℕ) (i : V) : (band j i).1 = i := rfl

def page (A : Finset V) (m : ℕ) := A ×ˢ range m
def book (A B : Finset V) (m : ℕ) := B.image (band 0) ∪ page A m
def pile (A : Finset V) (m : ℕ) (H : Graph V) :=
  (range m).biUnion fun j => H.image (fun E => E.image (tag A j))

theorem in_pile {D : Finset (V × ℕ)} :
    D ∈ pile A m H ↔ ∃ j < m, ∃ E ∈ H, E.image (tag A j) = D := by
  simp [pile]

theorem page_succ (A : Finset V) (m : ℕ) :
    page A (m+1) = A.image (band m) ∪ page A m := by
  ext ⟨i,j⟩
  simp [page,band_val,←and_assoc]
  grind

theorem band_page (A : Finset V) (m : ℕ) :
    Disjoint (A.image (band m)) (page A m) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨v,_,rfl⟩ := mem_image.mp ha
  exact (lt_irrefl m) (mem_range.mp (mem_product.mp hb).2)

theorem spine_page (hd : Disjoint B A) (m : ℕ) :
    Disjoint (B.image (band 0)) (page A m) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact disjoint_left.mp hd hv (mem_product.mp hb).1

theorem pile_rank (hr : ranked H (A ∪ B) r) (m : ℕ) :
    ranked (pile A m H) (book A B m) r := by
  intro D hD
  obtain ⟨j,hj,E,hE,rfl⟩ := in_pile.mp hD
  obtain ⟨hne,hs,hc⟩ := hr E hE
  refine ⟨hne.image _,?_,card_image_le.trans hc⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  by_cases ha : i ∈ A
  · exact mem_union_right _ (show tag A j i ∈ page A m by simp [tag_val,page,ha,hj])
  exact mem_union_left _ (mem_image.mpr ⟨i,(mem_union.mp (hs hi)).resolve_left ha,
    by simp [tag_val,band_val,ha]⟩)

def split (A : Finset V) (p y : ℝ) (v : V) := if v ∈ A then p else y

def rate (A : Finset V) (p y : ℝ) (z : V × ℕ) := split A p y z.1

end
end Flagship.Containers.Routing.Fibers
