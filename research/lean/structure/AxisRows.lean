import AxisFiber

/-!
# Partition into rows with equal edge counts
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


def row (x : Board I B) (i : I) : Graph (Board I B) := univ.image (edge x i)

def rows (I B : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] :=
  (univ : Finset (Board I B)).biUnion fun x => (univ : Finset I).image (row x)

def family (I B : Type) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] :=
  (rows I B).biUnion id

theorem row_mem : A ∈ rows I B ↔ ∃ (x : Board I B) (i : I), row x i = A := by
  simp [rows]

theorem in_row : E ∈ row x i ↔ ∃ a, edge x i a = E := by simp [row]

theorem in_all : E ∈ family I B ↔ ∃ (x : Board I B) (i : I) (a : B), edge x i a = E := by
  simp [family,row_mem,in_row]

theorem edge_in (x : Board I B) (i : I) (a : B) : edge x i a ∈ family I B :=
  in_all.mpr ⟨x,i,a,rfl⟩

theorem uniform (he : E ∈ family I B) : E.card = 2*(Fintype.card B - 1) := by
  obtain ⟨x,i,a,rfl⟩ := in_all.mp he
  exact edge_card ..

variable (hk : 3 ≤ Fintype.card B)
include hk

theorem plenty (x : Board I B) (i : I) (a : B) : 2 < (edge x i a).card := by
  rw [edge_card]; omega

theorem distinguish (x : Board I B) (i : I) : Injective (edge x i) := by
  intro a b hab
  by_contra h
  have hc := overlap_card h x i
  rw [hab,inter_self] at hc
  exact (plenty hk x i b).ne' hc

theorem row_card (x : Board I B) (i : I) : (row x i).card = Fintype.card B := by
  rw [row,card_image_of_injective _ (distinguish hk ..),card_univ]

theorem recog (h : edge x i a = edge y j b) : i = j ∧ row x i = row y j := by
  have h0 := plenty hk x i a
  have he := shared_coord (show 1 < (edge x i a ∩ edge y j b).card by rw [←h,inter_self]; omega)
  subst j
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (edge x i a).card by omega)
  have h' : z ∈ edge y i b := h ▸ hz
  exact ⟨rfl,congrArg (fun f : B → Finset (Board I B) => univ.image f)
    (funext fun c => (center hz c).trans (center h' c).symm)⟩

theorem disjoint_rows : (↑(rows I B) : Set (Graph (Board I B))).PairwiseDisjoint id := by
  intro A ha D hd hn
  obtain ⟨x,i,rfl⟩ := row_mem.mp ha
  obtain ⟨y,j,rfl⟩ := row_mem.mp hd
  apply disjoint_left.mpr
  intro E he he'
  obtain ⟨a,rfl⟩ := in_row.mp he
  obtain ⟨b,hb⟩ := in_row.mp he'
  exact hn (recog hk hb.symm).2

end
end Flagship.Containers.Routing.Cross.Axis
