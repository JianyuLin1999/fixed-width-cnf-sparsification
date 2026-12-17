import ReuseLower

/-!
# A tree on the leaves of each occurrence
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem collect {Z : R → Finset V} {A : R → Finset V → Prop} {B : Finset R}
    (hB : B.Nonempty) (h : ∀ i, ReadTree (A i) (Z i) k)
    (hd : ∀ u v, u ≠ v → Disjoint (Z u) (Z v)) :
    ReadTree (fun X => ∀ i ∈ B, A i X) (B.biUnion Z) k ∧
    ReadTree (fun X => ∃ i ∈ B, A i X) (B.biUnion Z) (B.card*k) := by
  induction hB using Finset.Nonempty.cons_induction with
  | singleton v => simp [h v]
  | cons v B hv _ ih =>
    have he : Disjoint (Z v) (B.biUnion Z) :=
      (disjoint_biUnion_right _ _ _).mpr (fun i hi => hd v i (fun hh => hv (hh.symm ▸ hi)))
    rw [cons_eq_insert,biUnion_insert,card_insert_of_notMem hv,add_mul,one_mul,add_comm]
    constructor
    · simpa using ReadTree.both (h v) ih.1 he
    simpa using ReadTree.any (h v) ih.2 he

abbrev Occ (R : Type*) (k m d : ℕ) := Site R k m × Fin (d+1)

def row (m : ℕ) (u : R) (c : Fin (d+1)) (i : Fin k) : Finset (Occ R k m d) :=
  univ.image (fun j => (((u,i),j),c))

def leaves (k m : ℕ) (u : R) (c : Fin (d+1)) :=
  univ.biUnion (row (k:=k) m u c)

def dark (u : R) (c : Fin (d+1)) (X : Finset (Occ R k m d)) :=
  ∃ i : Fin k, ∀ j : Fin m, (((u,i),j),c) ∉ X

theorem leaf_iff {a : Occ R k m d} {x : R} {c : Fin (d+1)} :
    a ∈ leaves k m x c ↔ a.1.1.1 = x ∧ a.2 = c := by
  rcases a with ⟨⟨⟨y,i⟩,j⟩,e⟩
  simp [leaves,row,eq_comm]

theorem separate {x y : R} {c e : Fin (d+1)} (hi : (x,c) ≠ (y,e)) (k m : ℕ) :
    Disjoint (leaves k m x c) (leaves k m y e) := by
  refine disjoint_left.mpr ?_
  intro a ha he
  obtain ⟨h₁,h₂⟩ := leaf_iff.mp ha
  obtain ⟨h₃,h₄⟩ := leaf_iff.mp he
  exact hi (Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄))

theorem rows (x : R) (c : Fin (d+1)) (hk : 0 < k) (hm : 0 < m) :
    ReadTree (dark x c) (leaves k m x c) k := by
  have hh : ∀ i : Fin k, ReadTree (fun X : Finset (Occ R k m d) =>
      ∀ j : Fin m, (((x,i),j),c) ∉ X) (row m x c i) 1 := by
    intro i
    have he : (row m x c i).Nonempty := ⟨(((x,i),⟨0,hm⟩),c),mem_image_of_mem _ (mem_univ _)⟩
    simpa [row] using all_missing he
  have hd : ∀ i j : Fin k, i ≠ j → Disjoint (row m x c i) (row m x c j) := by
    intro i j hi
    refine disjoint_left.mpr ?_
    intro a ha he
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,he⟩ := mem_image.mp he
    simp at he
    exact hi he.1.symm
  have hu := (collect (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,mem_univ _⟩) hh hd).2
  simpa [leaves,show dark (k:=k) (m:=m) x c = (fun X => ∃ i, ∀ j, (((x,i),j),c) ∉ X) from rfl] using hu

end
end Flagship.Containers.Routing.Reused.Hierarchy
