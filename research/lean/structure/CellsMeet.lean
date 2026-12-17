import CellsBase

/-!
# Pairwise intersection bound for distinct rows and the induced partner graph
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r t n d : ℕ} {q p a b : ℝ}

variable {f : Row B V} {R : J → Row B V}


def Network (R : J → Row B V) (m : ℕ) : Prop :=
  (∀ i, Blocks (R i)) ∧
  (∀ i j, i ≠ j → (site (R i) ∩ site (R j)).card ≤ 1) ∧
  ∀ v : V, (univ.filter fun i => v ∈ site (R i)).card = m

def allRows (R : J → Row B V) (H : Graph B) := univ.biUnion (fun i => group (R i) H)

omit [Fintype B] [DecidableEq B] [DecidableEq J] in
theorem all_mem : E ∈ allRows R H ↔ ∃ i, E ∈ group (R i) H := by
  simp [allRows]

omit [Fintype B] [DecidableEq B] in
theorem row_no_one (hf : Blocks f) (H : Graph B) : NoOne (group f H) := by
  intro E he F ht hn
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
  obtain ⟨G,_,rfl⟩ := mem_image.mp he
  obtain ⟨D,_,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,hh⟩ := mem_biUnion.mp hx
  have hd := lift_label hf hh hx'
  have hc := card_le_card (subset_inter (block_in f hy) (block_in f hd))
  rw [hf.1] at hc
  exact hc

omit [DecidableEq B] in
theorem one_site (hn : Network R m) (hi : E ⊆ site (R i)) (hj : E ⊆ site (R j))
    (hc : 1 < E.card) : i = j := by
  by_contra he
  exact hc.not_ge ((card_le_card (subset_inter hi hj)).trans (hn.2.1 i j he))

theorem partners (hn : Network R m) (hH : LinearEdges H) : Paired (allRows R H) := by
  intro E he v hv
  obtain ⟨i,hi⟩ := all_mem.mp he
  have hei := inside hi
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,hv'⟩ := mem_biUnion.mp hv
  refine ⟨R i x,hv',((hn.1 i).1 x).le,?_⟩
  intro F hf hne hvf
  obtain ⟨j,hj⟩ := all_mem.mp hf
  by_cases hc : 1 < (lift (R i) G ∩ F).card
  · have heq := one_site hn (inter_subset_left.trans hei) (inter_subset_right.trans (inside hj)) hc
    subst j
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hj
    exact sub_pair (hn.1 i) hH hg hd (fun he => hne (congrArg _ he)) hx
      (lift_label (hn.1 i) hv' hvf)
  · intro w hw
    rw [card_le_one.mp (not_lt.mp hc) w hw v (mem_inter.mpr ⟨hv,hvf⟩)]
    exact hv'

omit [DecidableEq B] [DecidableEq J] in
theorem size_all (hn : Network R m) (hH : ∀ G ∈ H, G.card = k) (he : E ∈ allRows R H) :
    E.card = 2*k := by
  obtain ⟨i,hi⟩ := all_mem.mp he
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hi
  rw [lift_card (hn.1 i),hH G hg]

end
end Flagship.Containers.Routing.Cross.Dense.Cells
