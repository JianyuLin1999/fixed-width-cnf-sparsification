import CellsMeet

/-!
# Removing one label for each local test of size one or two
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


def localTests (f : Row B V) (C : Graph V) := C.filter (· ⊆ site f)
def smallTests (f : Row B V) (C : Graph V) := (localTests f C).filter fun S => S.card ≤ 2
def longTests (f : Row B V) (C : Graph V) (k : ℕ) :=
  (localTests f C).filter fun S => 2 < S.card ∧ S.card ≤ 2*k

omit [DecidableEq B] in
theorem touches (hc : ∀ S ∈ C, S.Nonempty) (h : S ∈ smallTests f C) :
    ∃ x : B, ∃ v ∈ S, v ∈ f x := by
  obtain ⟨hs,hs'⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨v,hv⟩ := hc _ hs
  obtain ⟨x,_,h⟩ := mem_biUnion.mp (hs' hv)
  exact ⟨x,v,hv,h⟩

theorem retained [Nonempty B] (hf : Blocks f) (hc : ∀ S ∈ C, S.Nonempty) :
    ∃ T : Finset B, Fintype.card B ≤ T.card + (smallTests f C).card ∧
      ∀ G ⊆ T, ∀ S ∈ C, S ⊆ lift f G → 2 < S.card := by
  choose! g h using (fun S (h : S ∈ smallTests f C) => touches hc h)
  let D := (smallTests f C).image g
  refine ⟨univ \ D,?_,?_⟩
  · have ht := card_sdiff_add_card_eq_card (subset_univ D)
    rw [card_univ] at ht
    have hd : D.card ≤ (smallTests f C).card := card_image_le
    omega
  intro G hG S hs hsub
  by_contra! hle
  have hm : S ∈ smallTests f C := mem_filter.mpr ⟨mem_filter.mpr
    ⟨hs,hsub.trans (lift_mono _ (subset_univ _))⟩,hle⟩
  obtain ⟨v,hv,hv'⟩ := h S hm
  have ht := lift_label hf hv' (hsub hv)
  exact (mem_sdiff.mp (hG ht)).2 (mem_image.mpr ⟨S,hm,rfl⟩)

omit [Fintype B] in
theorem separate (hf : Blocks f) (hH : LinearEdges H) (hg : G ∈ H) (hd : D ∈ H)
    (hs : 2 < S.card) (hg' : S ⊆ lift f G) (hd' : S ⊆ lift f D) : G = D := by
  by_contra hn
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,hx,hv'⟩ := mem_biUnion.mp (hg' hv)
  have hh := sub_pair hf hH hg hd hn hx (lift_label hf hv' (hd' hv))
  exact hs.not_ge ((card_le_card ((subset_inter hg' hd').trans hh)).trans (hf.1 x).le)

theorem many_long (hf : Blocks f) (hH : rich H k l univ)
    (hc : ∀ G ∈ H, ∃ S ∈ C, S ⊆ lift f G)
    (ht : Fintype.card B ≤ 2*T.card)
    (hs : ∀ G ⊆ T, ∀ S ∈ C, S ⊆ lift f G → 2 < S.card) :
    l*Fintype.card B ≤ (longTests f C k).card := by
  choose! g hm hu using hc
  have hh := hH.2 T (subset_univ _) (by rwa [card_univ])
  rw [card_univ] at hh
  apply hh.trans
  apply card_le_card_of_injOn g
  · intro G hG
    obtain ⟨hg,hg'⟩ := mem_filter.mp hG
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm _ hg,(hu _ hg).trans
      (lift_mono f (subset_univ _))⟩,hs _ hg' _ (hm _ hg) (hu _ hg),?_⟩
    exact (card_le_card (hu _ hg)).trans_eq (by rw [lift_card hf,(hH.1.2 G hg).2])
  · intro G hG D hD he
    obtain ⟨hg,hg'⟩ := mem_filter.mp hG
    have hd := (mem_filter.mp hD).1
    exact separate hf hH.1.1 hg hd (hs _ hg' _ (hm _ hg) (hu _ hg))
      (hu _ hg) (he.symm ▸ hu _ hd)

end
end Flagship.Containers.Routing.Cross.Dense.Cells
