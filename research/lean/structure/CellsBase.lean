import DensePack

/-!
# Rows of disjoint two-point sets
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r t n d : ℕ} {q p a b : ℝ}


abbrev Row (B V : Type) := B → Finset V
variable {f : Row B V}

def Blocks (f : Row B V) := (∀ x, (f x).card = 2) ∧
  ∀ x y : B, x ≠ y → Disjoint (f x) (f y)

def site (f : Row B V) := univ.biUnion f
def lift (f : Row B V) (G : Finset B) := G.biUnion f
def group (f : Row B V) (H : Graph B) := H.image (lift f)

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem same_label (hf : Blocks f) (h : v ∈ f x) (h' : v ∈ f y) : x = y := by
  by_contra hn
  exact disjoint_left.mp (hf.2 x y hn) h h'

omit [Fintype B] [DecidableEq B] in
theorem lift_card (hf : Blocks f) (G : Finset B) : (lift f G).card = 2 * G.card := by
  rw [lift,card_biUnion]
  · simp [hf.1,mul_comm]
  · exact fun _ _ _ _ h => hf.2 _ _ h

omit [DecidableEq B] in
theorem site_card (hf : Blocks f) : (site f).card = 2*Fintype.card B :=
  (lift_card hf univ).trans (by rw [card_univ])

omit [Fintype B] [DecidableEq B] in
theorem lift_mono (f : Row B V) (hs : G ⊆ T) : lift f G ⊆ lift f T := by
  intro v hv
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨x,hs hx,h⟩

omit [DecidableEq B] in
theorem inside (he : E ∈ group f H) : E ⊆ site f := by
  obtain ⟨G,_,rfl⟩ := mem_image.mp he
  exact lift_mono _ (subset_univ _)

omit [Fintype B] [DecidableEq B] in
theorem block_in (f : Row B V) (hx : x ∈ G) : f x ⊆ lift f G :=
  fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩

omit [Fintype B] [DecidableEq B] in
theorem lift_label (hf : Blocks f) (hv : v ∈ f x) (ht : v ∈ lift f G) : x ∈ G := by
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp ht
  exact same_label hf hv h ▸ hy

omit [Fintype B] [DecidableEq B] in
theorem inject (hf : Blocks f) : Injective (lift f) := by
  intro G T h
  ext x
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (f x).card by rw [hf.1]; decide)
  exact ⟨fun hx => lift_label hf hv (h ▸ block_in f hx hv),
    fun hx => lift_label hf hv (h.symm ▸ block_in f hx hv)⟩

omit [Fintype B] in
theorem sub_pair (hf : Blocks f) (hH : LinearEdges H) (hg : G ∈ H) (hd : D ∈ H)
    (hne : G ≠ D) (hx : x ∈ G) (hx' : x ∈ D) :
    lift f G ∩ lift f D ⊆ f x := by
  intro w hw
  obtain ⟨y,hy,hw'⟩ := mem_biUnion.mp (mem_inter.mp hw).1
  have hy' := lift_label hf hw' (mem_inter.mp hw).2
  have he := card_le_one.mp (hH _ hg _ hd hne) y (mem_inter.mpr ⟨hy,hy'⟩) x
    (mem_inter.mpr ⟨hx,hx'⟩)
  exact he ▸ hw'

end
end Flagship.Containers.Routing.Cross.Dense.Cells
