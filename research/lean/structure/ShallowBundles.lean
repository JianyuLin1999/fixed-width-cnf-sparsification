import ShallowBounds
import GridTheorem

/-!
# Rows with arbitrarily large cells
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


/-- All bundles have the same size, and distinct labels have disjoint bundles. -/
def Width (f : Row B V) (s : ℕ) :=
  (∀ x, (f x).card = s) ∧ ∀ x y, x ≠ y → Disjoint (f x) (f y)

def Layout (R : J → Row B V) (s m : ℕ) : Prop :=
  (∀ i, Width (R i) s) ∧
  (∀ i j, i ≠ j → (site (R i) ∩ site (R j)).card ≤ 1) ∧
  ∀ v : V, (univ.filter fun i => v ∈ site (R i)).card = m

omit [Fintype B] [DecidableEq B] in
theorem Width.size (hf : Width f s) (G : Finset B) : (lift f G).card = s*G.card := by
  rw [lift,card_biUnion]
  · simp [hf.1,mul_comm]
  exact fun _ _ _ _ h => hf.2 _ _ h

omit [DecidableEq B] in
theorem Width.count (hf : Width f s) : (site f).card = s*Fintype.card B :=
  (hf.size univ).trans (by rw [card_univ])

omit [Fintype B] [DecidableEq B] in
theorem Width.label (hf : Width f s) (hv : v ∈ f x) (ht : v ∈ lift f G) : x ∈ G := by
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp ht
  have he : x = y := by
    by_contra hn
    exact disjoint_left.mp (hf.2 _ _ hn) hv h
  exact he.symm ▸ hy

omit [Fintype B] in
theorem Width.meet (hf : Width f s) (hH : LinearEdges H)
    (hg : G ∈ H) (hd : D ∈ H) (hne : G ≠ D) (hx : x ∈ G) (hx' : x ∈ D) :
    lift f G ∩ lift f D = f x := by
  refine Subset.antisymm ?_ (subset_inter (block_in _ hx) (block_in _ hx'))
  intro w hw
  obtain ⟨y,hy,hw'⟩ := mem_biUnion.mp (mem_inter.mp hw).1
  have hy' := hf.label hw' (mem_inter.mp hw).2
  have he := card_le_one.mp (hH _ hg _ hd hne) y (mem_inter.mpr ⟨hy,hy'⟩) x
    (mem_inter.mpr ⟨hx,hx'⟩)
  exact he ▸ hw'

omit [DecidableEq B] [DecidableEq J] in
theorem Layout.uniform (hn : Layout R s m) (hr : ∀ G ∈ H, G.card = k)
    (he : E ∈ allRows R H) : E.card = s*k := by
  obtain ⟨i,hi⟩ := all_mem.mp he
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hi
  rw [(hn.1 i).size,hr G hg]

end
end Flagship.Containers.Routing.Traces.Rows
