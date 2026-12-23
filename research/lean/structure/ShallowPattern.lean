import ShallowBundles
import ShallowLaminarMaps

/-!
# Laminarity in the row construction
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


def Pattern (A : Graph V) (s : ℕ) :=
  ∀ E ∈ A, ∀ v ∈ E, ∃ P : Finset V, P.card = s ∧
    ∀ F ∈ A, E ≠ F → v ∈ F → 1 < (E ∩ F).card → E ∩ F = P

theorem Pattern.sub (hp : Pattern A s) (h : C ⊆ A) : Pattern C s :=
  fun E he v hv => by
    obtain ⟨P,hs,hm⟩ := hp E (h he) v hv
    exact ⟨P,hs,fun F hf => hm F (h hf)⟩

theorem Pattern.laminar (hp : Pattern A s) : Laminar A := by
  intro E he F hf G hg h
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h
  by_contra hn
  obtain ⟨h₁,h₂,_⟩ := impossible hn
  have ht (P Q : Finset V) (h : v ∈ P) (h' : v ∈ Q) (hu : ¬ P ⊆ Q) : 1 < P.card := by
    by_contra! hm
    exact hu (fun u hm' => card_le_one.mp hm v h u hm' ▸ h')
  obtain ⟨P,_,hm⟩ := hp E he v (mem_inter.mp hv).1
  have he₁ := hm F hf h₁ (mem_inter.mp hv).2 (ht _ _ hv hv' (fun h => hn (.inl h)))
  have he₂ := hm G hg h₂ (mem_inter.mp hv').2 (ht _ _ hv' hv (fun h => hn (.inr h)))
  exact hn (.inl (he₁.trans he₂.symm).subset)

theorem Pattern.depth (hp : Pattern A s) (hn : Depth A d) (hd : d+1 < s) :
    ChainOnEdges A := by
  intro E he F hf G hg h₁ h₂
  by_contra hm
  obtain ⟨hne,_,_⟩ := impossible hm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (E ∩ F).card by omega)
  obtain ⟨P,hs,ht⟩ := hp E he v (mem_inter.mp hv).1
  have hc := hn (E ∩ F) ⟨h₁,E,he,F,hf,G,hg,Subset.rfl,h₂,hm⟩
  rw [ht F hf hne (mem_inter.mp hv).2 h₁,hs] at hc
  omega

theorem Layout.pattern (hn : Layout R s m) (hH : LinearEdges H) :
    Pattern (allRows R H) s := by
  intro E he v hv
  obtain ⟨i,hi⟩ := all_mem.mp he
  have hei := Cells.inside hi
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,hv'⟩ := mem_biUnion.mp hv
  refine ⟨R i x,(hn.1 i).1 x,?_⟩
  intro F hf hne hvf hc
  obtain ⟨j,hj⟩ := all_mem.mp hf
  have eq : i = j := by
    by_contra h
    exact hc.not_ge ((card_le_card (inter_subset_inter hei (Cells.inside hj))).trans (hn.2.1 i j h))
  subst j
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hj
  exact (hn.1 i).meet hH hg hd (fun he => hne (congrArg _ he)) hx
    ((hn.1 i).label hv' hvf)

end
end Flagship.Containers.Routing.Traces.Rows
