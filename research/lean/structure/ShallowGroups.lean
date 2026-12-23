import ShallowExposed

/-!
# Converting a small hitting family into full bundle tests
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


omit [Fintype B] [DecidableEq B] in
theorem Width.no_one (hf : Width f s) (hs : 2 ≤ s) (H : Graph B) :
    NoOne (group f H) := by
  intro E he F ht hn
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hn
  obtain ⟨G,_,rfl⟩ := mem_image.mp he
  obtain ⟨D,_,rfl⟩ := mem_image.mp ht
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hv
  have hd := hf.label hh hv'
  have hc := card_le_card (subset_inter (block_in f hx) (block_in f hd))
  rw [hf.1] at hc
  exact hs.trans hc

omit [Fintype B] [DecidableEq B] in
theorem Width.coat (hf : Width f s) (hA : A ⊆ group f H) (hc : Covers C A) :
    ∃ Z, Covers Z A ∧ (∀ P ∈ Z, P.card = s) ∧ Z.card ≤ C.card := by
  have one (P : Finset V) (hp : P ∈ C) :
      ∃ T : Finset V, T.card = s ∧ T.Nonempty ∧ ∀ E ∈ A, P ⊆ E → T ⊆ E := by
    obtain ⟨⟨v,hv⟩,E,he,hl⟩ := hc.2 _ hp
    obtain ⟨G,_,rfl⟩ := mem_image.mp (hA he)
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp (hl hv)
    refine ⟨f x,hf.1 x,⟨v,hx⟩,?_⟩
    intro E he h
    obtain ⟨D,_,rfl⟩ := mem_image.mp (hA he)
    exact block_in f (hf.label hx (h hv))
  choose! g hg hn hs using one
  refine ⟨C.image g,⟨?_,?_⟩,?_,card_image_le⟩
  · intro E he
    obtain ⟨P,hp,hl⟩ := hc.1 _ he
    exact ⟨g P,mem_image_of_mem _ hp,hs _ hp E he hl⟩
  · intro T ht
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨_,E,he,hu⟩ := hc.2 _ hp
    exact ⟨hn _ hp,E,he,hs _ hp E he hu⟩
  · intro T ht
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ht
    exact hg P hp

omit [DecidableEq B] in
theorem Width.cheap (hf : Width f s) (hs : 2 ≤ s) (hk : 0 < k)
    (hr : ∀ G ∈ H, G.card = k) (ha : ChainOnEdges A) (hp : 0 ≤ p) :
    ∃ C, Covers C (A ∩ group f H) ∧ (s*(k:ℝ))*bill p C ≤ (site f).card*p^s := by
  have hh : NoOne (A ∩ group f H) := fun E he F hf' =>
    hf.no_one hs H E (mem_inter.mp he).2 F (mem_inter.mp hf').2
  have h₀ : ∀ E ∈ A ∩ group f H, E ⊆ site f ∧ s*k ≤ E.card := by
    intro E he
    have hm := (mem_inter.mp he).2
    refine ⟨Cells.inside hm,?_⟩
    obtain ⟨G,hg,rfl⟩ := mem_image.mp hm
    rw [hf.size,hr _ hg]
  obtain ⟨C,hc,_,hm⟩ := Dense.pairs (Nat.mul_pos (by omega) hk)
    (ha.smaller inter_subset_left) hh h₀
  obtain ⟨L,hl,he,hc'⟩ := hf.coat inter_subset_right hc
  have hu := (Nat.mul_le_mul_left (s*k) hc').trans hm
  refine ⟨L,hl,?_⟩
  rw [bill_sum,sum_congr rfl (fun S h => congrArg (p^·) (he S h)),sum_const,
    nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)

end
end Flagship.Containers.Routing.Traces.Rows
