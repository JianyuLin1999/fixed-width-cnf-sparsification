import PivotRows

/-!
# Gluing the transported clique packing to the free embedding
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {M N R : Host n}


theorem packed_on (M : Host n) : vertices (packed M) ⊆ vertices M := by
  intro v hv
  obtain ⟨E,he,hv⟩ := mem_biUnion.mp hv
  obtain ⟨S,hs,hE⟩ := mem_biUnion.mp he
  exact supported hs ((mem_powersetCard.mp hE).1 hv)

theorem join_copies {l : Fin n → Fin n} (hd : 0 < d)
    (hm : Tiles H d M) (hn : Tiles G d N) (hc : (holes M).card = (holes N).card)
    (hv : vertices (H \ packed M) ⊆ holes M)
    (hl : EmbedsOn (H \ packed M) A (holes M) (holes N) l) :
    ∃ σ : Equiv.Perm (Fin n), relabel H σ ⊆ G ∪ A := by
  have hk : M.card = N.card := by
    apply Nat.eq_of_mul_eq_mul_right hd
    have h := holes_size hm.1
    have h' := holes_size hn.1
    omega
  obtain ⟨g,hg⟩ := row_transport hm.1 hn.1 hk
  let u := fun v => if v ∈ vertices M then g v else l v
  have ha (v) (h : v ∉ vertices M) : v ∈ holes M := mem_sdiff.mpr ⟨mem_univ _,h⟩
  have hi : Injective u := by
    intro x y he
    by_cases hx : x ∈ vertices M <;> by_cases hy : y ∈ vertices M <;> simp only [u,hx,hy,if_true,if_false] at he
    · exact hg.1 hx hy he
    · exact ((Finset.mem_sdiff.mp (hl.2.1 _ (ha _ hy))).2 (he ▸ hg.2.1 _ hx)).elim
    · exact ((Finset.mem_sdiff.mp (hl.2.1 _ (ha _ hx))).2 (he.symm ▸ hg.2.1 _ hy)).elim
    exact hl.1 (ha _ hx) (ha _ hy) he
  let σ := Equiv.ofBijective u ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  refine ⟨σ,?_⟩
  intro E hE
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hE
  rw [map_eq_image]
  change F.image u ∈ G ∪ A
  by_cases h : F ∈ packed M
  · rw [image_congr (g:=g) (fun _ hx => if_pos (packed_on M (supported h hx)))]
    exact mem_union_left _ (hn.2 (hg.2.2 F h))
  have h' : F ∈ H \ packed M := mem_sdiff.mpr ⟨hF,h⟩
  rw [image_congr (g:=l) (fun _ hx =>
    if_neg (Finset.mem_sdiff.mp (hv (supported h' hx))).2)]
  exact mem_union_right _ (hl.2.2 F h')

end
end Flagship.Containers.Routing.Universality.Pivot
