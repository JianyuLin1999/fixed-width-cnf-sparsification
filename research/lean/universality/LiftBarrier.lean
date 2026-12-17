import LiftTrials

/-!
# Failure of a reserve packing implies a large clique-free restriction
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem one_tile (h : S.card = d) (he : complete S ⊆ G) : Tiles G d {S} :=
  ⟨⟨by simpa,by simp⟩,by simpa [packed,complete] using he⟩

theorem reserve_or_block (G : Host n) (d k : ℕ) (hd' : 0 < d) (hk : k*d ≤ n)
    (he : ¬ reserve G d k) :
    ∃ S ∈ layer n (k*d), ∀ U ∈ powersetCard d (univ \ S), ¬complete U ⊆ G := by
  let A := (cliques G d).powerset.filter (fun M => Tiles G d M)
  have h₀ : Tiles G d ∅ := ⟨⟨by simp,by simp⟩,by simp [packed]⟩
  obtain ⟨M,hM,hh⟩ := exists_max_image A Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h₀⟩⟩
  obtain ⟨hu,hm⟩ := mem_filter.mp hM
  have hs : M.card < k := by
    by_contra! h
    exact he ⟨M,hm,h⟩
  have hsize : (vertices M).card ≤ k*d := (volume hm.1).le.trans (Nat.mul_le_mul_right _ hs.le)
  obtain ⟨S,hS,hne,hs'⟩ := exists_subsuperset_card_eq (subset_univ _) hsize
    (by simpa using hk)
  refine ⟨S,mem_powersetCard.mpr ⟨hne,hs'⟩,?_⟩
  intro U hU h
  obtain ⟨ht,ht'⟩ := mem_powersetCard.mp hU
  have hd : Disjoint (vertices M) U :=
    disjoint_left.mpr (fun v hv hu => (mem_sdiff.mp (ht hu)).2 (hS hv))
  have h₁ : U ∉ M := by
    intro h
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
    exact disjoint_left.mp hd (supported h hv) hv
  have h₂ : U ∈ cliques G d :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht'⟩,h⟩
  have h₃ : M ∪ {U} ∈ A := mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hu) (singleton_subset_iff.mpr h₂)),
      hm.join (one_tile ht' h) (by simpa [vertices] using hd)⟩
  have h₄ := hh _ h₃
  rw [union_singleton,card_insert_of_notMem h₁] at h₄
  omega

theorem reserve_failure (hd : 0 < d) (hk : k*d ≤ n) (G : Host n) :
    mark (¬reserve G d k) ≤ ∑ S ∈ layer n (k*d),
      shield complete (powersetCard d (univ \ S)) G := by
  have hn (S : Finset (Fin n)) (_ : S ∈ layer n (k*d)) :
      0 ≤ shield complete (powersetCard d (univ \ S)) G := mark_nonneg _
  by_cases h : reserve G d k
  · rw [mark_false (not_not.mpr h)]
    exact sum_nonneg hn
  obtain ⟨S,hs,ht⟩ := reserve_or_block G d k hd hk h
  refine le_trans (mark_upper _) (le_trans ?_ (single_le_sum hn hs))
  exact (mark_true ht).ge


end
end Flagship.Containers.Routing.Universality.Pivot
