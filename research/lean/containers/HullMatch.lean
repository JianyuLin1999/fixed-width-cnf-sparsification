import HullSharp

/-!
# Every union lives in the neighborhood of a matching inside it
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


def span (G : Graph V) := G.biUnion id
def links (G : Graph V) (v : V) : Graph V := G.filter (fun F => v ∈ F)
def nextTo (G : Graph V) (v : V) : Finset V := (links G v).biUnion (fun F => F.erase v)
def hood (G : Graph V) (X : Finset V) := X.biUnion (nextTo G)

theorem matching (hx : X ∈ hull G) :
    ∃ T ⊆ G, (T : Set (Finset V)).PairwiseDisjoint id ∧
      span T ⊆ X ∧ X \ span T ⊆ hood G (span T) := by
  let A := G.powerset.filter (fun T : Graph V =>
    (T : Set (Finset V)).PairwiseDisjoint id ∧ span T ⊆ X)
  have h0 : ∅ ∈ A := by simp [A,span]
  obtain ⟨T,ht,hc⟩ := exists_max_image A card ⟨∅,h0⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp h₁,h₂,h₃,?_⟩
  intro v hv
  obtain ⟨h₄,h₅⟩ := mem_sdiff.mp hv
  obtain ⟨E,he,hm,hs⟩ := in_hull.mp hx v h₄
  have hi : (E ∩ span T).Nonempty := by
    by_contra hn
    have he' : E ∉ T := fun h => h₅ (mem_biUnion.mpr ⟨E,h,hm⟩)
    have hd : ∀ F ∈ T, Disjoint E F := fun F hf => disjoint_left.mpr fun u hu hy =>
      hn ⟨u,mem_inter.mpr ⟨hu,mem_biUnion.mpr ⟨F,hf,hy⟩⟩⟩
    have h : insert E T ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he (mem_powerset.mp h₁)),?_,?_⟩
      · intro F hF D hD heq
        rcases mem_insert.mp hF with rfl|hf <;> rcases mem_insert.mp hD with rfl|hd'
        · exact (heq rfl).elim
        · exact hd _ hd'
        · exact (hd _ hf).symm
        · exact h₂ hf hd' heq
      rw [span,biUnion_insert,id_eq]
      exact union_subset hs h₃
    have hl := hc _ h
    rw [card_insert_of_notMem he'] at hl
    omega
  obtain ⟨u,hu⟩ := hi
  obtain ⟨hm',hu'⟩ := mem_inter.mp hu
  exact mem_biUnion.mpr ⟨u,hu',mem_biUnion.mpr
    ⟨E,mem_filter.mpr ⟨he,hm'⟩,mem_erase.mpr ⟨fun h => h₅ (h.symm ▸ hu'),hm⟩⟩⟩

theorem hood_size (hr : ∀ E ∈ G, E.card ≤ 2) (hp : 0 ≤ p)
    (hd : ∀ v, (links G v).card * p ≤ 1) (X : Finset V) :
    (hood G X).card * p ≤ X.card := by
  have hv (v : V) : (nextTo G v).card ≤ (links G v).card := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => (1:ℕ)) fun E he => ?_).trans_eq ?_)
    · obtain ⟨h,h'⟩ := mem_filter.mp he
      rw [card_erase_of_mem h']
      have := hr E h
      omega
    simp
  refine (mul_le_mul_of_nonneg_right
    (show ((hood G X).card:ℝ) ≤ ↑(∑ v ∈ X, (nextTo G v).card) by exact_mod_cast card_biUnion_le)
    hp).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun v _ =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hv v) hp).trans (hd v)).trans_eq ?_
  simp


end Growth
end
end Flagship.Containers.Fragments
