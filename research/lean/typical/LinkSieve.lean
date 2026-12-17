import LinkBase

/-!
# A finite graph-link counting step

A bounded set of vertices covers all the exceptional pairs. We pay
a one-vertex extension bound there. On the remaining cliques a
two-vertex extension bound supplies the cap for packing.
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s j t : ℕ} {H R : Graph n 2} {X B : Point n} {x d D Δ T : ℝ}

def hit (A : Finset (Point n)) (B : Point n) :=
  B.biUnion (fun v => through A {v})

theorem sieve
    (hr : R ∈ Face.regions n 2 s) (hd : (R.card:ℝ) ≤ d*n.choose 2)
    (hh : Uniform t s x d (T/2) Δ H)
    (hv : (B.card:ℝ)*D ≤ T/2)
    (hs : ∀ v ∈ B, ((through (family H X R t x) {v}).card:ℝ) ≤ D)
    (hp : ∀ E ∈ sets n 2, Disjoint E B →
      ((through (family H X R t x) E).card:ℝ) ≤ Δ) (hΔ : 0 ≤ Δ) :
    ((family H X R t x).card:ℝ) ≤ T := by
  let A := family H X R t x
  let W := A \ hit A B
  have hu : ((hit A B).card:ℝ) ≤ T/2 := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum hs).trans
    rw [sum_const,nsmul_eq_mul]
    exact hv
  have hl : W ⊆ layer t H :=
    sdiff_subset.trans ((filter_subset _ _).trans (grows_layer (by decide : 0 < 2) X t))
  have hc : Cap W (edges n 2) Δ := by
    intro e
    have ht : W.filter (fun Y => e ∈ edges n 2 Y) ⊆ through A e.val := by
      intro Y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,(mem_filter.mp he).2⟩
    by_cases h : Disjoint e.val B
    · exact (Nat.cast_le.mpr (card_le_card ht)).trans
        (hp _ (mem_sets.mpr (mem_powersetCard.mp e.property).2) h)
    obtain ⟨v,hv,hb⟩ := not_disjoint_iff.mp h
    have hem : W.filter (fun Y => e ∈ edges n 2 Y) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Y hy
      obtain ⟨ha,he⟩ := mem_filter.mp (ht hy)
      exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_biUnion.mpr
        ⟨v,hb,mem_filter.mpr ⟨ha,singleton_subset_iff.mpr (he hv)⟩⟩)
    rwa [hem,card_empty,Nat.cast_zero]
  have hw : (W.card:ℝ) < T/2 := by
    by_contra! hw
    apply hh R hr hd
    refine ⟨W,?_,hw,fun Y hy => (mem_filter.mp (mem_filter.mp (hl hy)).1).2,hc,?_⟩
    · intro Y hy
      obtain ⟨hg,he⟩ := mem_filter.mp (mem_sdiff.mp hy).1
      exact mem_filter.mpr ⟨(mem_filter.mp hg).1,he⟩
    · intro Y hy
      rw [edges_card,(mem_filter.mp (hl hy)).2]
  have ha : (A.card:ℝ) ≤ W.card + ((hit A B).card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=A) (t:=hit A B))
  change (A.card:ℝ) ≤ T
  linarith

end
end Typical.Links
