import SplitWidthOverlap
import SplitSpreadBound

/-!
# Large rows have at most one large neighbour

An uncovered label charges a unit to the rest of the pool, independently
of the weight of the opposite block.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ} {v₀ : V}
variable {f : I → Finset V} {P Q R J : Finset I} {i j k l o : I}

theorem Failure.largeOpp_bloc (h : Failure W w f T J m)
    (hp : RowAt f J P) (hP : 5*(J.card:ℝ) < 12*P.card)
    (hq : RowAt f J Q) (hd : Disjoint P Q) (hQ : 5*(J.card:ℝ) < 12*Q.card) :
    largeOpp W f J P = bloc W f J Q := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    obtain ⟨hl,ht⟩ := mem_filter.mp ha
    obtain ⟨hr,he⟩ := hp.neighbor hb
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,
      h.opposite_unique hp hr hq he hd hP.le ht.le hQ.le⟩
  intro v hv
  obtain ⟨hw,he⟩ := mem_filter.mp hv
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,?_⟩,hp.in_pool hq hd hv⟩
  · rwa [he]
  rwa [he]

theorem Failure.largeOpp_eq (h : Failure W w f T J m)
    (hp : RowAt f J P) (hP : 5*(J.card:ℝ) < 12*P.card) :
    largeOpp W f J P = ∅ ∨ ∃ Q, RowAt f J Q ∧ Disjoint P Q ∧
      5*(J.card:ℝ) < 12*Q.card ∧ largeOpp W f J P = bloc W f J Q := by
  rcases (largeOpp W f J P).eq_empty_or_nonempty with he|⟨v,hv⟩
  · exact Or.inl he
  obtain ⟨ha,hb⟩ := mem_inter.mp hv
  obtain ⟨hq,hd⟩ := hp.neighbor hb
  have hQ := (mem_filter.mp ha).2
  exact Or.inr ⟨_,hq,hd,hQ,h.largeOpp_bloc hp hP hq hd hQ⟩

theorem Failure.largeOpp_exists (h : Failure W w f T J m)
    (hp : RowAt f J P) (hP : 5*(J.card:ℝ) < 12*P.card) :
    ∃ i ∈ J \ P, largeOpp W f J P ⊆ f i := by
  rcases h.largeOpp_eq hp hP with he|⟨Q,hq,_,_,he⟩
  · obtain ⟨i,hi,hp'⟩ := hp.some_out
    exact ⟨i,mem_sdiff.mpr ⟨hi,hp'⟩,he ▸ empty_subset _⟩
  obtain ⟨i,hi,hp',hq'⟩ := h.outside_two hp hq
  refine ⟨i,mem_sdiff.mpr ⟨hi,hp'⟩,?_⟩
  rw [he]
  intro v hv
  by_contra hn
  apply hq'
  rw [←(mem_filter.mp hv).2]
  exact mem_omissions.mpr ⟨hi,hn⟩

theorem Failure.largeOpp_cost (h : Failure W w f T J m)
    (hp : RowAt f J P) (hP : 5*(J.card:ℝ) < 12*P.card) :
    1 + mass w (largeOpp W f J P) ≤ extra W w f J P := by
  obtain ⟨i,hi,hs⟩ := h.largeOpp_exists hp hP
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hc : 1 ≤ mass w (pool W f J P \ f i) := by
    rw [pool_charge hi]
    exact h.fam.charge hp hi hn
  have hd : Disjoint (pool W f J P \ f i) (largeOpp W f J P) :=
    disjoint_sdiff_self_right.symm.mono_right hs
  refine le_trans (add_le_add_left hc _) ?_
  unfold mass
  rw [←sum_union hd]
  exact h.fam.mono (union_subset sdiff_subset inter_subset_right)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
