import SplitQuarterBound
import SplitFiniteCutoff
import SplitFiniteSupport

/-!
# Every failed grid inequality has a bounded witness
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- Delete the common intersection, zero weights and unused points. The cost
is at most (m+1)−1/k and the entire ground set costs strictly less than twice
this amount. Every remaining point is absent from some label. -/
structure GridWitness (U : Finset V) (w : V → ℝ) (f : I → Finset V)
    [Fintype I] (m k : ℕ) : Prop where
  family : Family U w f (m+1-1/(k:ℝ))
  inside : ∀ i, f i ⊆ U
  positive : ∀ v ∈ U, 0 < w v
  absent : ∀ v ∈ U, ∃ i, v ∉ f i
  sep : Separated w f univ
  small : mass w U < 2*(m+1-1/(k:ℝ))
  size : Fintype.card I = 2^m+1

theorem ReducedFailure.witness (r : ReducedFailure W w f T J m k)
    (h : Family W w f T) (hf : ∀ i ∈ J, f i ⊆ W) :
    GridWitness (supportRows W w f J) w (trimRows W w f J) m k := by
  have he := h.trim r.sep hf
  refine ⟨⟨he.pos,he.inj,fun i => (he.weight i).trans r.cost,he.unit⟩,
    fun _ => inter_subset_right,fun _ hv => (mem_filter.mp hv).2.1,?_,
    h.trim_separated r.sep hf,r.support_mass h hf,by simpa using r.labels⟩
  intro v hv
  obtain ⟨i,hi,hvi⟩ := (mem_filter.mp hv).2.2.2
  exact ⟨⟨i,hi⟩,fun he => hvi (mem_inter.mp he).1⟩

theorem Family.grid_failure_five (h : Family W w f T) (g : OnGrid w k) (hk : 0 < k)
    (ht : T < m+1) (hc : 2^m < J.card) : 5 ≤ k := by
  by_contra! hh
  have hs : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · have hg : OnGrid w 2 := by
      intro v
      obtain ⟨n,hn⟩ := g v
      refine ⟨2*n,?_⟩
      norm_num at *
      linarith
    exact hc.not_ge (h.half hg ht J)
  · exact hc.not_ge (h.half g ht J)
  · exact hc.not_ge (h.third g ht J)
  exact hc.not_ge (h.quarter g ht J)

/-- A counterexample of any size yields one on a lower level n with
n ≤ 2k − 2, exactly 2^n + 1 labels, and strict directed separation.
No positivity or containment assumption beyond the unit family is needed. -/
theorem Family.finite_failure (h : Family W w f T) (g : OnGrid w k) (hk : 0 < k)
    (ht : T < m+1) (hc : 2^m < J.card) :
    ∃ n ≤ m, n ≤ 2*k - 2 ∧
      ∃ R ⊆ J, ∃ U : Finset V, ∃ a : ↥R → Finset V,
        GridWitness U w a n k := by
  let U := W ∪ J.biUnion f
  have hf (i : I) (hi : i ∈ J) : f i ⊆ U :=
    fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨_,hi,hv⟩)
  have he : Family U w f (m+1-1/(k:ℝ)) :=
    (Family.enlarge_ground (Family.mk h.pos h.inj (fun i => g.round hk
      ((h.weight i).trans_lt ht)) h.unit) (U:=U) subset_union_left)
  have hu : left U w f (m+1-1/(k:ℝ)) J ≤ m+1-1/(k:ℝ) :=
    sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  obtain ⟨n,hn,R,hr,r⟩ := he.reduce_failure hk hu hc
  have hr' := fun i hi => hf i (hr hi)
  refine ⟨n,hn,?_,R,hr,_,_,r.witness he hr'⟩
  have h₅ := h.grid_failure_five g hk ht hc
  by_contra! hi
  have hh := he.separated_level g hk r.sep hr' r.cost (by omega)
  rw [r.labels] at hh
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
