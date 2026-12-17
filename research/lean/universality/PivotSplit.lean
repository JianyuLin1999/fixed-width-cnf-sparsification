import UniversalBlocks

/-!
# A decomposition into connected edge families
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

def Whole (C : Host n) : Prop :=
  C.Nonempty ∧ ∀ T ⊆ vertices C, T.Nonempty → T ≠ vertices C →
    ∃ E ∈ C, (∃ x ∈ E, x ∈ T) ∧ ∃ y ∈ E, y ∉ T

inductive Parts : Host n → ℕ → Prop
  | one {C : Host n} : Whole C → Parts C 1
  | join {A B : Host n} {i j : ℕ} : Parts A i → Parts B j →
      Disjoint (vertices A) (vertices B) → Parts (A ∪ B) (i+j)

theorem union_vertices (A B : Host n) :
    vertices (A ∪ B) = vertices A ∪ vertices B := by
  simp [vertices, union_biUnion]

theorem no_common (hd : Disjoint (vertices A) (vertices B)) (hs : A ⊆ pairs n) :
    Disjoint A B := by
  refine disjoint_left.mpr fun E he he' => ?_
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by rw [(mem_powersetCard.mp (hs he)).2]; decide)
  exact disjoint_left.mp hd (supported he hv) (supported he' hv)

theorem decompose (hn : C.Nonempty) : ∃ k, Parts C k := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hc : Whole C
    · exact ⟨1,Parts.one hc⟩
    unfold Whole at hc
    push Not at hc
    obtain ⟨T,ht,h₁,h₂,h₃⟩ := hc hn
    let A := C.filter (fun E => E ⊆ T)
    have ha : A ⊆ C := filter_subset _ _
    have hl : ∀ E ∈ C, ∀ x ∈ E, x ∈ T → E ∈ A :=
      fun E he x hx hv => mem_filter.mpr ⟨he,fun y hy => h₃ E he ⟨x,hx,hv⟩ y hy⟩
    have hA : A.Nonempty := by
      obtain ⟨x,hx⟩ := h₁
      obtain ⟨E,he,hy⟩ := mem_biUnion.mp (ht hx)
      exact ⟨E,hl E he x hy hx⟩
    have hB : (C \ A).Nonempty := by
      obtain ⟨y,hy,hw⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨ht,h₂⟩)
      obtain ⟨E,he,hv⟩ := mem_biUnion.mp hy
      exact ⟨E,mem_sdiff.mpr ⟨he,fun h => hw ((mem_filter.mp h).2 hv)⟩⟩
    obtain ⟨i,hi⟩ := ih A ⟨ha,sdiff_nonempty.mp hB⟩ hA
    have h' : C \ A ⊂ C := by
      obtain ⟨E,he⟩ := hA
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (ha he))).2 he⟩
    obtain ⟨j,hj⟩ := ih _ h' hB
    have hd : Disjoint (vertices A) (vertices (C \ A)) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨E,he,h₄⟩ := mem_biUnion.mp hx
      obtain ⟨F,hf,h₅⟩ := mem_biUnion.mp hy
      exact (mem_sdiff.mp hf).2 (hl _ (mem_sdiff.mp hf).1 _ h₅ ((mem_filter.mp he).2 h₄))
    exact ⟨i+j,by simpa [union_sdiff_of_subset ha] using Parts.join hi hj hd⟩

end
end Flagship.Containers.Routing.Universality.Pivot
