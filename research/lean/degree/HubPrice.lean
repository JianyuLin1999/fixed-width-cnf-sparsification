import DegreeIsolates
import RobustTensor

/-!
# Extending edges to one size with disjoint sets of extra vertices
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

omit [DecidableEq V] in
theorem transfer (hq : 0 ≤ q) (hh : Heavy q x H) (hc : Covers G A)
    (h : ∀ E ∈ H, ∃ F ∈ G, F ⊆ E) : x ≤ bill q G := by
  let J := G.filter fun F => ∃ E ∈ H, F ⊆ E
  have ht : Covers J H := by
    constructor
    · intro E he
      obtain ⟨F,hf,hs⟩ := h E he
      exact ⟨F,mem_filter.mpr ⟨hf,E,he,hs⟩,hs⟩
    intro F hf
    exact ⟨(hc.2 F (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩
  refine (hh J ht).trans ?_
  rw [bill_sum,bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

omit [DecidableEq V] in
theorem cards (hq : 0 < q) (hr : ranked H W r) (hc : Covers G H) :
    G.card * (min q 1)^r ≤ bill q G := by
  rw [bill_sum,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun F hf => ?_
  obtain ⟨_,E,he,hs⟩ := hc.2 F hf
  exact (pow_le_pow_of_le_one (by positivity : 0 ≤ min q 1) (min_le_right _ _)
    ((card_le_card hs).trans (hr E he).2.2)).trans
      (pow_le_pow_left₀ (by positivity) (min_le_left _ _) _)

theorem extend_heavy (hq : 0 < q) (hh : Heavy q x H) (hr : ranked A U r)
    (hb : Fin m → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (hb i) (hb j))
    (he : ∀ E ∈ H, ∀ i, ∃ F ∈ A, F ⊆ E ∪ hb i)
    (hx : x ≤ m * (min q 1)^r) : Heavy q x A := by
  intro G hc
  by_cases h : ∀ E ∈ H, ∃ F ∈ G, F ⊆ E
  · exact transfer hq.le hh hc h
  push Not at h
  obtain ⟨E,hE,ht⟩ := h
  have hf (i : Fin m) : ∃ Y ∈ G, Y ⊆ E ∪ hb i := by
    obtain ⟨F,hF,h₁⟩ := he E hE i
    obtain ⟨Y,hY,h₂⟩ := hc.1 F hF
    exact ⟨Y,hY,h₂.trans h₁⟩
  choose f hG hs using hf
  have hi : Injective f := by
    intro i j h'
    by_contra hn
    refine ht _ (hG i) fun v hv => ?_
    by_contra hv'
    exact disjoint_left.mp (hd i j hn) ((mem_union.mp (hs i hv)).resolve_left hv')
      ((mem_union.mp (hs j (h' ▸ hv))).resolve_left hv')
  have hl : m ≤ G.card := by
    simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_fin] using
      card_le_card (show univ.image f ⊆ G from image_subset_iff.mpr fun i _ => hG i)
  exact hx.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (by positivity)).trans (cards hq hr hc))

end
end Flagship.Containers.Routing.Hub
