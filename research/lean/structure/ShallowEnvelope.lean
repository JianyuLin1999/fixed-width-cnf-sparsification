import ShallowSubset

/-!
# Controlling every local cost by the size polynomial of the traces
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem swap_pairs (H : Graph V) (C : Finset V) (q w : ℝ) :
    (∑ F ∈ C.powerset.erase ∅, w * (bill q (through (view H C) F) / w^F.card)) =
    ∑ T ∈ view H C, ∑ F ∈ T.powerset.erase ∅, w * (q^T.card / w^F.card) := by
  simp only [through,bill_sum,sum_div,mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  simp only [ite_div,zero_div,mul_ite,mul_zero]
  rw [←sum_filter]
  have he : (C.powerset.erase ∅).filter (fun F => F ⊆ T) = T.powerset.erase ∅ := by
    ext F
    simp only [mem_filter,mem_erase,mem_powerset]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (inside ht)⟩,h.2⟩⟩
  rw [he]

theorem envelope (hb : Based H W) (hq : 0 ≤ q) (h₀ : 0 < b)
    (h₁ : b ≤ 1) (hw : b ≤ w) (C : Finset V) :
    kernel H q w C ≤ q * ∑ T ∈ view H C, (3*q/b)^(T.card-1) := by
  have hw' := h₀.trans_le hw
  unfold kernel
  rw [mul_sum]
  refine le_trans ?_ ((swap_pairs H C q w).le.trans ?_)
  · refine sum_le_sum fun F hf => ?_
    obtain ⟨hn,hs⟩ := mem_erase.mp hf
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (restrict hb (nonempty_iff_ne_empty.mpr hn) (mem_powerset.mp hs) q)
      (by positivity)) hw'.le
  rw [mul_sum]
  exact sum_le_sum fun T ht => one_view hq h₀ h₁ hw (mem_view.mp ht).1

theorem under_edge (hc : (core H Z).Nonempty) : ∃ E ∈ H, core H Z ⊆ E := by
  obtain ⟨v,h⟩ := hc
  have hm := (mem_filter.mp h).2.1
  unfold Legal at hm
  push Not at hm
  obtain ⟨E,he,hs⟩ := hm
  exact ⟨E,he,fun _ hx => (mem_filter.mp hx).2.2 E he hs⟩

end
end Flagship.Containers.Routing.Traces
