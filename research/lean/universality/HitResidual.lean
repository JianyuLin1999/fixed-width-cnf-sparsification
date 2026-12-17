import HitBoost

/-!
# Success simultaneously over a suffix at a cost paid only once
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

def behind (Δ : ℕ) (B : Host n) (R : Finset (Host n)) (Q : Host n) :=
  ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G ≤ 0 ∧ ¬AllDegree (G ∪ Q) Δ

theorem min_suffices (hr : Run (pairs n) R) (B : Host n) (Δ : ℕ)
    (h : ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G ≤ 0) :
    ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G ≤ 0 ∧
      ∀ Q, behind Δ B R Q → ¬AllDegree (G ∪ Q) Δ := by
  obtain ⟨G,hg,hm⟩ := exists_min_image
    (R.filter fun G => B ⊆ G ∧ isolatedCount Δ G ≤ 0) card (by obtain ⟨G,hg,hb,hc⟩ := h; exact ⟨G,mem_filter.mpr ⟨hg,hb,hc⟩⟩)
  obtain ⟨hg,hb,hc⟩ := mem_filter.mp hg
  refine ⟨G,hg,hb,hc,?_⟩
  rintro Q ⟨H,hh,hb',hc',hn⟩ hu
  have ht : G ⊆ H := by
    rcases hr.chain hg hh with he|he
    · exact he
    exact (eq_of_subset_of_card_le he (hm _ (mem_filter.mpr ⟨hh,hb',hc'⟩))).symm.subset
  refine hn fun J hj hd => ?_
  obtain ⟨σ,hσ⟩ := hu J hj hd
  exact ⟨σ,hσ.trans (union_subset_union ht (Subset.refl Q))⟩

theorem behind_cost (hr : Run (pairs n) R) (B : Host n) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hg : Boost n Δ k q) :
    (coin (pairs n) q fun Q => mark (behind Δ B R Q)) ≤
      mark (deficit Δ k B R) + 2*slack n := by
  by_cases h : deficit Δ k B R
  · rw [mark_true h]
    refine le_trans (b:=coin (pairs n) q (fun _ => 1))
      (coin_mono hq hu fun _ _ => mark_upper _) ?_
    rw [coin_fixed]
    exact le_add_of_nonneg_right (by have := slack_pos n; positivity)
  rw [mark_false h,zero_add]
  by_cases hm : ∃ G ∈ R, B ⊆ G ∧ isolatedCount Δ G ≤ 0
  · obtain ⟨G,he,hb,hc,hs⟩ := min_suffices hr B Δ hm
    exact le_trans (coin_mono hq hu fun Q _ => mark_order (hs Q))
      (hg G (by by_contra hx;exact h ⟨G,he,hb,hc,hx⟩))
  refine le_trans (b:=coin (pairs n) q (fun _ => 0)) (coin_mono hq hu ?_) ?_
  · intro Q _
    exact (mark_false (fun ⟨G,he,hb,hc,_⟩ => hm ⟨G,he,hb,hc⟩)).le
  rw [coin_fixed]; have := slack_pos n; positivity

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
