import LogRankOne

/-!
# Reducing the target to the short residuals
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem next_rank (hr : ranked G W (2*k)) (X : Finset V) :
    ranked (small G (2*k) X) W k := by
  intro F hf
  obtain ⟨hl,hc⟩ := mem_filter.mp hf
  obtain ⟨⟨E,he,hu⟩,hn⟩ := lives hl
  exact ⟨hn,hu.ge.trans (sdiff_subset.trans (hr _ he).2.1),by omega⟩

theorem next_safe (hg : Frontier W K G k) (hk : IdealOn W K) (X : Finset V) :
    ∀ Y ∈ afterSet K X, Legal (small G k X) Y := by
  intro Y hy F hf hs
  have h := (after_mem hk).mp hy
  obtain ⟨E,he,rfl⟩ := (lives (mem_filter.mp hf).1).1
  apply hg.safe hk h E he
  intro i hi
  by_cases hn : i ∈ X
  · exact mem_union_left _ hn
  exact mem_union_right _ (hs (mem_sdiff.mpr ⟨hi,hn⟩))

theorem next_price (hg : Covers G H) (hx : Legal G X) (hh : Heavy q x H) (hq : 0 < q) :
    Heavy q (x-bill q (big G k X)) (small G k X) := by
  intro U hu
  have ht := hh _ (through_cover hg (reach hx hu))
  have hs : bill q (big G k X ∪ U) ≤ bill q (big G k X) + bill q U :=
    subadd (fun _ => hq.le) _ _
  linarith

def Bound (W : Finset V) (P q : ℝ) (n k : ℕ) :=
  ∀ ⦃K : Graph V⦄ ⦃p : ℝ⦄ ⦃f : Finset V → ℝ⦄ ⦃H : Graph V⦄ ⦃x : ℝ⦄,
    Trial W P p K f → Span P p q n → ranked H W k → (∀ X ∈ K, Legal H X) →
      Heavy q x H → P*x ≤ q * allowance k * action W P p K f

end
end Flagship.Containers.Routing.Erasure
