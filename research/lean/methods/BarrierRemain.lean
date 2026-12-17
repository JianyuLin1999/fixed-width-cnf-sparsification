import BarrierOptimum

/-!
# All central edges survive at the empty prefix
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem minimal (hd : Disjoint W D) (hk : 1 ≤ k) (s : ℕ) (hE : E ∈ W.powersetCard k) :
    E ∈ live (family W D k s) ∅ := by
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hE
  apply mem_filter.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨E,central hE _ _,by simp⟩,card_pos.mp (by omega)⟩
  intro F hf hF
  obtain ⟨G,hg,hg'⟩ := mem_image.mp (mem_filter.mp hf).1
  rw [sdiff_empty] at hg'
  subst F
  rcases mem_union.mp hg with h|h
  · exact eq_of_subset_of_card_le hF (by rw [h₂,(mem_powersetCard.mp h).2])
  obtain ⟨T,_,ht⟩ := mem_biUnion.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  exact (disjoint_left.mp hd (h₁ (hF (mem_insert_self _ _))) hv).elim

theorem central_remains (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1) :
    W.powersetCard k ⊆ remain (family W D k s)
      (low (family W D k s) (W ∪ D) ∅ t p s) ∅ := by
  intro E he
  refine mem_filter.mpr ⟨minimal g.sep (by have := g.step;omega) s he,?_⟩
  intro U hu hU
  obtain ⟨_,_,hs,_,ht⟩ := mem_filter.mp hu
  rw [empty_union] at ht
  exact ht.not_ge (passes g hD (hU.trans (mem_powersetCard.mp he).1) hs)

theorem left_cost (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1)
    (hq : 0 < q) (hc : 2*q*W.card ≤ M) :
    (W.card.choose k:ℝ)*q^k ≤ charge (family W D k s) (W ∪ D) ∅ t p M q s := by
  have hh : debt (family W D k s) (W ∪ D) t p ∅ ≤ M/2*(p/q) := by
    have hl := Real.log_le_log (base_pos W p t) (floor g hD)
    change -Real.log (score (family W D k s) (W ∪ D) t p ∅) ≤ _
    rw [base,Real.log_exp] at hl
    have hc' : (W.card:ℝ)*p ≤ M/2*(p/q) := by
      have := mul_le_mul_of_nonneg_right hc (by linarith [g.hp] : (0:ℝ) ≤ p)
      field_simp;linarith
    exact le_trans (by nlinarith [g.top,g.hp,Nat.cast_nonneg (α:=ℝ) W.card]) hc'
  rw [charge,if_pos hh,bill_sum]
  calc
    _ = ∑ E ∈ W.powersetCard k, q ^ E.card := by
      rw [sum_powersetCard k W (fun i => q^i),nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (central_remains g hD) (fun _ _ _ => by positivity)

end
end Flagship.Containers.Routing.RatioBound.Barrier
