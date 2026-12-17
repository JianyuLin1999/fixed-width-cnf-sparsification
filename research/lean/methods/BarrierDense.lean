import BarrierRare

/-!
# Additive cover bounds for disjoint unions
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

def relevant (G H : Graph V) := G.filter fun E => ∃ F ∈ H, E ⊆ F

theorem portion (hc : Covers A (H ∪ G)) : Covers (relevant A H) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hh⟩ := hc.1 E (mem_union_left _ he)
    exact ⟨F,mem_filter.mpr ⟨hf,_,he,hh⟩,hh⟩
  · intro F hf
    exact ⟨(hc.2 _ (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩

theorem add_heavy (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hq : 0 ≤ q) (ha : Heavy q x H) (hb : Heavy q y G) :
    Heavy q (x+y) (H ∪ G) := by
  intro A hc
  have hc' : Covers A (G ∪ H) := by rwa [union_comm]
  apply (add_le_add (ha _ (portion hc)) (hb _ (portion hc'))).trans
  have h : Disjoint (relevant A H) (relevant A G) := by
    refine disjoint_left.mpr ?_
    intro E he hf
    obtain ⟨hE,F,hF,h₁⟩ := mem_filter.mp he
    obtain ⟨_,T,hT,h₂⟩ := mem_filter.mp hf
    obtain ⟨v,hv⟩ := (hc.2 _ hE).1
    exact disjoint_left.mp hd (hh _ hF (h₁ hv)) (hg _ hT (h₂ hv))
  rw [bill_sum,bill_sum,bill_sum,←sum_union h]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun _ _ _ => by positivity)

theorem coin_product (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (p : ℝ) : coin (W ∪ D) p (okay (H ∪ G)) = coin W p (okay H)*coin D p (okay G) := by
  rw [coin,coin,coin,split_cube hd,sum_mul,card_union_of_disjoint hd]
  apply sum_congr rfl
  intro X hx
  have hx' := mem_powerset.mp hx
  rw [mul_sum]
  apply sum_congr rfl
  intro Y hy
  have hy' := mem_powerset.mp hy
  rw [card_union_of_disjoint (hd.mono hx' hy')]
  have he : W.card+D.card-(X.card+Y.card) = W.card-X.card+(D.card-Y.card) := by
    have := card_le_card hx';have := card_le_card hy';omega
  rw [he,pow_add,pow_add]
  simp only [okay,on_union hd hh hg hx' hy']
  split_ifs <;> first | ring1 | contradiction | tauto

end
end Flagship.Containers.Routing.RatioBound.Barrier
