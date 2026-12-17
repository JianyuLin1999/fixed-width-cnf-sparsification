import ChainCost

/-!
# A recursive inequality at a single vertex
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem link_base (hh : Based H W) (he : ∅ ∉ spokes H v) :
    Based (spokes H v) (W.erase v) := by
  intro E hm
  refine ⟨nonempty_iff_ne_empty.mpr (fun h => he (h ▸ hm)),?_⟩
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hm
  exact erase_subset_erase _ (hh F hf).2

omit [DecidableEq V] in
theorem atom (hs : ∀ E ∈ H, v ∈ E) (hn : H.Nonempty) (q : ℝ) :
    ∃ G, Covers G H ∧ bill q G = q :=
  ⟨_,head_cover hs hn,by rw [bill_sum,sum_singleton,card_singleton,pow_one]⟩

theorem rooted (hs : ∀ E ∈ H, v ∈ E) (hn : H.Nonempty) (hh : Based H W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ih : ∅ ∉ spokes H v → Pays (spokes H v) (W.erase v) q a b) :
    ∃ G, Covers G H ∧ chance b * bill q G ≤ q * hit (W.erase v) a (spokes H v) := by
  by_cases h : ∅ ∈ spokes H v
  · have hz : okay (spokes H v) = fun _ => 0 := by
      funext X
      exact if_neg (fun hl : Legal (spokes H v) X => hl ∅ h (empty_subset _))
    obtain ⟨G,hg,hb⟩ := atom hs hn q
    refine ⟨G,hg,?_⟩
    rw [hb,hit,hz,law_const,sub_zero,mul_one]
    exact mul_le_of_le_one_left hq (chance_top b).le
  obtain ⟨F,hf,hc⟩ := ih h
  have ht := chance_min ha hb (bill_pos hq F) (link_base hh h) hc
  have hd : ∃ G, Covers G H ∧ bill q G = q * min 1 (bill q F) := by
    rcases le_total 1 (bill q F) with h₁|h₁
    · rw [min_eq_left h₁,mul_one]
      exact atom hs hn q
    · rw [min_eq_right h₁]
      exact spoke_cover hs hf q
  obtain ⟨G,hg,hk⟩ := hd
  refine ⟨G,hg,?_⟩
  rw [hk,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht hq

theorem root_price (hv : v ∈ W) (hs : ∀ E ∈ H, v ∈ E) (hn : H.Nonempty)
    (hh : Based H W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hr : b*q ≤ chance a * chance b)
    (ih : ∅ ∉ spokes H v → Pays (spokes H v) (W.erase v) q a b) :
    Pays H W q a b := by
  obtain ⟨G,hg,hc⟩ := rooted hs hn hh ha hb hq.le ih
  refine ⟨G,hg, le_trans ?_ (hit_loss ha hh)⟩
  rw [star_chance hv hs]
  apply le_of_mul_le_mul_left _ hq
  calc
    _ = b*q * bill q G := by ring
    _ ≤ chance a * chance b * bill q G :=
      mul_le_mul_of_nonneg_right hr (bill_pos hq.le G)
    _ = chance a * (chance b * bill q G) := by ring
    _ ≤ _ := by rw [mul_left_comm q]; exact mul_le_mul_of_nonneg_left hc (chance_nn ha)

end Shadow

end
end Flagship.Containers.Routing
