import RootLoss

/-!
# The exact logarithmic recurrence at a compulsory vertex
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

theorem loss_hit (ha : 0 ≤ a) (hh : Based H W) :
    chance (loss (odds a) H W) = hit W a H := by
  obtain ⟨hp,he⟩ := log_okay (fun E he => (hh E he).1) ha W
  rw [chance,←he,Real.exp_log hp,hit]

theorem common_loss (ha : 0 ≤ a) (hh : Based H W)
    (hv : v ∈ W) (hs : ∀ E ∈ H, v ∈ E) (h : ∅ ∉ spokes H v) :
    loss (odds a) H W = jointLoss a (loss (odds a) (spokes H v) (W.erase v)) := by
  have h₁ : chance (loss (odds a) H W) =
      chance (jointLoss a (loss (odds a) (spokes H v) (W.erase v))) := by
    rw [loss_hit ha hh,star_chance hv hs,joint_exact ha,loss_hit ha (link_base hh h)]
  exact le_antisymm (chance_order.mp h₁.le) (chance_order.mp h₁.ge)

theorem end_loss (ha : 0 ≤ a) (hh : Based H W)
    (hv : v ∈ W) (hs : ∀ E ∈ H, v ∈ E) (h : ∅ ∈ spokes H v) :
    loss (odds a) H W = a := by
  have hz : okay (spokes H v) = fun _ => 0 := by
    funext X
    exact if_neg (fun hl : Legal (spokes H v) X => hl ∅ h (empty_subset _))
  have h₁ : chance (loss (odds a) H W) = chance a := by
    rw [loss_hit ha hh,star_chance hv hs,hit,hz,law_const,sub_zero,mul_one]
  exact le_antisymm (chance_order.mp h₁.le) (chance_order.mp h₁.ge)

theorem exact_root (hv : v ∈ W) (hs : ∀ E ∈ H, v ∈ E) (hn : H.Nonempty)
    (hr : ranked H W (n+1)) (ha : 0 ≤ a) (hq : 0 < q)
    (ih : ∀ l, n = l+1 → ∅ ∉ spokes H v →
      Pays (spokes H v) (W.erase v) q a (sequence a q l)) :
    Pays H W q a (sequence a q n) := by
  by_cases hx : ∅ ∈ spokes H v
  · obtain ⟨G,hg,hb⟩ := atom hs hn q
    refine ⟨G,hg,?_⟩
    rw [hb,end_loss ha hr.base hv hs hx]
    exact seq_cap ha hq n
  obtain ⟨E,he⟩ := hn
  have hne := (link_base hr.base hx (E.erase v) (mem_image_of_mem _ he)).1
  have h₁ := card_pos.mpr hne
  rw [card_erase_of_mem (hs E he)] at h₁
  have h₂ := (hr E he).2.2
  obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
  obtain ⟨F,hf,hc⟩ := ih l rfl hx
  let x := min 1 (bill q F)
  have hg : ∃ G, Covers G H ∧ bill q G = q * x := by
    unfold x
    rcases le_total 1 (bill q F) with h|h
    · rw [min_eq_left h,mul_one]
      exact atom hs ⟨E,he⟩ q
    rw [min_eq_right h]
    exact spoke_cover hs hf q
  obtain ⟨G,hg,he⟩ := hg
  refine ⟨G,hg,?_⟩
  rw [sequence,he,common_loss ha hr.base hv hs hx,←mul_assoc,div_mul_cancel₀ _ hq.ne']
  exact joint_scaled ha (le_min zero_le_one (bill_pos hq.le _)) (min_le_left _ _)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (seq_nonneg ha hq l)).trans hc)

end Shadow

end
end Flagship.Containers.Routing
