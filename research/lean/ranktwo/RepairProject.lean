import RepairPlan

/-!
# Projecting a layout to an induced subgraph
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

theorem Layout.project (p : Layout H w W e) (hw : ∀ i, 0 < w i) (U : Finset V) :
    ∃ c, Layout H w (W ∩ U) c ∧ c + links H w (W ∩ U) (W ∩ U) ≤ e + links H w W W := by
  induction p with
  | clear A hf =>
    have hs : A ∩ U ⊆ A := inter_subset_left
    exact ⟨_, .clear _ (hf.sub hs), add_le_add (links_mono hw _ hs hs) (links_mono hw _ hs hs)⟩
  | block A B hd hf =>
    rw [union_inter_distrib_right]
    have ha : A ∩ U ⊆ A := inter_subset_left
    have hb : B ∩ U ⊆ B := inter_subset_left
    exact ⟨_, .block _ _ (hd.mono ha hb) (hf.sub (union_subset_union ha hb)),
      offer_mono hw H hd ha hb⟩
  | @join A B a b hd _ _ ia ib =>
    rw [union_inter_distrib_right]
    have ha : A ∩ U ⊆ A := inter_subset_left
    have hb : B ∩ U ⊆ B := inter_subset_left
    obtain ⟨c,pc,hc⟩ := ia
    obtain ⟨d,pd,hd'⟩ := ib
    refine ⟨_, .join (hd.mono ha hb) pc pd, ?_⟩
    rw [links_union (hd.mono ha hb),links_union hd]
    linarith only [hc,hd',links_mono hw H ha hb]
  | @erase A B b hd _ ib =>
    rw [union_inter_distrib_right]
    have ha : A ∩ U ⊆ A := inter_subset_left
    have hb : B ∩ U ⊆ B := inter_subset_left
    obtain ⟨d,pd,hd'⟩ := ib
    refine ⟨_, .erase _ (hd.mono ha hb) pd, ?_⟩
    rw [links_union (hd.mono ha hb),links_union hd]
    linarith only [hd',vol_mono hw ha,links_mono hw H ha ha,links_mono hw H ha hb]

theorem rho_restrict (hw : ∀ i, 0 < w i) (H : Graph V) (hu : U ⊆ W) :
    rho H w U + links H w U U ≤ rho H w W + links H w W W := by
  rw [←sub_le_iff_le_add]
  refine rho_ge fun _ p => ?_
  obtain ⟨c,hc,h⟩ := p.project hw U
  rw [inter_eq_right.mpr hu] at hc h
  linarith only [hc.bound hw,h]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
