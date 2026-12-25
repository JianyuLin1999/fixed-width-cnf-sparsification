import BendClip

/-!
# A packing bound at unequal endpoint and test weights
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

variable {E F : Finset V} {v' : V → ℝ}

theorem weighted_test (hr : ranked H W 2) (ho : Loopless H) (hv : ∀ v, 0 < v' v)
    (hl : ∀ v, v' v ≤ w v) (hd : ∀ v, v' v * deg H W v' v ≤ w v)
    (hf : F.Nonempty) (he : E ∈ H) (hs : F ⊆ E) :
    (∑ D ∈ H, if F ⊆ D then ∏ i ∈ D, v' i else 0) ≤ ∏ i ∈ F, w i := by
  have hu : F.card ≤ 2 := (card_le_card hs).trans (hr E he).2.2
  have hn := card_pos.mpr hf
  rcases (show F.card = 1 ∨ F.card = 2 by omega) with h|h
  · obtain ⟨v,rfl⟩ := card_eq_one.mp h
    simp only [singleton_subset_iff,←Pair.incident hr ho v',Pair.cap_rows,prod_singleton]
    exact hd v
  have hk : H.filter (F ⊆ ·) = {F} := by
    ext D
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hi⟩
      exact (eq_of_subset_of_card_le hi (h.symm ▸ (hr D hm).2.2)).symm
    · rintro rfl
      have ht := eq_of_subset_of_card_le hs (h.symm ▸ (hr E he).2.2)
      exact ⟨ht.symm ▸ he,Subset.rfl⟩
  rw [←sum_filter,hk,sum_singleton]
  exact prod_le_prod (fun v _ => (hv v).le) fun v _ => hl v

theorem packing (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v) (hv : ∀ v, 0 < v' v)
    (hl : ∀ v, v' v ≤ w v) (hd : ∀ v, v' v * deg H W v' v ≤ w v) :
    Costly H w (Fragments.price v' H) := by
  refine lower hw ?_
  intro G hg
  let f (E F : Finset V) := if F ⊆ E then ∏ i ∈ E, v' i else 0
  have hf (E F : Finset V) : 0 ≤ f E F := by
    unfold f
    split
    · exact prod_nonneg (fun i _ => (hv i).le)
    · exact le_rfl
  have h (E : Finset V) (he : E ∈ H) : (∏ i ∈ E, v' i) ≤ ∑ F ∈ G, f E F := by
    obtain ⟨F,hm,hs⟩ := hg.1 E he
    simpa only [f,if_pos hs] using single_le_sum (f:=f E) (fun D _ => hf E D) hm
  apply le_trans (sum_le_sum h)
  rw [sum_comm]
  apply sum_le_sum
  intro F hm
  obtain ⟨hf',E,he,hs⟩ := hg.2 F hm
  exact weighted_test hr ho hv hl hd hf' he hs

theorem clip_cost (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i) :
    Costly H w (Fragments.price (clip H W w) H) :=
  packing hr ho hw (clip_pos hw H W) (clip_le hw H W) (row_budget hw H W)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
