import RowWindow

/-!
# The activation probability and avoidance of the single edge before cloning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


omit [DecidableEq V] in
theorem hit_sub (ha : 0 ≤ a) (h : H ⊆ G) (W : Finset V) :
    hit W a H ≤ hit W a G := by
  unfold hit
  apply sub_le_sub_left
  apply law_mono ha
  intro X _
  by_cases hh : Legal G X
  · have h' : Legal H X := fun E he => hh E (h he)
    simp [okay,h',hh]
  · rw [okay,if_neg hh,okay]
    split <;> norm_num

theorem single_charge (ha : 0 ≤ a) {J : V → Graph V} (hj : Points W {W} J) :
    chance a ^ W.card ≤ charge W a J := by
  obtain ⟨v,hv,hm⟩ := hj.1 W (mem_singleton_self _)
  rw [charge_eq,←sure_edge (Subset.rfl : W ⊆ W)]
  exact (hit_sub ha (singleton_subset_iff.mpr hm) W).trans
    (single_le_sum (fun _ _ => hit_nonneg ha W _) hv)

theorem single_pressure (hr : 2 ≤ W.card) {J : V → Graph V} (hj : Points W {W} J) :
    1/9 ≤ pressure W (Real.log W.card) J := by
  have ha : 0 < Real.log W.card := Real.log_pos (by exact_mod_cast hr)
  have hh := (one_missing hr).1.trans (single_charge ha.le hj)
  rw [pressure_cost _ hj] at hh
  have hp : 0 < pressure W (Real.log W.card) J :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hh) (chance_pos ha).le
  exact hh.trans (mul_le_of_le_one_left hp.le (by unfold chance; linarith [Real.exp_pos (-Real.log W.card)]))

theorem single_loss (hr : 2 ≤ W.card) :
    loss (odds (Real.log W.card)) {W} W ≤ 1 := by
  have ha : 0 < Real.log W.card := Real.log_pos (by exact_mod_cast hr)
  have he : ∀ E ∈ ({W} : Graph V), E.Nonempty := by
    simpa using (card_pos.mp (by omega : 0 < W.card))
  obtain ⟨_,hl⟩ := log_okay he ha.le W
  have hh := (one_missing hr).2
  rw [←sure_edge (Subset.rfl : W ⊆ W),hit] at hh
  have hp : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have ht := Real.log_le_log (Real.exp_pos (-1)) (hp.trans
    (by linarith : 1/2 ≤ law W (Real.log W.card) (okay {W})))
  rw [Real.log_exp,hl] at ht
  linarith



end
end Flagship.Containers.Routing
