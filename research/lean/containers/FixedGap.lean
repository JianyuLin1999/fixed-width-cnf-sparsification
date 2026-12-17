import FewEdits

/-!
# A logarithmic separation at equal intensity on a complete transversal family
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

variable [Fintype V]

theorem row_fixed (hr : 2 ≤ r) (hw : W.card = r)
    {J : V × Fin r → Graph (V × Fin r)} (hj : Points (W ×ˢ univ) (blow {W} r) J) :
    Real.log r / 18 ≤ charge (W ×ˢ univ) (window r) J := by
  obtain ⟨ha,_,he⟩ := window_facts hr
  obtain ⟨K,hk,hu⟩ := fall_back (by omega : 0 < r) ha.le hj
  rw [he] at hu
  have hl := single_pressure (by omega : 2 ≤ W.card) hk
  rw [hw] at hl
  rw [pressure_cost _ hj]
  calc
    _ = (Real.log r/2)*(1/9) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (window_bill hr) (by norm_num : (0:ℝ) ≤ 1/9)
    _ = chance (window r)*(r*(1/9)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)).trans hu)
      (chance_nn ha.le)

theorem row_loss (hr : 2 ≤ r) (hw : W.card = r) :
    loss (odds (window r)) (blow {W} r) (W ×ˢ univ) ≤ 1 := by
  have h := single_loss (by omega : 2 ≤ W.card)
  rw [hw] at h
  rw [odds,window, preserve (by omega : 0 < r)]
  exact h

theorem row_rank (hr : 2 ≤ r) (hw : W.card = r) :
    ranked (blow {W} r) (W ×ˢ univ) r := by
  intro D hd
  refine within hd ?_
  intro E he
  rw [mem_singleton.mp he]
  exact ⟨card_pos.mp (by omega),Subset.rfl,hw.le⟩

omit [Fintype V] in
theorem equal_rate_gap (hr : 2 ≤ r) :
    ∃ (W : Finset (Fin r × Fin r)) (H : Graph (Fin r × Fin r)),
    ranked H W r ∧
    loss (odds (window r)) H W ≤ 1 ∧ law W (window r) (edits H) ≤ 2 ∧
    ∀ J, Points W H J → Real.log r / 18 ≤ charge W (window r) J := by
  have hw : (univ : Finset (Fin r)).card = r := by simp
  exact ⟨_,_,row_rank hr hw,row_loss hr hw,row_adaptive hr hw, fun _ => row_fixed hr hw⟩

theorem no_equal_price {b : ℝ} (hb : 0 ≤ b) :
    ∃ r : ℕ, 2 ≤ r ∧
      ¬ HeadBound (Fin r × Fin r) r (window r) 1 b ∧
      ¬ Advance (Fin r × Fin r) r (window r) 1 b := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max (Real.exp (36*b)) 2)
  obtain ⟨he,hr⟩ := max_lt_iff.mp hr
  have hr' : 2 ≤ r := (by exact_mod_cast hr : 2 < r).le
  have hL := Real.log_lt_log (Real.exp_pos _) he
  rw [Real.log_exp] at hL
  obtain ⟨W,H,hR,hl,hm,hc⟩ := equal_rate_gap hr'
  refine ⟨r,hr',?_,?_⟩
  · intro h
    obtain ⟨J,hj,hu⟩ := h W H hR
    rw [one_mul] at hu
    linarith [mul_le_mul_of_nonneg_left hl hb,hc J hj]
  · intro h
    obtain ⟨J,hj,hu⟩ := h W H hR
    rw [one_mul] at hu
    linarith [mul_le_mul_of_nonneg_left hm hb,hc J hj]



end
end Flagship.Containers.Routing
