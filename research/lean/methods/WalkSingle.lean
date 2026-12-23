import WalkTransition

/-!
# Finite lower bounds for one base edge from the smallest live count
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Single
variable {j : ℕ}

theorem passing (j i : ℕ) : passes j i = if j < i then 1 else 0 := by
  unfold passes small
  split <;> split <;> norm_num
  all_goals norm_cast at *;omega

theorem indicator (V : Type*) [Fintype V] (b : V → ℕ) (j : ℕ) :
    (∏ v, passes j (b v)) = if ∀ v, j < b v then 1 else 0 := by
  split
  next h => exact prod_eq_one fun v _ => by rw [passing,if_pos (h v)]
  next h =>
    push Not at h
    obtain ⟨v,hv⟩ := h
    exact prod_eq_zero (mem_univ v) (by rw [passing,if_neg (not_lt.mpr hv)])

variable [Fintype V] [Nonempty V]

theorem point_lower (hm : 0 < m) (hy : 0 ≤ y) (hp : 1 ≤ y*(j+1:ℝ))
    (Z : Finset (V × Fin m)) :
    y*(j+1:ℝ) * (∏ v, passes j (counts Z v)) ≤ τ y (induced (blow {univ} m) Z) := by
  have h : ranked ({univ} : Graph V) univ (Fintype.card V) := by simp [ranked]
  rw [indicator]
  split
  next hg =>
    rw [mul_one,compression h hm hy]
    let w := quote y Z
    have hl (v : V) : y*(j+1:ℝ) ≤ w v :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show j+1 ≤ (fibre Z v).card from hg v)) hy
    have hw : ∀ i, 0 ≤ w i := fun i => zero_le_one.trans (hp.trans (hl i))
    obtain ⟨v,-,hc⟩ := Walk.split h hw (mem_singleton_self univ) (fun i _ => hp.trans (hl i))
    have hh : cut ({univ} : Graph V) v = ∅ := by ext F; simp [in_cut];rintro rfl;exact mem_univ _
    rw [hh,value_empty,add_zero] at hc
    exact (hl v).trans hc
  rw [mul_zero]
  have hj : ranked (blow ({univ} : Graph V) m) univ (Fintype.card V) := fun E he =>
    by simpa only [univ_product_univ] using within he h
  exact cost_nn (rank_inside hj Z).base hy

omit [Nonempty V] in
theorem avg_pass (m j : ℕ) :
    (law (univ : Finset (V × Fin m)) (log 2) fun Z => ∏ v, passes j (counts Z v)) =
      (1-rare m j)^(Fintype.card V) := by
  simpa only [counts,passes_eq,univ_product_univ,card_univ] using
    independent (univ : Finset V) m (passes j)

omit [Fintype V] [Nonempty V] [DecidableEq V] in
theorem lower (hm : 0 < m) (hr : 0 < r) (j : ℕ) :
    (j+1:ℝ)*(1-rare m j)^r ≤ capacity m r := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  apply budget_lower hm hr
  intro hx
  let y := 1/((j+1:ℝ)*(1-rare m j)^r)
  have he : y * ((j+1:ℝ)*(1-rare m j)^r) = 1 := one_div_mul_cancel hx.ne'
  have hp : 1 ≤ y*(j+1:ℝ) := by
    conv_lhs => rw [←he,←mul_assoc]
    exact mul_le_of_le_one_right (show 0 ≤ y*(j+1:ℝ) by unfold y;positivity)
      (pow_le_one₀ (sub_nonneg.mpr (rare_bounds _ _).2) (sub_le_self _ (rare_bounds _ _).1))
  have hh := law_mono (W := (univ : Finset (Fin r × Fin m))) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (fun Z _ => point_lower (y:=y) hm (by unfold y;positivity) hp Z)
  rw [law_scale,avg_pass,Fintype.card_fin,mul_assoc,he] at hh
  exact hh

end Single

end
end Flagship.Containers.Routing.Half.Walk
