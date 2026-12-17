import LiftingAlerts

/-!
# The optimum pressure scales exactly under replacing all vertices by clones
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

def AffordableHead (W : Finset V) (H : Graph V) (a x : ℝ) : Prop :=
  ∃ J, Points W H J ∧ pressure W a J ≤ x

theorem fall_back (hm : 0 < m) (ha : 0 ≤ a)
    (hk : Points (W ×ˢ univ) (blow H m) K) :
    ∃ J, Points W H J ∧ m * pressure W (m*a) J ≤ pressure (W ×ˢ univ) a K := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have ht : (univ : Finset (V → Fin m)).Nonempty := ⟨0,mem_univ _⟩
  obtain ⟨t,_,hu⟩ := exists_le_of_sum_le ht (pressure_project ha W H K)
  exact ⟨_,select_row hk t,hu⟩

/-- Equivalence for every proposed budget, so neither direction loses a constant. -/
theorem clone_pressure (hm : 0 < m) (ha : 0 ≤ a) (W : Finset V) (H : Graph V) (x : ℝ) :
    AffordableHead (W ×ˢ univ) (blow H m) a (m*x) ↔ AffordableHead W H (m*a) x := by
  constructor
  · rintro ⟨K,hk,hu⟩
    obtain ⟨J,hj,hh⟩ := fall_back hm ha hk
    exact ⟨J,hj,le_of_mul_le_mul_left (hh.trans hu) (by positivity)⟩
  · rintro ⟨J,hj,hh⟩
    refine ⟨_,lift_points m hj,?_⟩
    rw [lift_pressure hm hj]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem restore_heads (hm : 0 < m) (ha : 0 < a)
    (h : HeadBound (V × Fin m) r (a/m) d b) :
    ∀ (W : Finset V) (H : Graph V), ranked H W r →
      ∃ J, Points W H J ∧ (m * chance (a/m)) * pressure W a J ≤ b * loss (odds (d*a)) H W := by
  intro W H hr
  obtain ⟨K,hk,hb⟩ := h (W ×ˢ univ) (blow H m) (fun _ he => within he hr)
  rw [pressure_cost _ hk,←mul_div_assoc] at hb
  unfold odds at hb
  rw [preserve hm] at hb
  have ha' : 0 ≤ a/m := by positivity
  obtain ⟨J,hj,hu⟩ := fall_back hm ha' hk
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at hu
  refine ⟨J,hj,?_⟩
  rw [mul_comm (m:ℝ),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (chance_nn ha')).trans hb



end
end Flagship.Containers.Routing
