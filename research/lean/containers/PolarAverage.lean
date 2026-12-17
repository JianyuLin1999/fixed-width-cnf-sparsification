import PolarHeads

/-!
# A derivative bound for a rule selected before seeing the sample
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

omit [DecidableEq V] in
theorem mean_add (W : Finset V) (a : ℝ) (f g : Finset V → ℝ) :
    law W a (fun X => f X + g X) = law W a f + law W a g := by
  simpa only [one_mul] using law_plus W a 1 f g

theorem arms_mean (hb : Based H W) (ha : 0 ≤ a) (v : V) :
    law W a (fun X => okay H X * law W a (fun R => fired (choices H X v) (insert v R))) ≤
    2 * law W a (stops H v) := by
  have h₁ := polar (arms_base hb v) (legal_down H) ha le_rfl
  rw [two_mul]
  refine le_trans (b := law W a (fun X => stops H v X +
    law W a (fun R => bit (enter (arms H v) (ok H) X R)))) ?_ ?_
  · refine law_mono ha fun X _ => ?_
    rw [← law_scale,← law_const W a (stops H v X),← mean_add]
    exact law_mono ha fun R _ => arms_begin H v X R
  · rw [mean_add]
    exact add_le_add le_rfl (h₁.trans (law_mono ha fun X _ => arms_end H v X))

omit [DecidableEq V] in
theorem choose_mean (hb : Based H W) (ha : 0 ≤ a) {g : Finset V → ℝ}
    (h : law W a (fun X => okay H X * g X) ≤ accept W a (Legal H) * b) :
    ∃ X, Legal H X ∧ g X ≤ b := by
  have he : Legal H ∅ := fun E hh hs =>
    (hb E hh).1.ne_empty (subset_empty.mp hs)
  by_contra! hc
  rw [accept,show testFn (Legal H) = okay H from rfl, mul_comm,← law_scale] at h
  apply not_lt_of_ge h
  rw [law,law]
  refine div_lt_div_of_pos_right (sum_lt_sum ?_ ?_) (by positivity)
  · intro X _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (odds_nonneg ha) _)
    by_cases hx : Legal H X
    · simpa [okay,hx] using (hc X hx).le
    · simp [okay,hx]
  · exact ⟨∅,by simp,by simpa [okay,he] using hc ∅ he⟩

theorem mean_pressure (hb : Based H W) (ha : 0 < a) :
    law W a (fun X => okay H X * pressure W a (choices H X)) ≤
    accept W a (Legal H) * (2 * instant H W a) := by
  have h (X : Finset V) : pressure W a (choices H X) =
      ∑ v ∈ W, law W a (fun R => fired (choices H X v) (insert v R)) :=
    law_sum W (fun v R => fired (choices H X v) (insert v R)) a W
  simp only [h,mul_sum]
  rw [law_sum W (fun v X => okay H X *
    law W a (fun R => fired (choices H X v) (insert v R)))]
  exact le_trans (sum_le_sum (s:=W) fun v _ => arms_mean hb ha.le v) (by
    rw [←mul_sum, instant_eq hb ha, mul_left_comm])

theorem exposed_derivative (hh : Exposed H) (hb : Based H W) (ha : 0 < a) :
    ∃ J, Points W H J ∧ pressure W a J ≤ 2 * instant H W a := by
  obtain ⟨X,hl,hp⟩ := choose_mean hb ha.le (mean_pressure hb ha)
  exact ⟨_,assigned hh hb hl,hp⟩

end Shadow

end
end Flagship.Containers.Routing
