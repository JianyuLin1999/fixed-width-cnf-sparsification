import ScaledCoordinate

/-!
# Bounding the mean distance at a lower intensity
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

theorem scaled_moment (ha : 0 ≤ a) (hb' : 0 ≤ b) {f : Finset V → ℝ} (hf : UnitSteps f)
    (W : Finset V) : law W ((b+1)*a) (fun X => Real.exp (-(b*f X))) ≤ Real.exp (-(b*law W a f)) := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [law,op]
  | @insert v W hv ih =>
    have hg : UnitSteps (fun X => f (insert v X)) := by
      intro X u
      simp only [insert_comm v u]
      exact hf (insert v X) u
    have hl := law_mono (W:=W) (f:=f) (g:=fun X => f (insert v X)) ha
      (fun X _ => (hf X v).1)
    have hu := law_mono (W:=W) (f:=fun X => f (insert v X)) (g:=fun X => f X + 1*1)
      ha (fun X _ => by simpa using (hf X v).2)
    rw [law_plus _ _ _ f (fun _ => 1),law_const,mul_one] at hu
    rw [law_insert hv,law_insert hv]
    have hp : 0 ≤ 1-chance ((b+1)*a) := by rw [chance,sub_sub_cancel]; positivity
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih hf) hp)
      (mul_le_mul_of_nonneg_left (ih hg) (chance_nn (by positivity)))).trans
      (scaled_coordinate ha hb' hl hu)

theorem scaled_bound (ha : 0 ≤ a) (hb' : 0 ≤ b) (hb : Based H W)
    {f : Finset V → ℝ} (hf : UnitSteps f) (h₀ : ∀ X, Legal H X → f X = 0) :
    b*law W a f ≤ loss (odds ((b+1)*a)) H W := by
  have hi : 0 ≤ (b+1)*a := by positivity
  obtain ⟨hp,he⟩ := log_okay (fun E he => (hb E he).1) hi W
  have ht : law W ((b+1)*a) (okay H) ≤ law W ((b+1)*a) (fun X => Real.exp (-(b*f X))) := by
    refine law_mono hi fun X _ => ?_
    by_cases hl : Legal H X
    · rw [okay,if_pos hl,h₀ _ hl,mul_zero,neg_zero,Real.exp_zero]
    · rw [okay,if_neg hl]; positivity
  have hh := Real.log_le_log hp (ht.trans (scaled_moment ha hb' hf W))
  rw [he,Real.log_exp] at hh
  linarith



theorem scaled_loss (ha : 0 ≤ a) (hb' : 0 ≤ b) (hb : Based H W) :
    b * law W a (edits H) ≤ loss (odds ((b+1)*a)) H W :=
  scaled_bound ha hb' hb (clean_steps hb) fun _ => clean_eq_zero



end
end Flagship.Containers.Routing
