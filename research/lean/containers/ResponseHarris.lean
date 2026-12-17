import ResponseLaw

/-!
# Independence conditioning decreases monotone observables
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {ι : Type*} {L : ι → Finset V} {D : Finset ι} {σ : Finset ι → Prop}
  {Q : ι → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {α : Type*} {f g : Finset V → ℝ} {A : Finset V → α}

private theorem split_covariance {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ}
    (hp : 0 ≤ p) (ht : p ≤ 1) (hx : x₁ ≤ x₀) (hy : y₀ ≤ y₁)
    (h₀ : z₀ ≤ x₀ * y₀) (h₁ : z₁ ≤ x₁ * y₁) :
    (1-p)*z₀+p*z₁ ≤ ((1-p)*x₀+p*x₁)*((1-p)*y₀+p*y₁) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht))
    (mul_le_mul_of_nonneg_left h₁ hp)).trans ?_
  linarith [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr ht))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

omit [DecidableEq V] in
theorem law_negative (ha : 0 ≤ a) (hf : Antitone f) (hg : Monotone g)
    (W : Finset V) :
    law W a (fun X => f X * g X) ≤ law W a f * law W a g := by
  classical
  induction W using Finset.induction_on generalizing f g with
  | empty => simp [law,op]
  | @insert v W hv ih =>
    rw [law_insert hv,law_insert hv,law_insert hv]
    have hu : chance a ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    refine split_covariance (chance_nn ha) hu ?_ ?_ (ih hf hg)
      (ih (f:=fun X => f (insert v X)) (g:=fun X => g (insert v X)) ?_ ?_)
    · exact law_mono ha fun X _ => hf (subset_insert _ _)
    · exact law_mono ha fun X _ => hg (subset_insert _ _)
    · exact fun _ _ h => hf (insert_subset_insert v h)
    · exact fun _ _ h => hg (insert_subset_insert v h)

omit [DecidableEq V] in
theorem saving_nonneg (ha : 0 ≤ a) (hp : ∀ {X Y}, X ⊆ Y → P Y → P X)
    (hf : Monotone f) (W : Finset V) : 0 ≤ saving W a P f :=
  sub_nonneg.mpr (law_negative ha (test_reverse hp) hf W)

omit [DecidableEq V] in
theorem saving_sub (W : Finset V) (a : ℝ) (P : Finset V → Prop)
    (f g : Finset V → ℝ) :
    saving W a P (fun X => f X - g X) = saving W a P f - saving W a P g := by
  simp only [saving,mul_sub,law_sub']
  ring


end
end Flagship.Containers.Routing
