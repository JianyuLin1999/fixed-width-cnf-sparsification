import ConfidenceExposure

/-!
# Recovering the first half of a sample from the union
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def early (w : V → ℝ) (t : ℝ) (v : V) := log (1 + exp (t * w v))

omit [DecidableEq V] in
theorem early_miss (w : V → ℝ) (t : ℝ) (v : V) :
    exp (-(1 * early w t v)) = exp (-(t * w v)) / (1 + exp (-(t * w v))) := by
  rw [one_mul,early,exp_neg,exp_log (by positivity),exp_neg]
  have := exp_pos (t * w v)
  field_simp
  ring

omit [DecidableEq V] in
theorem early_mass (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (v : V) :
    0 ≤ early w t v ∧ 1 ≤ 2 * (1 - exp (-(1 * early w t v))) := by
  constructor
  · exact log_nonneg (le_add_of_nonneg_right (exp_pos _).le)
  rw [early_miss]
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hw v).le))
  have hh : exp (-(t * w v)) / (1 + exp (-(t * w v))) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem split (W : Finset V) (w : V → ℝ) (t : ℝ)
    (f : Finset V → Finset V → ℝ) :
    mean W w (t+t) (fun U => mean U (early w t) 1 (f U)) =
    mean W w t (fun X => mean W w t (fun Y => f (X ∪ Y) X)) := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [mean,Profile.line]
  | @insert v W hv ih =>
    have hm (U : Finset V) (hu : U ⊆ W) :=
      insert_mean (show v ∉ U from fun h => hv (hu h)) (early w t) 1 (f (insert v U))
    simp only [insert_mean hv,insert_union,union_insert,insert_idem]
    rw [Profile.same hm w (t+t),Profile.linear,Profile.linear,Profile.linear]
    rw [ih f,ih (fun U X => f (insert v U) X),
      ih (fun U X => f (insert v U) (insert v X))]
    rw [early_miss,add_mul,neg_add,exp_add]
    have h : 0 < 1 + exp (-(t * w v)) := by positivity
    field_simp
    ring

end
end Flagship.Containers.Routing.Precision.Spectrum
