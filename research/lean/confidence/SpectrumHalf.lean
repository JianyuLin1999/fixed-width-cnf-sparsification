import SpectrumWitness

/-!
# Transferring a certificate to the first half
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

def left (H A : Graph V) (X : Finset V) := if Meets A X then okay H X else 0

omit [DecidableEq V] in
theorem okay_nn (H : Graph V) (X : Finset V) : 0 ≤ okay H X := by
  unfold okay; split <;> norm_num

theorem prob_left (H A : Graph V) (W : Finset V)
    (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hc : A.card ≤ n) :
    mean W w (t+t) (left H A) ≤ 2^n *
      mean W w t (fun X => if Meets A X then mean W w t
        (fun Y => okay H (X ∪ Y)) else 0) := by
  let f (U X : Finset V) := if Meets A X then okay H U else 0
  have hf (U X) : 0 ≤ f U X := by unfold f; split; exact okay_nn _ _; exact le_rfl
  have he (X : Finset V) (_ : X ⊆ W) :
      (if Meets A X then mean W w t (fun Y => okay H (X ∪ Y)) else 0) =
        mean W w t (fun Y => f (X ∪ Y) X) := by
    by_cases h : Meets A X <;> simp only [f,h,↓reduceIte,fixed]
  rw [Profile.same he w t,←split W w t f,←Profile.times]
  apply Profile.monotone (add_nonneg ht ht) (fun v _ => (hw v).le)
  intro U _
  have hn : 0 ≤ mean U (early w t) 1 (f U) := by
    rw [←fixed U (early w t) 1 0]
    exact Profile.monotone zero_le_one (fun v _ => (early_mass hw ht v).1)
      (fun X _ => hf U X)
  by_cases h : Meets A U ∧ Legal H U
  · obtain ⟨S,hs,hc',hm⟩ := witness h.1
    have ha (X : Finset V) (hx : S ⊆ X) : 1 ≤ f U X := by simp [f,hm.mono hx,okay,h.2]
    rw [left,if_pos h.1,okay,if_pos h.2]
    exact (see hw ht hs (hf U) ha).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hc'.trans hc)) hn)
  have hz : left H A U = 0 := by
    unfold left; split
    next h₀ => exact if_neg (fun hu => h ⟨h₀,hu⟩)
    rfl
  rw [hz]
  positivity

end
end Flagship.Containers.Routing.Precision.Spectrum
