import MixWords
import MixVariance

/-!
# The average distance to every nonempty independent set
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable [NeZero r]
variable {E X : Finset (Word r m)}

theorem distance_function (hh : free (family r m k) X) (hx : X.Nonempty) :
    ∃ d : Word r m → ℝ, (∀ x y, d x ≤ d y + hammingDist x y) ∧
      (∀ x ∈ X, d x = 0) ∧ (∀ x, (k:ℝ) ≤ ∑ i : Fin r, d (rotate i x)) := by
  choose f hf hm using fun z : Word r m => X.exists_min_image (hammingDist z) hx
  refine ⟨fun z => hammingDist z (f z),?_,?_,?_⟩ <;> dsimp only
  · intro x y
    have hu := (hm x (f y) (hf y)).trans (hammingDist_triangle x y (f y))
    rw [add_comm] at hu
    exact_mod_cast hu
  · intro x h
    have hu := hm x x h
    rw [hammingDist_self] at hu
    exact_mod_cast Nat.eq_zero_of_le_zero hu
  intro z
  exact_mod_cast (transport hh z (fun i => f (rotate i z)) (fun i => hf _)).le

theorem average_distance {d : Word r m → ℝ}
    (h : ∀ x, (k:ℝ) ≤ ∑ i : Fin r, d (rotate i x)) :
    (k:ℝ) ≤ r * Dual.avg d := by
  have hs := Dual.avg_mono (f:=fun _ : Word r m => (k:ℝ)) h
  rw [average_const] at hs
  refine hs.trans (le_of_eq ?_)
  unfold Dual.avg
  rw [sum_comm,←mul_div_assoc]
  simp_rw [Equiv.sum_comp (rotate _) d]
  simp

end
end Flagship.Containers.Routing.Rounding.Mixture
