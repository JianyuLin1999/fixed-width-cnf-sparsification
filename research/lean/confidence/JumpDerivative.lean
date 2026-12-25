import JumpMix

/-!
# Differentiating the average one column at a time
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def speed (L : Finset I) (u : I → ℝ) (f : Finset I → ℝ) (t : ℝ) :=
  ∑ i ∈ L, mix (L.erase i) u (fun S => u i*f (insert i S) - f S) t

theorem speed_insert (hi : i₀ ∉ L) (u : I → ℝ) (f : Finset I → ℝ) (t : ℝ) :
    speed (insert i₀ L) u f t =
      (u i₀*mix L u (fun S => f (insert i₀ S)) t - mix L u f t) +
      ((1-t)*speed L u f t + t*u i₀*speed L u (fun S => f (insert i₀ S)) t) := by
  unfold speed
  rw [sum_insert hi,erase_insert hi]
  congr 1
  · unfold mix
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun S _ => by ring
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi' => ?_
  rw [erase_insert_of_ne (show i₀ ≠ i from fun h => hi (h ▸ hi')),
    mix_insert (show i₀ ∉ L.erase i from fun h => hi (mem_of_mem_erase h))]
  simp only [insert_comm i i₀]

theorem mix_deriv (L : Finset I) (u : I → ℝ) (f : Finset I → ℝ) (t : ℝ) :
    HasDerivAt (mix L u f) (speed L u f t) t := by
  induction L using Finset.induction_on generalizing f with
  | empty =>
    rw [show mix ∅ u f = (fun _ => f ∅) by funext x; exact mix_empty _ _ x]
    simpa only [speed,sum_empty] using hasDerivAt_const t (f ∅)
  | @insert i L hi ih =>
    rw [show mix (insert i L) u f = (fun y => _) from funext (mix_insert hi _ _),
      speed_insert hi]
    have h₁ := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).fun_mul (ih f)
    have h₂ := ((hasDerivAt_id' t).mul_const (u i)).fun_mul
      (ih (fun S => f (insert i S)))
    convert h₁.add h₂ using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)

theorem total_deriv (L : Finset I) (u : I → ℝ) (t : ℝ) :
    HasDerivAt (fun z => ∏ i ∈ L, (z*u i+(1-z)))
      (∑ i ∈ L, (u i-1)*∏ j ∈ L.erase i, (t*u j+(1-t))) t := by
  have h := mix_deriv L u (fun _ => 1) t
  have he : mix L u (fun _ => 1) = fun z => ∏ i ∈ L, (z*u i+(1-z)) := by
    funext z
    rw [mix_mul,one_mul]
  rw [he] at h
  simpa only [speed,mul_one,mix_mul] using h

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
