import SpectrumThreshold
import SpectrumOffer

/-!
# A multilinear average over the columns already inspected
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
def mix (L : Finset I) (u : I → ℝ) (f : Finset I → ℝ) (t : ℝ) :=
  ∑ S ∈ L.powerset, ((∏ i ∈ S, t*u i) * ∏ _i ∈ L \ S, (1-t)) * f S

theorem mix_empty (u : I → ℝ) (f : Finset I → ℝ) (t : ℝ) :
    mix ∅ u f t = f ∅ := by simp [mix]

theorem mix_insert (hi : i₀ ∉ L) (u : I → ℝ) (f : Finset I → ℝ) (t : ℝ) :
    mix (insert i₀ L) u f t = (1-t)*mix L u f t +
      t*u i₀*mix L u (fun S => f (insert i₀ S)) t := by
  unfold mix
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hn : i₀ ∉ S := fun h => hi (mem_powerset.mp hS h)
    have he : insert i₀ L \ S = insert i₀ (L \ S) := by
      ext j
      by_cases hj : j = i₀
      · subst j
        simp [hn]
      simp [hj]
    rw [he,prod_insert (show i₀ ∉ L \ S from fun h => hi (mem_sdiff.mp h).1)]
    ring
  refine sum_congr rfl fun S hS => ?_
  have hn : i₀ ∉ S := fun h => hi (mem_powerset.mp hS h)
  have he : insert i₀ L \ insert i₀ S = L \ S := by
    ext j
    by_cases hj : j = i₀
    · subst j
      simp [hi]
    simp [hj]
  rw [he,prod_insert hn]
  ring

theorem mix_zero (L : Finset I) (u : I → ℝ) (f : Finset I → ℝ) :
    mix L u f 0 = f ∅ := by
  induction L using Finset.induction_on with
  | empty => exact mix_empty _ _ _
  | @insert i L hi ih => simp [mix_insert hi,ih]

theorem mix_one (L : Finset I) (u : I → ℝ) (f : Finset I → ℝ) :
    mix L u f 1 = (∏ i ∈ L, u i) * f L := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [mix_empty]
  | @insert i L hi ih => simp [mix_insert hi,ih,prod_insert hi,mul_assoc]

theorem mix_mono (hu : ∀ i ∈ L, 0 ≤ u i) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ S ⊆ L, f S ≤ g S) : mix L u f t ≤ mix L u g t := by
  refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp hS)) ?_
  exact mul_nonneg (prod_nonneg fun i hi =>
    mul_nonneg ht.1 (hu i (mem_powerset.mp hS hi)))
    (prod_nonneg fun _ _ => sub_nonneg.mpr ht.2)

theorem mix_mul (L : Finset I) (u : I → ℝ) (c t : ℝ) :
    mix L u (fun _ => c) t = c * ∏ i ∈ L, (t*u i+(1-t)) := by
  unfold mix
  rw [prod_add (fun i => t*u i) (fun _ => 1-t),←sum_mul,mul_comm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
