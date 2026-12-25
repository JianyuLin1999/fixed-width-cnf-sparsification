import JumpCenter

/-!
# The exact price of the first extra optimum at every rank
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
theorem onset_le (hm : 1 ≤ m) (hn : Feasible (m+1) T (m+2)) :
    1+1/(m:ℝ) ≤ T := by
  have h := lower (by omega : 1 ≤ m+1) hn
  push_cast at h
  have hp : 0 < (m:ℝ) := by positivity
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ hp]
  linarith

theorem exact_price (hm : 1 ≤ m) :
    threshold (m+1) (m+2) = 1 + 1/(m:ℝ) := by
  have hr : 2 ≤ m+1 := by omega
  obtain ⟨hT,hn⟩ := threshold_min hr (m+2)
  refine le_antisymm ((threshold_iff hr (by positivity) _).mpr (extra hm)) ?_
  exact onset_le hm ((criterion (by omega) hT (n:=m+1)).mp hn)

theorem first_plateau (hm : 1 ≤ m) (hT : 1 ≤ T) (ht : T < 1+1/(m:ℝ)) :
    index (m+1) T = m+1 := by
  have hr : 1 ≤ m+1 := by omega
  refine le_antisymm ?_ ((unit hr).trans (index_mono hr zero_le_one hT))
  by_contra! hn
  exact ht.not_ge (onset_le hm ((criterion hr (zero_le_one.trans hT) (n:=m+1)).mp hn))

theorem fraction (hm : 1 ≤ m) :
    ((m+1:ℕ):ℝ) * ((1+1/(m:ℝ))-1) = 1+1/(m:ℝ) := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem fraction_lt (hm : 2 ≤ m) : 1+1/(m:ℝ) < 2 := by
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  have hh : (1:ℝ)/m < 1 := (div_lt_one (by positivity)).mpr hp
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
