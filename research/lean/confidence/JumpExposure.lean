import JumpMix

/-!
# Exposure of the first shared vertex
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
def line (a t : ℝ) := t*a+(1-t)

def shield (a t : ℝ) := (1-t) / line a t

def area (L : Finset I) (u : I → ℝ) (t : ℝ) := ∏ i ∈ L, line (u i) t

omit [DecidableEq I] in
theorem line_pos (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < line a t := by
  unfold line
  rcases ht.2.eq_or_lt with rfl|h
  · simpa using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht.1 ha.le) (by linarith)

omit [DecidableEq I] in
theorem area_pos (hu : ∀ i ∈ L, 0 < u i) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < area L u t := prod_pos fun i hi => line_pos (hu i hi) ht

theorem area_erase (hi : i₀ ∈ L) (u : I → ℝ) (t : ℝ) :
    area (L.erase i₀) u t * line (u i₀) t = area L u t :=
  prod_erase_mul _ _ hi

theorem mix_absent (hi : i₀ ∈ L) (u : I → ℝ) (w t : ℝ) :
    mix L u (fun S => if i₀ ∈ S then 0 else w) t =
    (1-t)*(w*area (L.erase i₀) u t) := by
  conv_lhs => rw [←insert_erase hi]
  rw [mix_insert (notMem_erase _ _)]
  have he : mix (L.erase i₀) u (fun S => if i₀ ∈ S then 0 else w) t =
      mix (L.erase i₀) u (fun _ => w) t := by
    refine sum_congr rfl fun S hS => ?_
    simp only [if_neg (show i₀ ∉ S from fun h => notMem_erase _ _ (mem_powerset.mp hS h))]
  rw [he,mix_mul]
  simp [area,line,mix_mul]

theorem absent_le (ha : 0 < a) (hu : ∀ i ∈ L, a ≤ u i) (hi : i₀ ∈ L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    mix L u (fun S => if i₀ ∈ S then 0 else b) t ≤
      b * (shield a t * area L u t) := by
  rw [mix_absent hi,←area_erase hi,shield]
  have hh : line a t ≤ line (u i₀) t :=
    add_le_add_left (mul_le_mul_of_nonneg_left (hu _ hi) ht.1) _
  have hA := area_pos (u := u) (L:=L.erase i₀)
    (fun i h => ha.trans_le (hu i (mem_of_mem_erase h))) ht
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (sub_nonneg.mpr ht.2) hb)
  field_simp [line_pos ha ht]
  exact hh'

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
