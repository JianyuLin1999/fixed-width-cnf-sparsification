import JumpExposure

/-!
# The strict differential margin contributed by private mass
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
def slope (L : Finset I) (u : I → ℝ) (t : ℝ) :=
  ∑ i ∈ L, (u i-1)*area (L.erase i) u t

omit [DecidableEq I] in
theorem shield_deriv (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (shield a) (-a / (line a t)^2) t := by
  have h := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
  have hd : HasDerivAt (line a) (a-1) t := by
    convert ((hasDerivAt_id' t).mul_const a).add h using 1 <;> first | rfl | ring
  convert h.div hd (line_pos ha ht).ne' using 1 <;> first | rfl | (simp only [Pi.sub_apply,line]; ring)

theorem error_le {d : I → ℝ} (ha : 0 < a) (hu : ∀ i ∈ L, a ≤ u i)
    (hd : ∀ i ∈ L, 0 ≤ d i) (hs : ∑ i ∈ L, d i ≤ a)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ L, d i * area (L.erase i) u t) ≤ a * area L u t / line a t := by
  rw [le_div_iff₀ (line_pos ha ht),sum_mul]
  refine le_trans (b:=∑ i ∈ L, d i * area L u t) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hh : line a t ≤ line (u i) t :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hu _ hi) ht.1) _
    rw [←area_erase hi u t,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (area_pos (L:=L.erase i) (u:=u)
        (fun j hj => ha.trans_le (hu _ (mem_of_mem_erase hj))) ht).le) (hd _ hi)
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right hs (area_pos (fun i hi => ha.trans_le (hu i hi)) ht).le

theorem margin {d b : I → ℝ} (ha : 0 < a) (hu : ∀ i ∈ L, a ≤ u i)
    (hd : ∀ i ∈ L, 0 ≤ d i) (hs : ∑ i ∈ L, d i ≤ a)
    (hb : ∀ i ∈ L, b i = 1 - u i + d i) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    -a / (line a t)^2 * area L u t + shield a t * slope L u t <
      -(∑ i ∈ L, b i * (shield a t * area (L.erase i) u t)) := by
  have ht' := Set.Ioo_subset_Icc_self ht
  have hp := line_pos ha ht'
  have hA := area_pos (fun i hi => ha.trans_le (hu i hi)) ht'
  have ho := mul_le_mul_of_nonneg_left (error_le ha hu hd hs ht')
    (show 0 ≤ shield a t by exact div_nonneg (sub_nonneg.mpr ht.2.le) hp.le)
  have h₁ : shield a t * (a * area L u t / line a t) <
      a / (line a t)^2 * area L u t := by
    unfold shield
    field_simp
    linarith [ht.1]
  have he : (∑ i ∈ L, b i * (shield a t * area (L.erase i) u t)) =
      shield a t * (∑ i ∈ L, d i * area (L.erase i) u t) - shield a t * slope L u t := by
    unfold slope
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hb i hi]
    ring
  rw [he,neg_div]
  linarith only [ho,h₁]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
