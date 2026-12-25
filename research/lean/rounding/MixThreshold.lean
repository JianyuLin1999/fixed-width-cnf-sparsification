import MixSlope

/-!
# Discarding less than unit weight at a coordinate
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

variable {g f : I → ℝ}

theorem exceptional (ha : ∀ i ∈ J, 0 ≤ a i) (hg : ∀ i ∈ J, 0 ≤ g i)
    (hd : (∑ i ∈ J, a i * g i) = b) :
    (∑ i ∈ J with b < g i, a i) < 1 := by
  let B := J.filter (fun i => b < g i)
  have hb : 0 ≤ b := hd ▸ sum_nonneg fun i hi => mul_nonneg (ha i hi) (hg i hi)
  by_contra! hh
  have hn : B.Nonempty := by
    by_contra! he
    change 1 ≤ ∑ i ∈ B, a i at hh
    norm_num [he] at hh
  obtain ⟨i,hi,hm⟩ := B.exists_min_image g hn
  have hu : B ⊆ J := filter_subset _ _
  have hi' := (mem_filter.mp hi).2
  have h₁ : (∑ j ∈ B, a j) * g i ≤ ∑ j ∈ J, a j * g j := by
    rw [sum_mul]
    exact (sum_le_sum (s:=B) (fun j hj => mul_le_mul_of_nonneg_left (hm j hj)
      (ha j (hu hj)))).trans (sum_le_sum_of_subset_of_nonneg hu fun j hj _ =>
        mul_nonneg (ha j hj) (hg j hj))
  rw [hd] at h₁
  exact hi'.not_ge ((le_mul_of_one_le_left (hb.trans hi'.le) hh).trans h₁)

theorem threshold (ht : 0 < t) (hu : t < 1) (hb : 0 ≤ b)
    (hl : 1-t < exp (-b)) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ 1-t+t*y = exp (-b) ∧
      ∀ x : ℝ, 0 ≤ x → increment t x ≤ b → y ≤ x := by
  let y := (exp (-b)-(1-t))/t
  have he : 1-t+t*y = exp (-b) := by
    unfold y
    rw [mul_div_cancel₀ _ ht.ne']
    ring
  refine ⟨y,div_pos (by linarith) ht,?_,he,?_⟩
  · have hx := exp_le_one_iff.mpr (neg_nonpos.mpr hb)
    exact (mul_le_mul_iff_right₀ ht).mp (by linarith)
  intro x hx hi
  unfold increment at hi
  have h := exp_le_exp.mpr (show -b ≤ log (1-t+t*x) by linarith)
  rw [exp_log (by nlinarith)] at h
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith)

end
end Flagship.Containers.Routing.Rounding.Mixture
