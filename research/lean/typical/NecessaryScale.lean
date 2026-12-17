import BelowScale

/-!
# Any nonvanishing saving requires the full order of the integer budget
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
open Trim Face Escape
variable {δ ξ ε α : ℝ} {M N : ℕ} {W : Dictionary n}
variable {c : ℝ}
open Buckets
variable {err : ℕ → ℝ} {pieces : ℕ → ℕ}


theorem necessary (hb : 1 < b) (hb' : b ≤ 2)
    (hs : AtMost 2 b err) (hd : d < previous m b) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ → ℕ, Upper 2 M err d →
      ∀ᶠ n in atTop, c < Buckets.norm m n (M n) := by
  let ε := (previous m b-d)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hd)
  obtain ⟨c,hc,h⟩ := left_barrier m hb hb' hs he
  refine ⟨c,hc,?_⟩
  intro M hM
  obtain ⟨D,η,_,ht,hD,hP⟩ := hM
  let N := fun n => if Buckets.norm m n (M n) ≤ c then M n else 0
  have hl : ∀ᶠ n in atTop, Buckets.norm m n (N n) ≤ c := by
    apply Eventually.of_forall
    intro n
    unfold N
    split
    · assumption
    simpa [Buckets.norm] using hc.le
  have hd' : ∀ᶠ n : ℕ in atTop,
      ((D n).card:ℝ) ≤ (2:ℝ)^((previous m b-ε)*n.choose 2) := by
    filter_upwards [ht.eventually_lt_const he,hD] with n hη hd
    apply hd.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by unfold ε at *;linarith) (by positivity)
  have ht' := h N hl D hd'
  filter_upwards [ht'.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hP.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hlo hhi
  by_contra! hh
  have heq : N n = M n := if_pos hh
  rw [heq] at hlo
  exact (lt_asymm hlo hhi)

theorem strict_jump (m : ℕ) (hb : 1 < b) : ratio (m+1)^2 < previous m b := by
  have hc : (1:ℝ)/4 < FirstWindow.cap b := by
    rw [← FirstWindow.quarter (zero_lt_one.trans hb),FirstWindow.cap_coefficient,
      FirstWindow.coefficient_zero,FirstWindow.coefficient_zero,Real.exp_lt_exp]
    have h : Real.log 2/b < b*Real.log 2/b := div_lt_div_of_pos_right
      (lt_mul_of_one_lt_left log2_pos hb) (zero_lt_one.trans hb)
    linarith
  have hp := mul_lt_mul_of_pos_left hc (pow_pos (ratio_pos m) 2)
  rw [previous]
  apply lt_of_eq_of_lt _ hp
  unfold ratio
  rw [pow_succ]
  ring_nf

theorem plateau_needs (m : ℕ) (hb : 1 < b) (hb' : b ≤ 2) (hs : AtMost 2 b err) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ → ℕ, Upper 2 M err (ratio (m+1)^2) →
      ∀ᶠ n in atTop, c < Buckets.norm m n (M n) :=
  necessary hb hb' hs (strict_jump m hb)

theorem second_jump :
    Sharp 2 (slow 1) (fun _ => 0) (1/8) ∧
      ∀ c : ℝ, 1/4 < c → Sharp 2 (pieceCount 1 c) (fun _ => 0) (1/16) := by
  refine ⟨?_,fun _ hc => Buckets.second_quarter hc⟩
  have ht := sharp_slow 1
  norm_num [ratio] at ht ⊢
  exact ht

end
end Typical.Links
