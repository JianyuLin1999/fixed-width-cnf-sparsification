import SplitSpreadFreq
import SplitWidthMinimal

/-!
# The contribution of a single minor row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

variable {v₀ : V}

theorem Failure.freq_quarter (a : Failure W w f T J m)
    (hr : RowAt f J (omissions f J v₀))
    (hx : 2 ≤ extra W w f J (omissions f J v₀)) :
    freq f J v₀ ≤ 1/4 := by
  have hu := a.prior (by decide : 0 < 2) hr.sub.1 hr.ne
    (by simpa using left_drop (T:=T) hr hx)
  have hh : (4:ℝ)*(omissions f J v₀).card < J.card := by exact_mod_cast hu
  have hj : 0 < (J.card:ℝ) := a.labels
  rw [freq,div_le_iff₀ hj]
  linarith

theorem Failure.freq_product (a : Failure W w f T J m)
    (hr : RowAt f J (omissions f J v₀)) :
    extra W w f J (omissions f J v₀) * freq f J v₀ ≤ 2 := by
  let x := extra W w f J (omissions f J v₀)
  have hx : 1 ≤ x := a.fam.gain hr
  have hc := (a.fam.binary _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (left_drop (T:=T) hr (le_refl x)))
  have ht := (mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+x by linarith)).trans (basic hx)
  have hu := ht.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) a.cap.le)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_one] at hu
  have hj : 0 < (J.card:ℝ) := a.labels
  change x * (((omissions f J v₀).card:ℝ)/J.card) ≤ 2
  rw [←mul_div_assoc,div_le_iff₀ hj]
  linarith [a.many,Nat.cast_nonneg (α:=ℝ) (omissions f J v₀).card]

theorem Failure.minor_price (a : Failure W w f T J m)
    (hv : v₀ ∈ minor W f J) :
    extra W w f J (omissions f J v₀) * freq f J v₀ ≤
      5 * (1 - 2*freq f J v₀) := by
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hv
  have hr := (mem_filter.mp hl).2
  rcases le_total 2 (extra W w f J (omissions f J v₀)) with hx|hx
  · linarith [a.freq_product hr,a.freq_quarter hr hx]
  have hh : 12*((omissions f J v₀).card:ℝ) ≤ 5*J.card :=
    le_of_not_gt fun he => hn (mem_filter.mpr ⟨hl,he⟩)
  have hj : 0 < (J.card:ℝ) := a.labels
  have hf : freq f J v₀ ≤ 5/12 := by
    rw [freq,div_le_iff₀ hj]
    linarith
  have hf' : 0 ≤ freq f J v₀ := by unfold freq; positivity
  linarith [mul_le_mul_of_nonneg_right hx hf']

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
