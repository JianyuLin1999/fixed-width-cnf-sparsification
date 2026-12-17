import TreeWindow

/-!
# Finite parameters witnessing failure below four thirds
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem large_rate (hβ : β < 4/3) (l : ℕ) :
    ∃ (r : ℕ) (x t : ℝ), l ≤ r ∧ 2 ≤ r ∧ β < x ∧ 0 < x ∧
      x * Real.log r < t ∧ rateCurve r t < x * Real.log r / 4 := by
  let x := (max β 1 + 4/3)/2
  have hx : 1 < x := by unfold x; linarith [le_max_right β (1:ℝ)]
  have hx' : x < 4/3 := by unfold x; linarith [max_lt hβ (by norm_num : (1:ℝ) < 4/3)]
  have hbx : β < x := by
    unfold x
    linarith [le_max_left β (1:ℝ)]
  let c := (x+(1+x/4))/2
  have hc : x < c := by unfold c; linarith
  have hc' : 0 < 1+x/4-c := by unfold c; linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (max (l:ℝ)
    (max 1 (Real.exp (Real.log 2/(1+x/4-c)))))
  obtain ⟨hl,hh⟩ := max_lt_iff.mp hr
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hh
  have hr' : 1 < r := by exact_mod_cast h₁
  have hp := Real.log_pos h₁
  have hlog := Real.log_lt_log (by positivity) h₂
  rw [Real.log_exp] at hlog
  have hh' := (div_lt_iff₀ hc').mp hlog
  refine ⟨r,x,c*Real.log r,by exact_mod_cast hl.le,by omega,hbx,by linarith,
    mul_lt_mul_of_pos_right hc hp,?_⟩
  apply lt_of_le_of_lt (rate_upper (by omega) (le_mul_of_one_le_left hp.le
    (show 1 ≤ c by linarith)))
  linarith

theorem sample_large_row (hr : 2 ≤ r) (hx : 0 < x) (ht : x * Real.log r < t) :
    ∃ m : ℕ, 4*r < m ∧ x*Real.log r < m * chance (t/m) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have ht₀ : 0 < t := (mul_pos hx hl).trans ht
  obtain ⟨m,hm⟩ := exists_nat_gt (max (4*(r:ℝ)) (x*Real.log r*t/(t-x*Real.log r)))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  have hm' : 4*r < m := by exact_mod_cast hm₁
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have he := (div_lt_iff₀ (sub_pos.mpr ht)).mp hm₂
  refine ⟨m,hm',lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (chance_lower (by positivity : 0 ≤ t/m)) hm₀.le)⟩
  field_simp
  linarith



end
end Flagship.Containers.Routing
