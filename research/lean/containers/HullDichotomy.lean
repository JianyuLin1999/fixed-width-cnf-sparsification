import HullSandwich

/-!
# An unbounded gap at every fixed enlargement of the price parameter
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}

namespace Private
variable {s : ℕ}


theorem difference {A : Graph (Vtx s)} (hs : 64 ≤ s) (ha : Covers A (family s)) :
    fee s / 16 ≤ Real.log (ordinary A (2*fee s)) - Real.log (ordinary A (fee s)) := by
  have hs₀ : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hp : 0 < fee s := by unfold fee;positivity
  have hp' : fee s ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hs₀)
  have hl (x : ℝ) (hx : 0 ≤ x) : 0 < ordinary A x := by
    rw [←constant]
    exact lt_of_lt_of_le zero_lt_one (poly_one (fun _ => hx) _)
  have h₁ := hl _ hp.le
  have h₂ := barrier hs ha
  have h₃ : 1 + fee s / 4 ≤ ordinary A (fee s) :=
    by linarith [Real.log_le_sub_one_of_pos h₁]
  rw [←Real.log_div (hl _ (by positivity)).ne' h₁.ne']
  have h₄ : 1 + fee s / 8 ≤ ordinary A (2*fee s) / ordinary A (fee s) := by
    rw [le_div_iff₀ h₁]
    linarith [increase hp.le A,
      mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ 1-fee s/8),
      mul_le_mul_of_nonneg_left hp' hp.le]
  refine le_trans ?_ (Real.log_le_log (by positivity) h₄)
  linarith [half_log (by positivity : 0 ≤ fee s/8) (by linarith)]

theorem no_reverse (K C : ℝ) (M : ℕ) :
    ∃ s : ℕ, M ≤ s ∧ 64 ≤ s ∧ ∀ A : Graph (Vtx s), Covers A (family s) →
      C * price (fun _ => K*fee s) (family s) <
        Real.log (ordinary A (2*fee s)) - Real.log (ordinary A (fee s)) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (max (max (M:ℝ) 64) (16*C*K^3))
  obtain ⟨hs₂,hs₁⟩ := max_lt_iff.mp hs
  obtain ⟨hm,hs₀⟩ := max_lt_iff.mp hs₂
  have hs' : 64 ≤ s := by exact_mod_cast hs₀.le
  have hp : 0 < (s:ℝ) := by linarith
  refine ⟨s,by exact_mod_cast hm.le,hs',fun A ha => lt_of_lt_of_le ?_ (difference hs' ha)⟩
  rw [cost,fee]
  field_simp
  linarith


end Private

end Growth
end
end Flagship.Containers.Fragments
