import HullCases

/-!
# At rank three even optimization over every cover leaves an unbounded gap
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


theorem half_log (hp : 0 ≤ p) (hp' : p ≤ 1) : p/2 ≤ Real.log (1+p) := by
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

theorem phase (x y : ℝ) (hx : 64 ≤ x) (hy : x^6/2 ≤ y) :
    1 ≤ (2*x^3)*Real.log (1/x^6) + y*x^5*Real.log (1+1/x^6) := by
  have hx₀ : 0 < x := by linarith
  have he : 1/x^6 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  have h₁ := mul_le_mul hy (half_log (by positivity) he) (by positivity) ((by positivity : 0 ≤ x^6/2).trans hy)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ x^5 by positivity)
  rw [show x^5*(x^6/2 * (1/x^6/2)) = x^5/4 by field_simp;norm_num] at h₂
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx₀) (by positivity : 0 ≤ x^3)
  rw [one_div,Real.log_inv,Real.log_pow,Nat.cast_ofNat]
  rw [one_div] at h₂
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x^4),
    show 1 ≤ x^4 from one_le_pow₀ (by linarith),show 0 ≤ x^3 by positivity]

theorem barrier {A : Graph (Vtx s)} (hs : 64 ≤ s) (ha : Covers A (family s)) :
    fee s / 4 ≤ Real.log (ordinary A (fee s)) := by
  let p := fee s
  have hs' : 64 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : 0 < (s:ℝ) := by linarith
  have hp : 0 < p := by unfold p fee;positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  rcases le_total ((s:ℝ)^6/2) ((hard A).card:ℝ) with h|h
  · have he := Real.log_le_log (by positivity) (few ha hp hp')
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at he
    push_cast at he
    refine (le_trans (by linarith : p/4 ≤ 1) (phase _ _ hs' h)).trans he
  have he : 1+p/2 ≤ ordinary A p := by
    rcases many ha hp.le with hx|hx
    · linarith
    have ht : ((easy A).card:ℝ)+(hard A).card = s^6 := by exact_mod_cast count A
    have hl := mul_le_mul_of_nonneg_right (by linarith : (s:ℝ)^6/2 ≤ (easy A).card)
      (sq_nonneg p)
    rw [show (s:ℝ)^6/2 * p^2 = p/2 by unfold p fee; field_simp] at hl
    linarith
  refine le_trans ?_ (Real.log_le_log (by positivity) he)
  change p/4 ≤ _
  linarith [half_log (by positivity : 0 ≤ p/2) (by linarith)]

theorem gap (hs : 64 ≤ s) (A : Graph (Vtx s)) (ha : Covers A (family s)) :
    (s:ℝ)/4 * price (fun _ => fee s) (family s) ≤ Real.log (ordinary A (fee s)) := by
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  refine le_trans ?_ (barrier hs ha)
  rw [cost,fee]
  exact le_of_eq (by field_simp)


end Private

end Growth
end
end Flagship.Containers.Fragments
