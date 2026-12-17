import TwoComparison

/-!
# Exponential avoidance for the original product distribution
-/
namespace Flagship.Containers.Routing.DualTime
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem full (hr : ranked H W (2^h)) (hq : 0 < q) (hp : 16*q ≤ p) (hu : p ≤ 1)
    (hy : 0 ≤ y) (hw : Heavy q y H) (hm : 5*y ≤ 4*2^l) :
    coin W p (okay H) ≤ Real.exp (1536*q*W.card*steps l h - 35*p*y/(128*q)) := by
  have hp' : 0 < p := by linarith
  have hh : coin W p (okay H) ≤ law W p (okay H) := by
    obtain ⟨h₁,h₂⟩ := log_okay (fun E he => (hr E he).1) hp'.le W
    exact (probability_bound hp'.le hu hr.base).trans_eq
      (by rw [←h₂,Real.exp_log h₁])
  have ha : law W (p/8) (okay H) ≤ 1 := by
    rw [←start];exact Z_le (by positivity) _ _ _
  rcases eq_or_lt_of_le hy with h|h
  · refine hh.trans ((show law W p (okay H) ≤ 1 by rw [←start]; exact Z_le hp'.le _ _ _).trans
      (Real.one_le_exp_iff.mpr ?_))
    rw [←h];simp only [mul_zero,zero_div,sub_zero];positivity
  have hn : 5*y/4 ≤ 2^l := by linarith
  have he := comparison hq hp' hu hp hr (by positivity) hn
    (fun G hG => by linarith [hw G hG])
  refine hh.trans (he.trans ((mul_le_of_le_one_right (Real.exp_pos _).le ha).trans_eq ?_))
  congr 2
  ring

theorem density (hr : ranked H W (2^h)) (hh : 1 ≤ h) (hq : 0 < q)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 16384*q*steps l h ≤ δ*p) (hu : p ≤ 1)
    (hw : Heavy q (4*δ*q*W.card) H) (hm : 5*δ*q*W.card ≤ 2^l) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have hs : (1:ℝ) ≤ steps l h := by exact_mod_cast (hh.trans (steps_ge l h))
  have hh' : 16*q ≤ δ*p := by
    linarith [mul_le_mul_of_nonneg_left hs hq.le]
  have hp₀ : 0 < p := pos_of_mul_pos_right (show 0 < δ*p by linarith) hd.le
  have hp' := hh'.trans (mul_le_of_le_one_left hp₀.le hd')
  refine (full hr hq hp' hu (by positivity) hw (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  rw [show 35*p*(4*δ*q*W.card)/(128*q)=35/32*(δ*p*W.card) by field_simp;ring]
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) W.card)]

end
end Flagship.Containers.Routing.DualTime
