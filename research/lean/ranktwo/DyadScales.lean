import DyadFree

/-!
# Budget slack at the scale of the derivative
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem scale_aux (hm : 100 ≤ M) (ht : M^4/2 ≤ t) : 2 ≤ M^2 ∧ M^2 ≤ t := by
  have hs : 2 ≤ M^2 := by nlinarith
  refine ⟨hs,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg M)]

theorem small_slack (hm : 100 ≤ M) (ht : M^4/2 ≤ t) (hx : 0 < x)
    (ha : x ≤ a) (hl : (1-1/t)*a ≤ y) (hs : y ≤ (1+1/M^2)*x) :
    0 < y ∧ M^2*(a-x) ≤ 4*y := by
  obtain ⟨hq,hq'⟩ := scale_aux hm ht
  have ht' : 0 < t := by linarith
  have hb : 0 < M^2 := by linarith
  have hp : M^2*(a-y) ≤ a := by
    have he : a-y ≤ a/t := by rw [sub_mul,one_div,inv_mul_eq_div] at hl; linarith
    have hi := he.trans (div_le_div_of_nonneg_left (hx.trans_le ha).le hb hq')
    linarith only [(le_div_iff₀ hb).mp hi]
  have he : y-x ≤ x/M^2 := by rw [add_mul,one_div,inv_mul_eq_div] at hs; linarith
  have hu := (le_div_iff₀ hb).mp he
  have hf : a ≤ 2*y := by
    by_contra! hd
    have hz : 0 ≤ a-y := by linarith
    linarith [mul_le_mul_of_nonneg_right hq hz]
  constructor <;> linarith

theorem absorb_derivative (hm : 100 ≤ M) (hp : 0 < p)
    (he : 100*M*p=z) (hag : x ≤ a)
    (hg : z*u ≤ a-x) (hf : c ≤ (1-z/2)*y+2*u)
    (hc : p*y ≤ a-x + p*c + p^2*(10*M*y)) :
    p*z*y ≤ 5*(a-x) := by
  have ha : 2*p*u ≤ a-x := by
    rcases le_total u 0 with hj | hj
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*p) hj).trans
        (sub_nonneg.mpr hag)
    · exact (mul_le_mul_of_nonneg_right (by nlinarith : 2*p ≤ z) hj).trans hg
  have hd := congrArg (fun q : ℝ => p*q*y) he
  linarith only [mul_le_mul_of_nonneg_left hf hp.le, hc, hd, ha]

theorem scales_impossible (hM : 10000 ≤ M*z^2)
    (he : 100*M*p=z) (hy : 0 < y)
    (hd : M^2*(a-x) ≤ 4*y) (hg : p*z*y ≤ 5*(a-x)) : False := by
  have hr := mul_le_mul_of_nonneg_left hg (sq_nonneg M)
  have ha := congrArg (fun q : ℝ => M*q*z*y) he
  linarith only [hr,hd,ha,hy,mul_le_mul_of_nonneg_right hM hy.le]

end
end Flagship.Containers.Routing.Precision.Dyad
