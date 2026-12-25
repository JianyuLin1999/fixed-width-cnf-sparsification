import SpectrumFill

/-!
# Estimating the cost of the common row in a rescaled cover
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def fine (δ : ℝ) := 1/(2*δ)

theorem fine_big (hd : 0 < δ) (hd' : δ ≤ 1/16) : 1 ≤ fine δ := by
  rw [fine,le_div_iff₀ (by positivity)]
  linarith

theorem fine_bill (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hd : 0 < δ) (hd' : δ ≤ 1/16)
    (hf : Reserve H W w T (fine δ) B D G a) (he : a ≤ δ) :
    Fragments.price w G ≤ 4*δ^2 := by
  have h₁ : 1/(4*δ) ≤ fine δ - 1 := by
    unfold fine
    field_simp
    linarith
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (nn hw G)).trans ((hf.paid hw hc).trans he)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at h₂
  linarith

theorem lose (ht : 0 ≤ t) (ha : 0 ≤ a) (hR : 0 ≤ R) (hb : b ≤ a+R) :
    exp (-(t*a)) ≤ exp (-(t*b)) + t*R := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(t*R))) (exp_pos (-(t*a))).le
  rw [←exp_add] at he
  have he' : exp (-(t*a)+ -(t*R)) ≤ exp (-(t*b)) := by
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hb ht]
  have h₁ : exp (-(t*a)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht ha))
  linarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg ht hR)]

theorem total_bill {f g : Fin n → Finset V} {J : Fin n → Graph V} {e : Fin n → ℝ}
    (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hn : n ≤ k)
    (hf : ∀ i, Reserve H W w T (fine δ) (g i) (f i) (J i) (e i))
    (he : ∀ i, e i ≤ δ) :
    (∑ i, Fragments.price w (J i)) ≤ (k:ℝ)*(4*δ^2) := by
  refine (sum_le_sum (g:=fun _ => 4*δ^2) (fun i _ =>
    fine_bill hw hc hd hd' (hf i) (he i))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end
end Flagship.Containers.Routing.Precision.Spectrum
