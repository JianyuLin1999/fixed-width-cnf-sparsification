import FiberCut

/-!
# From a two-price inequality to a gain at one level
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem factors (ha : 0 ≤ a) (hx : 0 ≤ x) (hl : 0 < ℓ)
    (hη : 0 < η) (hu : η ≤ 1/16) (hp : (1-p)*ℓ ≤ p)
    (h₁ : (1-2*η)*p*x ≤ d + (ℓ*(a+1)/η)/η^9)
    (h₂ : (1-η)*d ≤ ℓ*b + 1) :
    (1-η)*(1-2*η)*((1-p)*x) ≤ b + 1/ℓ + (a+1)/η^10 := by
  have hh : 0 ≤ (ℓ*(a+1)/η)/η^9 := by positivity
  have he := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-η by linarith)
  have hf := mul_le_mul_of_nonneg_right hp (show 0 ≤ (1-η)*(1-2*η)*x from
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx)
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add,mul_add ℓ b,mul_one_div,div_self hl.ne']
  rw [show ℓ*((a+1)/η^10) = (ℓ*(a+1)/η)/η^9 by field_simp]
  linarith only [he,hf,h₂,mul_nonneg hη.le hh]

theorem absorb (ha : 0 ≤ a) (hb : b ≤ (1-6*η)*y) (hy : 0 ≤ y) (hl : 0 < ℓ)
    (hη : 0 < η) (hu : η ≤ 1/16) (hh : (1-η)*(1-2*η)*x ≤ b+1/ℓ+(a+1)/η^10) :
    x ≤ (1-3*η)*y + 2/ℓ + 2*(a+1)/η^10 := by
  have hc : 1/2 ≤ (1-η)*(1-2*η) := by nlinarith
  have hn : 0 < (1-η)*(1-2*η) := by linarith
  have hm : (1-6*η) ≤ (1-η)*(1-2*η)*(1-3*η) := by
    nlinarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 11-6*η by linarith)]
  apply le_of_mul_le_mul_left _ hn
  have hv := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2/ℓ+2*(a+1)/η^10 by positivity)
  simp only [div_eq_mul_inv] at hh hv ⊢
  linarith only [hv,hh,hb,mul_le_mul_of_nonneg_right hm hy]

theorem level_gain (hy : 0 ≤ y) (hl : 0 < ℓ)
    (hη : 0 < η) (hu : η ≤ 1/16) (hq : 0 < q) (hp : 0 < p) (hp' : p < 1)
    (hw : 0 ≤ w) (ht : T-q*w-q*((1-η^6)*y) ≤ x)
    (he : (1-p)*(x/(η^6*q)) ≤ (1-3*η)*y+2/ℓ+2*(a+1)/η^10) :
    3*η^7*y-2*(a+1)/η^4 ≤ w+y-(1-p)*(T/q)+2/ℓ := by
  have hh : η^6 ≤ 1 := pow_le_one₀ hη.le (by linarith)
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ η^6 by positivity)
  have h₀ := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-p by linarith)
  have h₁ := mul_nonneg hp.le (show 0 ≤ w+(1-η^6)*y from
    add_nonneg hw (mul_nonneg (sub_nonneg.mpr hh) hy))
  have h₂ := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2/ℓ by positivity)
  rw [show η^6*((1-p)*(x/(η^6*q))) = (1-p)*(x/q) by field_simp,
    mul_add,mul_add,show η^6*(2*(a+1)/η^10) = 2*(a+1)/η^4 by field_simp] at hb
  have hc : (1-p)*(T/q) ≤ (1-p)*(x/q)+w+(1-η^6)*y := by
    apply le_of_mul_le_mul_right _ hq
    rw [add_mul,add_mul,mul_assoc (1-p) (T/q),mul_assoc (1-p) (x/q),
      div_mul_cancel₀ _ hq.ne',div_mul_cancel₀ _ hq.ne']
    linarith only [h₀,mul_nonneg hq.le h₁]
  linarith only [h₂,hb,hc]

end
end Flagship.Containers.Routing.Fibers
