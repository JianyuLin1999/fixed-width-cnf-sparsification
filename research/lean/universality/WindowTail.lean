import WindowBias

/-!
# Uniform two-sided probability bounds through a fixed number of points
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem stars_exp (hΔ : 2 ≤ Δ) (hn : 0 < n) (hs : S.card = s)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : exposure n Δ p = Real.log n + x)
    (ha : fade n Δ ≤ 1/2)
    (hl : p^((Δ+1).choose 2) ≤ fade n Δ)
    (hi : (n:ℝ)^(Δ-1) * p^((Δ+1).choose 2) ≤ fade n Δ)
    (hd : overlapsBounded n (Δ+1) p (fade n Δ))
    (hf : fans Δ S ⊆ H) (ht : H ⊆ touches Δ S) :
    Real.exp (-s*(Real.log n+x) - starError n Δ s x) ≤ coin (pairs n) p (shield complete H) ∧
    coin (pairs n) p (shield complete H) ≤ Real.exp (-s*(Real.log n+x) + starError n Δ s x) := by
  have hx : 0 < fade n Δ := rate_pos hn _
  have he := none_bounds hp hp' hx.le hd (ht.trans (touches_layer ..))
  have hm : (H.card:ℝ) ≤ s * ((n-1).choose Δ:ℝ) := by
    exact_mod_cast ((card_le_card ht).trans (by rw [←hs]; exact touches_size ..))
  let b := p^((Δ+1).choose 2)
  let z := (2:ℝ)^(Δ+1)*fade n Δ
  have hn' : 0 ≤ b := by unfold b;positivity
  have hz : 0 ≤ z := by unfold z;positivity
  have hq : 0 ≤ (Real.log n+x) := by rw [←hw];unfold exposure;positivity
  have h₀ : b*H.card ≤ s * (Real.log n+x) := by
    rw [←hw]
    unfold exposure
    linarith [mul_le_mul_of_nonneg_left hm hn']
  have h₁ : s*(Real.log n+x) ≤ b*H.card + (s:ℝ)^2*fade n Δ := by
    rw [←hw]
    unfold exposure
    linarith [mul_le_mul_of_nonneg_left (star_lower hΔ hf hs) hn',
      mul_le_mul_of_nonneg_left hi (show 0 ≤ (s:ℝ)^2 by positivity)]
  have h₂ : 0 ≤ z*s*(Real.log n+x) := by positivity
  have h₃ : 0 ≤ (s:ℝ)^2*fade n Δ := by positivity
  have h₄ : 0 ≤ (s:ℝ)*((Real.log n+x)*fade n Δ) := by positivity
  constructor
  · refine le_trans ?_ ((log_lower (hl.trans ha) H.card).trans he.1)
    rw [Real.exp_le_exp]
    have h₅ := mul_le_mul_of_nonneg_left h₀ hn'
    have h₆ := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (s:ℝ)*(Real.log n+x))
    unfold starError
    unfold z at h₂
    unfold b at *
    linarith
  refine he.2.trans ?_
  rw [Real.exp_le_exp]
  have h₅ := mul_le_mul_of_nonneg_left h₀ hz
  unfold starError
  unfold z b at *
  linarith


end
end Flagship.Containers.Routing.Universality.Pivot
