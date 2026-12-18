import CoreRegularity
import PolarInstant

/-!
# A common intensity at which the conditional boundary is small
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

def price (K : Graph V) (W : Finset V) (p t : ℝ) :=
  D K W t ∅ - 2 * D K W (p/8) ∅ - (p/8) * (blocked K W ∅).card

structure Interior (K : Graph V) (W : Finset V) (p t : ℝ) : Prop where
  base : Based K W
  first : p / 2 < t
  last : t ≤ p
  prefer : ∀ A : Graph V, Legal A ∅ → Refines W A K → price K W p t ≤ price A W p t

theorem price_small (hp : 0 < p) (hk : Legal K ∅) (W : Finset V) :
    price K W p p ≤ D K W p ∅ := by
  have h := D_nn (by positivity : 0 ≤ p/8) hk W
  have hh : 0 ≤ p/8 * (blocked K W ∅).card := by positivity
  unfold price
  linarith

theorem price_large (hp : 0 < p) (ht : p/2 ≤ t) (hk : Legal K ∅) (W : Finset V) :
    D K W t ∅ ≤ 4 * price K W p t := by
  have hi := Real.log_le_log (Z_pos (by linarith : 0 ≤ t) hk W)
    (RatioBound.decay (by positivity : 0 ≤ p/2) ht K W ∅)
  have h : D K W (p/2) ∅ ≤ D K W t ∅ := neg_le_neg hi
  have h₀ := (compare (by positivity : 0 < p/2) hk W).1
  rw [fee,show p/2/4=p/8 by ring] at h₀
  unfold price
  linarith

theorem price_clean (K : Graph V) (W : Finset V) (p t : ℝ) :
    price (residual K ∅ W) W p t = price K W p t := by
  have hh := clean K W (p/2)
  rw [fee,fee,show p/2/4=p/8 by ring,D,residual_Z] at hh
  unfold price
  simp only [D,residual_Z] at hh ⊢
  linarith

theorem rate (hb : Based K W) (ht : 0 < t) (p c : ℝ) :
    HasDerivAt (fun s => price K W p s - c * s) (instant K W t - c) t := by
  have hs : (fun s => price K W p s - c * s) =ᶠ[nhds t]
      (fun s => loss (odds s) K W - 2 * D K W (p/8) ∅ -
        (p/8) * (blocked K W ∅).card - c * s) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    simp only [price,start_loss hb hx.le]
  have hr := loss_rate (fun E he => (hb E he).1) ht W
  have h₁ := ((hr.sub_const (2 * D K W (p/8) ∅)).sub_const
    (p/8 * (blocked K W ∅).card)).sub ((hasDerivAt_id' t).const_mul c)
  rw [mul_one] at h₁
  exact h₁.congr_of_eventuallyEq hs

theorem at_minimum {f : ℝ → ℝ} (ht : p/2 < t) (ht' : t ≤ p)
    (hf : HasDerivAt f c t) (hm : IsMinOn f (Set.Icc (p/2) p) t) : c ≤ 0 := by
  apply le_of_tendsto hf.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (show p/2-t<0 by linarith)] with x hx
  obtain ⟨h₁,h₂⟩ := hx
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr h₂.le)
    (sub_nonneg.mpr (hm (show t+x ∈ Set.Icc (p/2) p from ⟨by linarith,by linarith⟩)))

end
end Flagship.Containers.Routing.Regular
