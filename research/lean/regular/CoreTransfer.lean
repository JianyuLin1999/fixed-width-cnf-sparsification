import CoreCover
import CoinLaw

/-!
# Conditional routes to the probability and fingerprint conclusions
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem probability (hc : LinkBound V r q p) (hq : 0 < q) (hp : 0 < p) (hu : p ≤ 1)
    (hr : ranked H W r) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  refine (probability_bound hp.le hu hr.base).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [←start_loss hr.base hp.le,div_le_iff₀ (by positivity)]
  obtain ⟨G,hg,he⟩ := integral hc hq.le hp hr
  linarith [mul_le_mul_of_nonneg_left (hw G hg) hp.le]

theorem density (hc : LinkBound V r q p) (hq : 0 < q) (hp : 0 < p) (hu : p ≤ 1)
    (hr : ranked H W r) (hw : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  convert probability hc hq hp hu hr hw using 3
  field_simp

theorem rate_at (hq : 0 < q) (ha : 0 < a) (hc : LinkBound V r q (a*q)) :
    Intensity V r q a 4 := by
  intro W H hr
  have hh : ranked H W r := hr
  obtain ⟨G,hg,he⟩ := integral hc hq.le (mul_pos ha hq) hh
  rw [start_loss hh.base (by positivity)] at he
  refine ⟨G,hg,?_⟩
  change a*bill q G ≤ 4*loss (odds (a*q)) H W
  apply le_of_mul_le_mul_left _ hq
  linarith

theorem maps (hq : 0 < q) (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : a*q ≤ 1 → LinkBound V r q (a*q)) (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ (8*a) := by
  rcases le_or_gt (a*q) 1 with he|he
  · rw [show (8:ℝ)=2*4 by norm_num]
    exact from_intensity ha (by linarith : δ ≤ 4) hq hd (rate_at hq ha (hc he)) hr W
  · exact trivial_maps hq.le hd (by linarith) H W

end
end Flagship.Containers.Routing.Regular
