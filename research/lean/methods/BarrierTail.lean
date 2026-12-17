import BarrierGrowth
import RatioTail

/-!
# Avoidance at the capped stage cost
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
def multiplier (l h : ℕ) : ℝ := 4096*stageCost l h

theorem comparison (hh : 1 ≤ h) (hq : 0 < q) (hp : multiplier l h * q ≤ p) (hu : p ≤ 1)
    (hM : 0 ≤ M) (hm : 3*M ≤ 2^l) (hr : ranked H W (2^h)) :
    ∃ G, Covers G H ∧ min M (bill q G) ≤ 3*(q/p)*Sprinkle.D H W p ∅ := by
  have hl : (1:ℝ) ≤ stageCost l h := by exact_mod_cast hh.trans (count_low l h)
  unfold multiplier at hp
  have hv : 4096*q ≤ p := by linarith [mul_le_mul_of_nonneg_right hl hq.le]
  have hp' : 0 < p := by linarith
  obtain ⟨k,hk,hn⟩ := priced_plan hm h
  have hk' : ranked H W k := fun E he =>
    ⟨(hr E he).1,(hr E he).2.1,(hr E he).2.2.trans hk⟩
  let a := 1024*q
  let t := p-(stageCost l h:ℝ)*a
  have he : t+(stageCost l h:ℝ)*a=p := sub_add_cancel _ _
  have ht : 3*p/4 ≤ t := by unfold t a;linarith
  obtain ⟨G,hG,hc⟩ := descend hp' ht hu hq hv le_rfl hM hn hk' he.le
  rw [he] at hc
  have h₁ : 0 ≤ debt H W p p ∅ := loss_nn (by positivity) (by linarith) _ _ _
  have h₂ : factorAt k ≤ 3 := sub_le_self _ (by positivity)
  have ht' : debt H W p p ∅ ≤ Sprinkle.D H W p ∅ :=
    loss_lower (by positivity) (by linarith) hr.base.empty_ok W
  exact ⟨G,hG,hc.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) ht' h₁ (by positivity))⟩

theorem full (hh : 1 ≤ h) (hr : ranked H W (2^h))
    (hq : 0 < q) (hp : multiplier l h * q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q y H) (hy : 3*y ≤ 2^l) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(3*q))) := by
  have h₀ : 0 < multiplier l h := by
    have ht : (0:ℝ) < stageCost l h := by exact_mod_cast hh.trans (count_low l h)
    unfold multiplier;positivity
  have hp' := (mul_pos h₀ hq).trans_le hp
  refine (probability_bound hp'.le hu hr.base).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [←start_loss hr.base hp'.le,div_le_iff₀ (by positivity)]
  obtain ⟨G,hG,hc⟩ := comparison (M:=(2:ℝ)^l/3) hh hq hp hu (by positivity) (by
    show 3*((2:ℝ)^l/3) ≤ 2^l;linarith) hr
  have h₁ : y ≤ min ((2:ℝ)^l/3) (bill q G) := le_min (by linarith) (hw G hG)
  have hz := h₁.trans hc
  rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ hp'] at hz
  linarith

theorem clipped (hh : 1 ≤ h) (hr : ranked H W (2^h))
    (hq : 0 < q) (hp : multiplier l h * q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*min (2^l/3) y/(3*q))) :=
  full hh hr hq hp hu (fun G hg => (min_le_right ..).trans (hw G hg))
    (by linarith [min_le_left ((2:ℝ)^l/3) y])

theorem density (hh : 1 ≤ h) (hr : ranked H W (2^h))
    (hq : 0 < q) (hp : multiplier l h * q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q (3*δ*q*W.card) H) (hy : 9*δ*q*W.card ≤ 2^l) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  refine (full hh hr hq hp hu hw (by linarith)).trans_eq ?_
  congr 2;field_simp

end
end Flagship.Containers.Routing.RatioBound.Barrier
