import WindowTrials
import WindowEndpoint

/-!
# Monotonicity of the integral price divided by q
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Window
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {a b t β p q δ κ : ℝ} {r : ℕ}
variable {m : ℕ}

omit [DecidableEq V] in
theorem bill_ratio {G : Graph V} (hc : Covers G H) (hq : 0 ≤ q) (hp : q ≤ p) :
    p * bill q G ≤ q * bill p G := by
  rw [bill_sum,bill_sum,mul_sum,mul_sum]
  refine sum_le_sum fun E he => ?_
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr (hc.2 E he).1).ne'
  rw [hn,pow_succ,pow_succ]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hp n)
    (mul_nonneg hq (hq.trans hp))
  linarith only [ht]

omit [DecidableEq V] in
theorem raise (hq : 0 < q) (hp : q ≤ p) (hh : Heavy q (4 * δ * q * W.card) H) :
    Heavy p (4 * δ * p * W.card) H := by
  intro G hg
  apply le_of_mul_le_mul_left _ hq
  calc
    _ = p * (4 * δ * q * W.card) := by ring
    _ ≤ p * bill q G := mul_le_mul_of_nonneg_left (hh G hg) (hq.le.trans hp)
    _ ≤ _ := bill_ratio hg hq.le hp

omit [DecidableEq V] in
theorem extend (hk : 0 < κ) (hq : 0 < q) (ha : κ*q ≤ a)
    (h : ∀ u, 0 < u → Intensity V r u κ 4) (hr : ranked H W r)
    (hh : Heavy q (4 * δ * q * W.card) H) :
    δ*a*W.card ≤ loss (odds a) H W := by
  have hq' : q ≤ a/κ := (le_div_iff₀' hk).mpr ha
  obtain ⟨G,hg,hb⟩ := h (a/κ) (hq.trans_le hq') W H hr
  have hu := mul_le_mul_of_nonneg_left (raise hq hq' hh G hg) hk.le
  have he : κ*(a/κ) = a := by field_simp
  rw [he] at hb
  change κ * bill (a/κ) G ≤ 4 * loss (odds a) H W at hb
  rw [show κ * (4*δ*(a/κ)*W.card) = 4 * (δ*a*W.card) by field_simp] at hu
  linarith only [hu,hb]

end Window
end
end Flagship.Containers.Routing
