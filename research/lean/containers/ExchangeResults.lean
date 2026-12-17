import RankLog

/-!
# Logarithmic fingerprints and an exponential tail with bounded participation
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

theorem local_maps [Fintype V] (h : LocalSystem H U D L Q b₀)
    (hb₀ : 1 ≤ b₀) (hr : ∀ E ∈ H, E.card ≤ r) (hr' : 2 ≤ r)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Maps H U q δ (524288 * b₀ * Real.log r) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have hb : 1 ≤ (b₀:ℝ) := by exact_mod_cast hb₀
  have he : 524288*b₀*Real.log r = (4/3*(b₀:ℝ))*(393216*Real.log r) := by ring
  rw [he]
  apply section_maps (by positivity) (by linarith) hq hd
  intro hq' S W hU hdj hs
  obtain ⟨k,hk,hR,hk'⟩ := dyadic_rank hr'
  have hu : 393216*Real.log r*q ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ 4/3*(b₀:ℝ) by linarith)
      (show 0 ≤ 393216*Real.log r*q by positivity)
    linarith
  have h' := h.sectionAt (subset_union_left.trans hU) (subset_union_right.trans hU) hdj hs
  exact local_comparison h' (residual_ok hs hr) hk hR hq.le
    (mul_le_mul_of_nonneg_right hk' hq.le) hu

theorem local_tail [Fintype V] (h : LocalSystem H W D L Q b₀)
    (hb₀ : b₀ ≤ 3) (hr : ranked H W r) (hr' : 2 ≤ r) (hq : 0 < q)
    (hp : 393216 * Real.log r * q ≤ p) (hp' : p ≤ 1)
    (ht : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  obtain ⟨k,hk,hR,hk'⟩ := dyadic_rank hr'
  have hh := (mul_le_mul_of_nonneg_right hk' hq.le).trans hp
  have hn : 0 ≤ p := le_trans (by positivity) hh
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  apply (probability_bound hn hp' hb).trans
  exact Real.exp_le_exp.mpr (neg_le_neg (local_loss h hb₀ hr hk hR hq hh hp' ht))



end
end Flagship.Containers.Routing
