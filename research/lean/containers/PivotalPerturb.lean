import PivotalGap

/-!
# Perturbations at small intensities
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

open Filter Topology

theorem margin {u : ℝ} (hc : 0 < c) (h : u < (1+c)^r) :
    ∃ x : ℝ, 0 < x ∧ x < c ∧ u < (1+x)^r := by
  have hl : Tendsto (fun x : ℝ => (1+x)^r) (𝓝[<] c) (𝓝 ((1+c)^r)) :=
    (show Continuous (fun x : ℝ => (1+x)^r) by fun_prop).continuousWithinAt
  have h₁ : ∀ᶠ x in 𝓝[<] c, 0 < x := (lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ x in 𝓝[<] c, x < c := self_mem_nhdsWithin
  exact (h₁.and (h₂.and (hl.eventually (lt_mem_nhds h)))).exists

theorem small_odds (hp : 0 < p) (hp' : p ≤ 1/2) :
    odds p ≤ p+2*p^2 := by
  have h := Real.exp_bound_div_one_sub_of_interval hp.le (by linarith)
  have hl : (1:ℝ)/(1-p) ≤ p+2*p^2+1 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp')]
  unfold odds
  linarith

theorem choose_time (hx : 0 < x) (hc : x < c) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/2 ∧ p*c ≤ 1 ∧
      p*x ≤ p*c-p^2 ∧ (odds p+p^2)*x ≤ p*c-p^2 := by
  have hc' := hx.trans hc
  let p := min (min (1/2) (1/c)) ((c-x)/(3*x+1))
  have hp : 0 < p := by have := sub_pos.mpr hc; unfold p; positivity
  have h := min_le_left (min ((1:ℝ)/2) (1/c)) ((c-x)/(3*x+1))
  have hp' : p ≤ 1/2 := h.trans (min_le_left ..)
  have h₁ : p ≤ (c-x)/(3*x+1) := min_le_right ..
  have hn := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (by positivity : 0 < 3*x+1)).mp h₁) hp.le
  have ht : (p+3*p^2)*x ≤ p*c-p^2 := by linarith
  refine ⟨p,hp,hp',(le_div_iff₀ hc').mp (h.trans (min_le_right ..)),?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hx.le) ht
  exact le_trans (mul_le_mul_of_nonneg_right
    (by linarith [small_odds hp hp']) hx.le) ht

end Pivotal

end
end Flagship.Containers.Routing
