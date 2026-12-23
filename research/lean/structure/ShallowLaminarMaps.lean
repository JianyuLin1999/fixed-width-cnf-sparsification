import ShallowLaminarPrice

/-!
# Exact cells and multiplier sixteen under laminarity
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem Laminar.cells (hg : Laminar (trim H))
    (hq : 0 < q) (ha : 4*q ≤ 1) (hδ : δ < 4) (W : Finset V) :
    Decision.LocalMaps H W q δ (4*q) 4 := by
  have hp : 0 < 4*q := by positivity
  refine Decision.from_sections hp hq.le (by norm_num) hδ ?_ (Degree.rank H)
  intro S B _ _ hs hl
  have hb : Based (residual H S B) B := ranked.base (r:=H.sup Finset.card) (residual_ok hs (Degree.rank H))
  rw [odds_one,Real.log_exp] at hl
  obtain ⟨G,hg,h⟩ := Laminar.price hb (hg.restrict S (fun _ he => project he)) hq le_rfl ha
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ hp⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*q by positivity)).trans_eq (by ring))

theorem Laminar.fingerprints (hg : Laminar (trim H))
    (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ < 4) (W : Finset V) :
    Maps H W q δ 16 := by
  rw [show (16:ℝ) = 4*4 by ring]
  rcases le_or_gt (4*q) 1 with ha | ha
  · exact (hg.cells hq ha hδ' W).maps (by positivity) hq hδ hδ'
  · exact trivial_maps hq.le hδ (by linarith) H W

end
end Flagship.Containers.Routing.Traces
