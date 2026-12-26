import LogRankCriterion

/-!
# Constant weights, full intensity, and hereditary fingerprint cells
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem at_intensity (hr : ranked H W r) (h₁ : 1 ≤ r) (hq : 0 < q)
    (ht : scale r ≤ t) (hx : 0 < x) (hh : Heavy q x H) :
    t*x ≤ 3*loss (odds (t*q)) H W := by
  have he := all_costs (w:=fun _ => q) (fun _ => hq.le) hr h₁ ht hx
    (Precision.lower (fun _ => hq) hh)
  rw [Profile.survive,Profile.constant_weight] at he
  have hp := mul_pos ((scale_pos r).trans_le ht) hq
  obtain ⟨hu,hv⟩ := log_okay (fun E he => (hr E he).1) hp.le W
  linarith only [hv,(log_le_iff_le_exp hu).mpr he]

theorem all_intensities (V : Type u) (hr : 1 ≤ r) (hq : 0 < q) (ht : scale r ≤ t) :
    Intensity V r q t 3 := by
  intro W H hh
  have hu : ranked H W r := hh
  obtain ⟨G,hg,hc⟩ := optimum hu.base q
  refine ⟨G,hg,?_⟩
  change t * bill q G ≤ 3 * loss (odds (t*q)) H W
  rcases (bill_pos hq.le G).eq_or_lt with he|he
  · rw [←he,mul_zero]
    exact mul_nonneg (by norm_num)
      (nonneg_loss (mul_pos ((scale_pos r).trans_le ht) hq).le hu.base)
  exact at_intensity hu hr hq ht he hc

variable [DecidableEq V]

theorem hereditary (hr : 1 ≤ r) (hq : 0 < q) (hd : δ < 3)
    (hh : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Decision.LocalMaps H W q δ (scale r*q) 3 :=
  Decision.from_intensity (scale_pos r) hq (by norm_num : (0:ℝ) < 3) hd
    (all_intensities V hr hq le_rfl) hh W

theorem attained (hr : 1 ≤ r) (hq : 0 < q) (hd : 0 < δ) (hd' : δ < 3)
    (hh : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ (3*scale r) :=
  (hereditary hr hq hd' hh W).maps (scale_pos r) hq hd hd'

end
end Flagship.Containers.Routing.Erasure
