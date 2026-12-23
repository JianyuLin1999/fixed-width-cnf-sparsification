import DecisionLocal
import ScopedRoute

/-!
# The length of one fingerprint and the covers inside its decoded interval
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}
variable {a b κ : ℝ}

omit [DecidableEq V] in
theorem gaps (hk : 0 < κ) (hq : 0 < q) (hb : 0 < b)
    (h : Intensity V r q κ b) : SmallGaps V r (odds (κ*q)) q (δ/b) δ := by
  intro W A ha hu
  obtain ⟨G,hg,hm⟩ := h W A ha
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ hk⟩
  rw [odds_one,Real.log_exp] at hu
  exact hm.trans ((mul_le_mul_of_nonneg_left hu hb.le).trans (by
    exact le_of_eq (by field_simp)))

def fee (a β : ℝ) := β*a - Real.log (1-β)

theorem fee_floor (hb : β < 1) (a : ℝ) : β*(1+a) ≤ fee a β := by
  unfold fee
  linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr hb)]

def LocalMaps (H : Graph V) (W : Finset V) (q δ a b : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, I ⊆ W → Legal H I →
    f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧
    (∀ J, Legal H J → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
    (∀ A ⊆ W, fee a (δ/b) * (f I).card + excess (odds a) (δ/b) H A ≤
      (1-δ/b)*a * ((W.card:ℝ) - (g (f I)).card)) ∧
    δ*(1+a) * (f I).card ≤ (b-δ)*a * ((W.card:ℝ) - (g (f I)).card) ∧
    Hereditary H q δ (f I) (g (f I))

omit [DecidableEq V] in
theorem length (hb : 0 < b) (hd : δ < b)
    (h : fee a (δ/b) * T.card + excess (odds a) (δ/b) H W ≤
      (1-δ/b)*a * ((W.card:ℝ) - C.card)) :
    δ*(1+a) * T.card ≤ (b-δ)*a * ((W.card:ℝ) - C.card) := by
  have hs : δ/b * (1+a) * T.card ≤ fee a (δ/b) * T.card :=
    mul_le_mul_of_nonneg_right (fee_floor ((div_lt_one hb).mpr hd) a) (by positivity)
  have hu : 0 ≤ excess (odds a) (δ/b) H W := le_max_left _ _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (hs.trans ((le_add_of_nonneg_right hu).trans h)) hb.le).trans ?_)
  · exact le_of_eq (by field_simp)
  · exact le_of_eq (by field_simp)

theorem from_sections (ha : 0 < a) (hq : 0 ≤ q) (hb : 0 < b) (hd : δ < b)
    (h : OnSections H W (odds a) q (δ/b) δ) (hr : ∀ E ∈ H, E.card ≤ r) :
    LocalMaps H W q δ a b := by
  have ht : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  obtain ⟨f,g,hg⟩ := intervals ht ((div_lt_one hb).mpr hd) H W
  refine ⟨f,g,fun I hw hi => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hg I hw hi
  simp only [base,odds_one,Real.log_exp] at h₅
  refine ⟨h₁,h₂,h₃,h₄,h₅,length hb hd (h₅ W Subset.rfl),
    hereditary hq (hi.mono h₁) hr ?_⟩
  intro B hB
  have hsub := (hB.trans sdiff_subset).trans h₃
  have he : Disjoint (f I) B := disjoint_left.mpr fun _ hF hY => (mem_sdiff.mp (hB hY)).2 hF
  exact h _ _ (union_subset (h₁.trans hw) hsub) he (hi.mono h₁) (h₆ B hB)

theorem from_intensity (hk : 0 < κ) (hq : 0 < q) (hb : 0 < b) (hd : δ < b)
    (h : Intensity V r q κ b) (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    LocalMaps H W q δ (κ*q) b := by
  refine from_sections (mul_pos hk hq) hq.le hb hd ?_ hr
  intro T B _ _ ht hu
  exact gaps hk hq hb h B _ (residual_ok ht hr) hu

theorem LocalMaps.maps (h : LocalMaps H W q δ (κ*q) b) (hk : 0 < κ)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ < b) :
    Maps H W q δ (b*κ) := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨f,g,fun I hw hi => ?_⟩
  obtain ⟨h₁,h₂,h₃,_,_,h₆,h₇⟩ := h I hw hi
  refine ⟨h₁,h₂,h₃,(le_div_iff₀ hd).mpr ?_,ordinary hd.le hq.le h₇⟩
  have hp := mul_pos hk hq
  have hu : 0 < b-δ := sub_pos.mpr hd'
  calc
    _ ≤ δ*(1+κ*q) * (f I).card := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := h₆
    _ ≤ (b-δ)*(κ*q)*W.card := mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ b*(κ*q)*W.card := by gcongr; linarith
    _ = _ := by ring

end Decision
end
end Flagship.Containers.Routing
