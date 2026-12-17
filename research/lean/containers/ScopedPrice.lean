import ScopedRoute

/-!
# Exact initial mass and fingerprints from a sectionwise comparison
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def SectionPrice (H : Graph V) (U : Finset V) (u q b : ℝ) : Prop :=
  ∀ S W, S ∪ W ⊆ U → Disjoint S W → Legal H S →
    ∃ G, Covers G (residual H S W) ∧
      u * bill q G ≤ b*q*loss (odds u) (residual H S W) W

theorem section_maps (hk : 0 < κ) (hb : δ ≤ b) (hq : 0 < q) (hd : 0 < δ)
    (h : b*κ*q < δ → SectionPrice H U (κ*q) q b) :
    Maps H U q δ (b*κ) := by
  have hp := hd.trans_le hb
  rcases le_or_gt δ (b*κ*q) with hl|hl
  · exact trivial_maps hq.le hd hl _ _
  have hu := mul_pos hk hq
  have ht : 0 < odds (κ*q) := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hs : OnSections H U (odds (κ*q)) q (δ/b) δ := by
    intro S W hU hdj hl' hm
    obtain ⟨G,hg,hg'⟩ := h hl S W hU hdj hl'
    refine ⟨G,hg,le_of_mul_le_mul_left ?_ hu⟩
    rw [show 1+odds (κ*q) = Real.exp (κ*q) by unfold odds;ring,Real.log_exp] at hm
    apply hg'.trans
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ b*q)).trans
    exact le_of_eq (by field_simp)
  obtain ⟨f,g,hr⟩ := route_inside ht hq.le hd.le ((div_le_one hp).mpr hb) hs
    (by simp : ∅ ∪ U ⊆ U) (disjoint_empty_left U) (b:=κ*q*U.card)
    (by simpa using initial_exact hu.le H U)
  refine ⟨f,g, fun I hi hi' => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hr I hi' (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂, by simpa using h₃, (le_div_iff₀ hd).mpr ?_,h₅⟩
  calc
    _ = b * (δ/b * (f I).card) := by field_simp
    _ ≤ b * (κ*q*U.card) := mul_le_mul_of_nonneg_left h₄ hp.le
    _ = _ := by ring



end
end Flagship.Containers.Routing
