import ChainNumerics

/-!
# Nested intersections of size at least two survive restrictions and contractions
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem ChainOnEdges.branch (h : ChainOnEdges H) (S W : Finset V) :
    ChainOnEdges (residual H S W) := by
  intro E he F hf G hg
  obtain ⟨E,hE,rfl⟩ := mem_image.mp he
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
  obtain ⟨G,hG,rfl⟩ := mem_image.mp hg
  have hr (T : Finset V) : (E \ S) ∩ (T \ S) = (E ∩ T) \ S := by ext; simp; tauto
  rw [hr,hr]
  intro h₁ h₂
  have hn := h E (mem_filter.mp hE).1 F (mem_filter.mp hF).1 G (mem_filter.mp hG).1
    (h₁.trans_le (card_le_card sdiff_subset)) (h₂.trans_le (card_le_card sdiff_subset))
  exact hn.imp (fun he => sdiff_subset_sdiff he Subset.rfl) (fun he =>
    sdiff_subset_sdiff he Subset.rfl)

theorem inner_time (hp : 0 < p) (hu : p ≤ 1) :
    ∃ a, 0 < a ∧ 12*p/35 ≤ chance a ∧ chance (a + 5*p/8) ≤ p := by
  have hh : 0 < 1 - 3*p/8 := by linarith
  let a := -Real.log (1 - 3*p/8)
  have h₁ : 0 < a := neg_pos.mpr (Real.log_neg hh (by linarith))
  have he : Real.exp (-a) = 1 - 3*p/8 := by
    rw [show -a = Real.log (1 - 3*p/8) by unfold a; ring,Real.exp_log hh]
  refine ⟨a,h₁,by rw [chance,he]; linarith,?_⟩
  rw [chance,neg_add,Real.exp_add,he]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(5*p/8))) hh.le]

end Shadow

end
end Flagship.Containers.Routing
