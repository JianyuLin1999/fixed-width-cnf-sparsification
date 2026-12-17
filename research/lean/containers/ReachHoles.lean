import ReachPacking

/-!
# One deletion for each edge is enough after thinning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



theorem tally_card (A : Graph V) (Y : Finset V) : tally A Y = (induced A Y).card := by
  rw [tally,induced,←sum_boole]
  exact sum_congr rfl fun F _ => by by_cases h : F ⊆ Y <;> simp [mark,h]

theorem holes (ha : Based A W) (Y : Finset V) :
    ∃ S ⊆ Y, S.card ≤ (induced A Y).card ∧
      ∀ U ⊆ Y, Disjoint S U → Legal A U := by
  have hv : ∀ E ∈ induced A Y, ∃ v, v ∈ E :=
    fun E he => (ha E (mem_filter.mp he).1).1
  by_cases hu : Nonempty V
  · choose! f hf using hv
    refine ⟨(induced A Y).image f,?_,card_image_le,fun U h₁ h₂ E he h₃ => ?_⟩
    · intro v h
      obtain ⟨E,hE,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hE).2 (hf E hE)
    have hE : E ∈ induced A Y := mem_filter.mpr ⟨he,h₃.trans h₁⟩
    exact disjoint_left.mp h₂ (mem_image_of_mem f hE) (h₃ (hf E hE))
  exact ⟨∅,empty_subset _,by simp,fun _ _ _ E he _ => hu (ha E he).1.nonempty⟩

theorem damp_thin (ha : Based A W) (hb : 0 ≤ β) (Y : Finset V) :
    damp A β Y ≤ law Y β (okay A) := by
  obtain ⟨S,hs,hc,hh⟩ := holes ha Y
  refine le_trans (b:=law Y β (absent S)) ?_ (law_mono hb fun U hU => ?_)
  · rw [absent_law hs,damp,tally_card,Real.exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonpos_right (by exact_mod_cast hc) (neg_nonpos.mpr hb)
  by_cases hd : Disjoint S U
  · simp [absent,hd,okay,hh U hU hd]
  simp only [absent,if_neg hd,okay]
  split <;> norm_num


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
