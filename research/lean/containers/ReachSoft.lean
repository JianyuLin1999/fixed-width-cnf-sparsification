import PivotJanson

/-!
# Laplace transform for dependent subset counts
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



def tally (A : Graph V) (Y : Finset V) : ℝ := ∑ F ∈ A, mark (F ⊆ Y)
def damp (A : Graph V) (β : ℝ) (Y : Finset V) : ℝ := Real.exp (-β*tally A Y)

omit [DecidableEq V] in
theorem damp_anti (A : Graph V) (hb : 0 ≤ β) : Antitone (damp A β) := by
  intro Y U hy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (sum_le_sum fun _ _ => mark_order (fun h => h.trans hy))
    (neg_nonpos.mpr hb)

theorem tally_force (A : Graph V) (E Y : Finset V) :
    tally A (E ∪ Y) ≤ tally A Y + ∑ F ∈ neighbors id A E, mark (F \ E ⊆ Y) := by
  rw [tally,tally,neighbors,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun F _ => ?_
  by_cases hf : (F ∩ E).Nonempty
  · simp only [id_eq,if_pos hf]
    refine le_add_of_nonneg_of_le (mark_nonneg _) ?_
    exact mark_order fun h v hv => (mem_union.mp (h (mem_sdiff.mp hv).1)).resolve_left
      (mem_sdiff.mp hv).2
  simp only [id_eq,if_neg hf,add_zero]
  exact mark_order fun h v hv => (mem_union.mp (h hv)).resolve_left
    (fun h₁ => hf ⟨v,mem_inter.mpr ⟨hv,h₁⟩⟩)

theorem damp_loss (A : Graph V) (hb : 0 ≤ β) (E Y : Finset V) :
    damp A β Y ≤ damp A β (E ∪ Y) +
      β * ∑ F ∈ neighbors id A E, mark (F \ E ⊆ Y) * damp A β Y := by
  rw [←sum_mul]
  let c := ∑ F ∈ neighbors id A E, mark (F \ E ⊆ Y)
  have hh := mul_le_mul_of_nonneg_left (tally_force A E Y) hb
  have h : (-β*c+1)*damp A β Y ≤ damp A β (E ∪ Y) := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,damp,Real.exp_le_exp]
    unfold c
    linarith
  unfold c at h
  linarith

theorem damp_pin (hp : 0 ≤ p) (hp' : p ≤ 1) (he : E ⊆ W)
    (ha : ∀ F ∈ A, F ⊆ W) (hb : 0 ≤ β) :
    p^E.card * (1-β*boost id A E p) * coin W p (damp A β) ≤
      coin W p (fun X => mark (E ⊆ X) * damp A β X) := by
  have h := coin_mono hp hp' (W:=W) (fun X _ => damp_loss A hb E X)
  let f := fun (i : Finset V) X => mark (i \ E ⊆ X) * damp A β X
  rw [coin_plus,coin_factor,coin_sum (neighbors id A E) W p f] at h
  have hs : (∑ i ∈ neighbors id A E, coin W p (f i)) ≤
      boost id A E p * coin W p (damp A β) := by
    rw [boost,sum_mul]
    refine sum_le_sum fun i hi => pin_anti hp hp'
      (sdiff_subset.trans (ha _ (mem_filter.mp hi).1)) (damp_anti A hb)
  rw [coin_force he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hs hb]) (by positivity)

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
