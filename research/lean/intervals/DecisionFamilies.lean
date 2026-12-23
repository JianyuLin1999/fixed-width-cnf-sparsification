import DecisionBarrier
import DecisionTogether

/-!
# Simultaneous hereditary estimates at the finite-volume rates
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

variable {P : Finset V → Prop} {cost : Finset V → ℝ}
variable {Q R : Finset V → Finset V → Prop}
open RatioBound.Barrier
variable {ι : Type*} {L : ι → Graph V} {x d : ι → ℝ} {K : ℝ}
variable [Fintype V]

theorem finite_family {l h : ι → ℕ}
    (hr : ∀ i, ranked (L i) W (2^(h i)))
    (hh : ∀ i, 1 ≤ h i) (hq : ∀ i, 0 < x i) (hd : ∀ i, 0 < d i) (hd' : ∀ i, d i < 3)
    (hm : ∀ i, 3 * d i * x i * W.card < 2^(l i))
    (hc : ∀ i, let a := multiplier (l i) (h i) * x i; (3-d i)*a ≤ d i*(1+a)*K) :
    Partition (fun I => ∀ i, Legal (L i) I) (fun U => K*U.card)
      (fun T C => ∀ i, Ready (L i) (x i) (d i) T C) ∅ W := by
  refine together (fun i E he hs => (hr i E he).1.ne_empty (subset_empty.mp hs)) ?_
  intro i S C hs hw hl _
  have hk : 0 < multiplier (l i) (h i) := by
    have ht : (0:ℝ) < stageCost (l i) (h i) := by
      exact_mod_cast (hh i).trans (count_low (l i) (h i))
    unfold multiplier
    positivity
  refine ⟨_,3,hd i,(mul_pos hk (hq i)).le,linear K _ _ hs (hc i),?_⟩
  apply local_maps (l:=l i) (hh i) (hq i) (hd i) (hd' i)
  · exact fun E he => (residual_ok hl (fun F hf => (hr i F hf).2.2) E he).2.2
  have hu : C \ S ⊆ W := sdiff_subset.trans hw
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu))
    (by have hd₀ := hd i; have hx₀ := hq i; positivity)) (hm i)

end Decision
end
end Flagship.Containers.Routing
