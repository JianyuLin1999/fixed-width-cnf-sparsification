import WindowScale
import CappedSwitch

/-!
# A test only at the critical inclusion probability on a small interval

The size of the interval may depend on the density and the rank. The
universe quantifier allows each instance to be tested on its finite clones.
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Window
universe u
variable {V : Type u} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {a b t β p q δ κ : ℝ} {r : ℕ}
variable {m : ℕ}

/-- At inclusion probability p, the test price here is exactly p / κ. -/
def Thin (r : ℕ) (κ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∃ ε : ℝ, 0 < ε ∧
    ∀ (a : ℝ), 0 < a → a < ε →
    ∀ (U : Type u) [Fintype U] (D : Finset U) (A : Graph U), ranked A D r →
    Heavy (chance a / κ) (4 * δ * (chance a / κ) * D.card) A →
      δ * chance a * D.card ≤ loss (odds a) A D

def AllPrices (r : ℕ) (κ : ℝ) : Prop :=
  ∀ (U : Type u) [Fintype U] (q : ℝ), 0 < q → Intensity U r q κ 4

theorem boundary [Fintype V] (hk : 0 < κ) (hq : 0 < q)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (h : Thin.{u} r κ)
    (hr : ranked H W r) (hh : Heavy q (4 * δ * q * W.card) H) :
    δ * (κ*q) * W.card ≤ loss (odds (κ*q)) H W := by
  obtain ⟨ε,he,ht⟩ := h δ hd hd'
  have hp := mul_pos hk hq
  apply endpoint hr.base hp.le
  intro a ha
  obtain ⟨m,hm,hm',hc⟩ := trials hp ha (hp.trans ha) he
  change κ*q/m ≤ chance (a/m) at hc
  have hs : q/m ≤ chance (a/m) / κ := (le_div_iff₀' hk).mpr (by rwa [←mul_div_assoc])
  have hu : ranked (blow H m) (W ×ˢ univ) r := fun _ hx => within hx hr
  have hv := ht _ (by have := hp.trans ha; positivity) hm' _ _ _ hu
    (raise (by positivity : 0 < q/m) hs (price_step hm hq.le hh))
  unfold odds at hv
  rw [preserve hm,card_product,card_univ,Fintype.card_fin,Nat.cast_mul] at hv
  refine le_trans ?_ hv
  calc
    _ ≤ δ * (chance (a/m) * m) * W.card := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity : (0:ℝ) < m)).mp hc) hd.le) (by positivity)
    _ = _ := by ring

end Window
end
end Flagship.Containers.Routing
