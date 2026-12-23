import WindowAllPrices
import TreeWindow

/-!
# At fixed rank and multiplier, three avoidance statements are equivalent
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


/-- The density estimate with the original price and probability restrictions. -/
def Estimate (r : ℕ) (κ : ℝ) : Prop :=
  ∀ (U : Type u) [Fintype U] (D : Finset U) (A : Graph U), ranked A D r →
    ∀ (q δ p : ℝ), 0 < q → q < δ → δ < 1/2 → κ*q ≤ p → p ≤ 1 →
    Heavy q (4 * δ * q * D.card) A →
      coin D p (okay A) ≤ Real.exp (-(δ*p*D.card))

theorem thin (hk : 0 < κ) (h : Estimate.{u} r κ) : Thin.{u} r κ := by
  intro d hd hd'
  refine ⟨κ*d,mul_pos hk hd,?_⟩
  intro a ha hu U _ D A hr hh
  have hp : 0 < chance a := chance_pos ha
  have hq : chance a / κ < d := (div_lt_iff₀' hk).mpr
    (lt_of_le_of_lt (by rw [chance]; linarith [Real.add_one_le_exp (-a)]) hu)
  have hm : chance a ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have he := h U D A hr _ _ _ (div_pos hp hk) hq (by linarith)
    (by field_simp; exact le_rfl : κ * (chance a / κ) ≤ chance a) hm hh
  rw [coin_intensity] at he
  obtain ⟨hx,hl⟩ := log_okay (fun E hE => (hr E hE).1) ha.le D
  linarith only [hl,(Real.log_le_iff_le_exp hx).mpr he]

theorem unrestricted [Fintype V] (hk : 0 < κ) (h : AllPrices.{u} r κ)
    (hr : ranked H W r) (hq : 0 < q) (hp : κ*q ≤ p) (hp' : p ≤ 1)
    (hh : Heavy q (4 * δ * q * W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have hu := extend hk hq hp (h V) hr hh
  exact (probability_bound ((mul_pos hk hq).le.trans hp) hp' hr.base).trans
    (Real.exp_le_exp.mpr (neg_le_neg hu))

theorem equivalence (hk : 0 < κ) :
    (Estimate.{u} r κ ↔ AllPrices.{u} r κ) ∧ (Thin.{u} r κ ↔ Estimate.{u} r κ) := by
  have hl : AllPrices.{u} r κ → Estimate.{u} r κ := by
    intro h U _ D A hr q d p hq _ _ hp hp' hh
    exact unrestricted hk h hr hq hp hp' hh
  exact ⟨⟨fun h => prices hk (thin hk h),hl⟩,
    ⟨fun h => hl (prices hk h),thin hk⟩⟩

end Window
end
end Flagship.Containers.Routing
