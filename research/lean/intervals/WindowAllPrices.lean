import WindowThin

/-!
# The critical small-interval estimate gives the untruncated price inequality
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


theorem prices (hk : 0 < κ) (h : Thin.{u} r κ) : AllPrices.{u} r κ := by
  intro U _ q hq W H hr
  have hb : Based H W := ranked.base (r:=r) hr
  obtain ⟨G,hg,hh⟩ := optimum hb q
  refine ⟨G,hg,?_⟩
  change κ * bill q G ≤ 4 * loss (odds (κ*q)) H W
  rcases (bill_pos hq.le G).eq_or_lt with h₀|h₀
  · rw [←h₀,mul_zero]
    exact mul_nonneg (by norm_num) (nonneg_loss (mul_pos hk hq).le hb)
  have hcap := cap hb hq.le hh
  have hn : 0 < q * W.card := h₀.trans_le hcap
  let d := bill q G / (4 * (q * W.card))
  have hd : 0 < d := div_pos h₀ (by positivity)
  have hu : d ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 4*(q*W.card))).mpr (by linarith)
  have he : 4 * d * q * W.card = bill q G := by
    rw [show 4*d*q*W.card = d * (4*(q*W.card)) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  have hh' : Heavy q (4 * d * q * W.card) H := by rwa [he]
  have ht := boundary hk hq hd hu h (r:=r) (H:=H) (W:=W) hr hh'
  linarith only [ht,congrArg (fun x => κ*x) he]

end Window
end
end Flagship.Containers.Routing
