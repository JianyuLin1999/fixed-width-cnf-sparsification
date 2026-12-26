import RepairInterval
import RepairNormal

/-!
# Near equality at one time implies near equality throughout a compact interval
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def factor (s b : ℝ) := max (b/(s-rebate s)) (upperRate b/strength s)

theorem factor_pos (hs : 0 < s) (hb : 0 < b) : 0 < factor s b :=
  (div_pos hb (curve_pos hs)).trans_le (le_max_left _ _)

theorem transfer (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hc : Costly H w T)
    (hs : 0 < s) (ht : 0 < t) (hb : t ≤ b) :
    slack H W w t T ≤ factor s b * slack H W w s T := by
  obtain ⟨G,hg,hp⟩ := Precision.optimum hr.base hw
  have hh := to_hits hg
  have ha := (stability hr hw ht hh hp T).2
  have hl := (stability hr hw hs hh hp T).1
  have h₁ : t-rebate t ≤ factor s b * (s-rebate s) :=
    (show t-rebate t ≤ b by linarith [rebate_pos ht]).trans
      ((div_le_iff₀ (curve_pos hs)).mp (show b/(s-rebate s) ≤ factor s b from le_max_left _ _))
  have h₂ : upperRate t ≤ factor s b * strength s := by
    apply le_trans (b:=upperRate b) (by unfold upperRate; nlinarith)
    exact (div_le_iff₀ (strength_pos hs)).mp (le_max_right _ _)
  linarith only [ha,mul_le_mul_of_nonneg_left hl (factor_pos hs (ht.trans_le hb)).le,
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (hc G hh)),
    mul_le_mul_of_nonneg_right h₂ (rho_nn hw H W)]

theorem simultaneous (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hc : Costly H w T)
    (hs : 0 < s) (hh : slack H W w s T ≤ δ) (b : ℝ) :
    ∀ t ∈ Set.Ioc (0:ℝ) b, slack H W w t T ≤ factor s b * δ := by
  intro t ht
  exact (transfer hr hw hc hs ht.1 ht.2).trans
    (mul_le_mul_of_nonneg_left hh (factor_pos hs (ht.1.trans_le ht.2)).le)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
