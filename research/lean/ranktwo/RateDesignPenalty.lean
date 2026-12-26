import RateDesignResidual

/-!
# On sparse rectangles, a bipartite block never beats clearing
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {a b c d δ e : ℝ}

theorem clear_numeric (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 4 ≤ d) (he : δ ≤ 1/16)
    (hc : c ≤ a*b) (hu : c ≤ a*b/d + δ) : 4*c ≤ 2*a*b + skew a b := by
  have hh : a + b ≤ 2*a*b + skew a b := by
    unfold skew
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (1-b)) ha,
      mul_le_mul_of_nonneg_left (le_abs_self (1-a)) hb]
  rcases le_total (1/4) (a*b) with hm|hm
  · have h := div_le_div_of_nonneg_left (mul_nonneg ha hb) (by norm_num) hd
    linarith only [hm,he,hu,h,skew_nn ha hb]
  have h : 4*(a*b) ≤ a+b := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_right hm (mul_nonneg ha hb)]
  exact (show 4*c ≤ a+b by linarith only [h,hc]).trans hh

variable {V : Type*} [DecidableEq V] {H : Graph V} {U : Finset V} {w : V → ℝ}

def Flat (H : Graph V) (w : V → ℝ) (d δ : ℝ) : Prop :=
  ∀ A B, |links H w A B - vol w A * vol w B / d| ≤ δ

theorem Flat.clear_bound (h : Flat H w d δ) (hw : ∀ v, 0 < w v)
    (hd : 4 ≤ d) (he : δ ≤ 1/16) (p : Forest H w U e) :
    links H w U U ≤ e := by
  induction p with
  | clear => exact le_rfl
  | block A B hAB _ =>
    have hm : links H w A B ≤ vol w A * vol w B / d + δ := by
      linarith only [(abs_le.mp (h A B)).2]
    have hh := clear_numeric (vol_nn hw A) (vol_nn hw B) hd he (links_cap hw H A B) hm
    rw [links_union hAB,offer]
    linarith only [hh]
  | join hAB _ _ hi hj =>
    rw [links_union hAB]
    exact add_le_add_left (add_le_add hi hj) _

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
