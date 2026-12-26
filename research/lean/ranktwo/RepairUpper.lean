import RepairBridge
import RepairErase

/-!
# Every layout controls the logarithmic loss above the sharp curve
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem Layout.estimate (p : Layout H w W e) (hr : ranked H X 2)
    (hw : ∀ i, 0 < w i) (ht : 0 < t) : Estimate (Routing.induced H W) W w t e := by
  induction p with
  | clear A hf =>
    rw [(induced_agrees H A).links_eq Subset.rfl Subset.rfl]
    exact estimate_clear (induced_rank hr A) (induced_free hf) hw ht
  | block A B hd hf => exact estimate_block hw ht hr hd hf
  | join hd _ _ ia ib => exact estimate_split hw ht hr hd ia ib
  | erase A hd _ ib => exact estimate_erase hw ht hr hd ib

theorem Layout.upper (p : Layout H w W e) (hr : ranked H W 2)
    (hw : ∀ i, 0 < w i) (ht : 0 < t) (hc : Hits G H) :
    Dloss H W w t ≤ (t-rebate t)*Fragments.price w G + upperRate t*e := by
  have hh := p.estimate hr hw ht
  have he : Routing.induced H W = H := filter_eq_self.mpr fun E h => (hr E h).2.1
  rw [he] at hh
  obtain ⟨T,hp,hh⟩ := hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hp G hc) (curve_pos ht).le) le_rfl)

/-- The upper bound is valid for every integral test cover. -/
theorem upper (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t) (hc : Hits G H) :
    Dloss H W w t ≤ (t-rebate t)*Fragments.price w G + upperRate t*rho H w W := by
  rw [←sub_le_iff_le_add',mul_comm (upperRate t),←div_le_iff₀ (upperRate_pos ht)]
  refine rho_ge fun _ p => (div_le_iff₀ (upperRate_pos ht)).mpr ?_
  linarith only [p.upper hr hw ht hc]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
