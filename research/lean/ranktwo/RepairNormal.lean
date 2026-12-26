import RepairForest
import RepairMinimum
import RepairStability

/-!
# An optimal partition after one deletion, with a version for near-extremizers
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem minimum (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) :
    ∃ U ⊆ W, ∃ c, Forest H w U c ∧ vol w (W \ U) + c = rho H w W := by
  obtain ⟨U,hs,c,p,hc⟩ := (attained hw H W).normalize hw
  exact ⟨U,hs,c,p,le_antisymm (by linarith only [hc,vol_sub hs w]) (p.bound hw hs)⟩

theorem repair (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t) (hc : Costly H w T)
    (hh : slack H W w t T ≤ δ) :
    ∃ U ⊆ W, ∃ c, Forest H w U c ∧ vol w (W \ U) + c ≤ δ / strength t := by
  obtain ⟨U,hs,c,p,he⟩ := minimum hw H W
  refine ⟨U,hs,c,p,?_⟩
  rw [he,le_div_iff₀ (strength_pos ht)]
  unfold slack at hh
  linarith only [hh,lower hr hw ht hc]

theorem reverse_repair (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hh : Hits G H) (hs : U ⊆ W) (p : Forest H w U c) :
    slack H W w t (Fragments.price w G) ≤ upperRate t * (vol w (W \ U) + c) := by
  unfold slack
  linarith only [upper hr hw ht hh,mul_le_mul_of_nonneg_left (p.bound hw hs) (upperRate_pos ht).le]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
