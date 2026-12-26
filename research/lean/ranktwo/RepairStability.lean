import RepairUpper
import RepairLower

/-!
# Two-sided stability, including arbitrary price thresholds
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def slack (H : Graph V) (W : Finset V) (w : V → ℝ) (t T : ℝ) :=
  Dloss H W w t - (t-rebate t)*T

theorem stability (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hh : Hits G H) (hc : Costly H w (Fragments.price w G)) (T : ℝ) :
    (t-rebate t)*(Fragments.price w G-T) + strength t*rho H w W ≤ slack H W w t T ∧
    slack H W w t T ≤ (t-rebate t)*(Fragments.price w G-T) + upperRate t*rho H w W := by
  unfold slack
  constructor <;> linarith only [lower hr hw ht hc,upper hr hw ht hh]

theorem sharp_stability (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t) :
    ∃ τ, Costly H w τ ∧ (∃ G, Hits G H ∧ Fragments.price w G = τ) ∧
      strength t*rho H w W ≤ slack H W w t τ ∧ slack H W w t τ ≤ upperRate t*rho H w W := by
  obtain ⟨G,hg,hc⟩ := Precision.optimum hr.base hw
  refine ⟨_,hc,⟨G,to_hits hg,rfl⟩,?_⟩
  simpa only [sub_self,mul_zero,zero_add] using
    stability hr hw ht (to_hits hg) hc (Fragments.price w G)

theorem zero_iff (hr : ranked H W 2) (hw : ∀ i, 0 < w i) :
    rho H w W = 0 ↔ ∃ n : ℕ, Blocks w W H n := by
  constructor
  · intro hz
    obtain ⟨T,hc,_,hl,hu⟩ := sharp_stability hr hw one_pos
    rw [hz,mul_zero,slack] at hl hu
    have hh : survive H W w 1 = exp (-((1-rebate 1)*T)) := by
      have hp := (Profile.safe hr.base (by norm_num : (0:ℝ) ≤ 1) (fun i _ => hw i)).1
      refine (exp_log hp).symm.trans (congrArg exp ?_)
      unfold Dloss at hl hu
      linarith only [hl,hu]
    obtain ⟨n,_,h⟩ := (equality hr hw one_pos).mp ⟨hc,hh⟩
    exact ⟨n,h⟩
  rintro ⟨n,hb⟩
  obtain ⟨hc,he⟩ := (equality (T:=(n:ℝ)) hr hw one_pos).mpr ⟨n,rfl,hb⟩
  have hh := lower hr hw one_pos hc
  rw [Dloss,he,log_exp,neg_neg] at hh
  apply le_antisymm _ (rho_nn hw H W)
  apply le_of_mul_le_mul_left _ (strength_pos one_pos)
  linarith only [hh]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
