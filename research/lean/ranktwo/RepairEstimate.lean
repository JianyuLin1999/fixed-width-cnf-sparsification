import RepairPairs
import RepairScalar

/-!
# An upper certificate for a graph and its edited versions
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def Estimate (H : Graph V) (W : Finset V) (w : V → ℝ) (t e : ℝ) :=
  ∃ T, Costly H w T ∧ Dloss H W w t ≤ (t-rebate t)*T + upperRate t*e

theorem Estimate.edit (hc : Estimate G W w t e) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hr : ranked H W 2) (hb : Based G W) (hf : Loopless (H \ G)) :
    Estimate H W w t (e + 2*(Fragments.price w (H \ G) + Fragments.price w (G \ H))) := by
  obtain ⟨T,hp,hh⟩ := hc
  refine ⟨_,costly_trim hw hb hp H,?_⟩
  have ha : t^2 ≤ 2*upperRate t := by unfold upperRate; nlinarith
  have hg : t - rebate t ≤ 2*upperRate t := by unfold upperRate; nlinarith [rebate_pos ht]
  linarith only [loss_trim hr hb hf hw ht.le,hh,
    mul_le_mul_of_nonneg_right ha (nn hw (H \ G)),
    mul_le_mul_of_nonneg_right hg (nn hw (G \ H))]

theorem Estimate.join (hx : Estimate H A w t a) (hy : Estimate G B w t b)
    (hw : ∀ i, 0 < w i) (ht : 0 < t) (ha : Based H A) (hb : Based G B) (hd : Disjoint A B) :
    Estimate (H ∪ G) (A ∪ B) w t (a+b) := by
  obtain ⟨x,hx,h₁⟩ := hx
  obtain ⟨y,hy,h₂⟩ := hy
  refine ⟨_,disjoint_cost ha hb hd hx hy hw,?_⟩
  rw [disjoint_loss hw ht.le ha hb hd]
  linarith only [h₁,h₂]

theorem estimate_rectangle (hw : ∀ i, 0 < w i) (ht : 0 < t) (hd : Disjoint A B) :
    Estimate (rectangle A B) (A ∪ B) w t (skew (vol w A) (vol w B)) := by
  refine ⟨_,rectangle_cost hw hd,?_⟩
  have hh := log_le_log (exp_pos _) (kernel_cost ht (vol_nn hw A) (vol_nn hw B))
  rw [log_exp] at hh
  rw [Dloss,rectangle_law hd]
  linarith only [hh]

theorem estimate_clear (hr : ranked H W 2) (hf : Loopless H) (hw : ∀ i, 0 < w i)
    (ht : 0 < t) : Estimate H W w t (links H w W W) := by
  refine ⟨_,zero_cost hw H,?_⟩
  rw [links,cross_total hr hf,mul_zero,zero_add]
  apply (pairs_cost hr hf hw ht.le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold upperRate; nlinarith) (nn hw H)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
