import BoxPlan

/-!
# An arithmetic step in the entropy integral
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]


variable {t z : State} {P : ℝ}

theorem step (hk : 1 ≤ Fintype.card J) (hc : Trade (Fintype.card J) t η c P)
    (ha : z.a = t.a) (hp : z.p < t.p) (hd : t.p-z.p ≤ η*c/2) :
    Achievable J t z ((t.p-z.p)*P) := by
  obtain ⟨α,hα,ha',h⟩ := tune hk hc
  obtain ⟨σ,hs,hs'⟩ := exists_between ha'
  refine ⟨σ,hα.trans hs,hs',fun δ he => ?_⟩
  filter_upwards [h _ he,dominate 0 hs (Fintype.card J),eventually_gt_atTop (0:ℝ)]
    with L hL hJ hl
  obtain ⟨s,b,m,hf,hprice,hsz,hb⟩ := hL
  have hs := hf.side
  have hm := hf.site
  have : NeZero s := ⟨by omega⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨M,hM,hb'⟩ := one_stage hf ha hp hd
  refine ⟨Site s m,_,inferInstance,inferInstance,inferInstance,inferInstance,M,M.monotone hM ?_,?_,?_⟩
  · have hw : 0 < wage (Fintype.card J) s t η := by
      unfold wage
      exact mul_pos (sub_pos.mpr hf.slack) (pow_pos (by exact_mod_cast hs) _)
    rw [div_le_div_iff₀ hw (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hprice (sub_nonneg.mpr hp.le)]
  · simpa [Site] using hsz
  simp only [pow_zero,mul_one] at hJ
  apply le_trans (Nat.cast_le.mpr hb')
  simp only [Site,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans hJ)
    (by positivity)

namespace State
variable (t : State)

def potential := t.θ * log t.θ - t.a*log t.a - t.p*log t.p

end State

end
end Typical.Boxes
