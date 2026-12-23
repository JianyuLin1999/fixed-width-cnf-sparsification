import PairFractional
import DyadGround

/-!
# Saturating every edge in graphs of weighted degree at most one
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Precision Precision.Dyad Profile

theorem cap_rows (H : Graph V) (W : Finset V) (w : V → ℝ) (v : V) :
    ∑ y ∈ W, cap H w v y = w v * deg H W w v := by
  rw [deg,adj,mul_sum,sum_filter]
  rfl

theorem incident (hr : ranked H W 2) (ho : Loopless H) (w : V → ℝ) (v : V) :
    ∑ y ∈ W, cap H w v y = ∑ E ∈ H, if v ∈ E then ∏ i ∈ E, w i else 0 := by
  rw [cap_rows,deg,mul_sum,←sum_filter]
  apply sum_bij (fun y _ => {v,y})
  · exact fun y hy => mem_filter.mpr ⟨(adj_mem.mp hy).2,mem_insert_self _ _⟩
  · intro y hy z hz he
    exact mem_singleton.mp ((mem_insert.mp (he ▸ (mem_insert_of_mem (mem_singleton_self y)) :
      y ∈ ({v,z} : Finset V))).resolve_left (distinct ho hy).symm)
  · intro E he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨y,hy,hE⟩ := pair_of_mem hr ho he hv
    exact ⟨y,hy,hE.symm⟩
  · intro y hy
    exact (prod_pair (distinct ho hy)).symm

theorem cap_total (hr : ranked H W 2) (ho : Loopless H) (w : V → ℝ) :
    Capacity.value W W (cap H w) = 2 * price w H := by
  unfold Capacity.value price
  simp_rw [incident hr ho w]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro E he
  obtain ⟨v,hv⟩ := (hr E he).1
  obtain ⟨y,hy,hE⟩ := pair_of_mem hr ho he hv
  rw [←sum_filter,show W.filter (fun v => v ∈ E) = E by
    ext i
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => (hr _ he).2.1 h]
  rw [sum_const,nsmul_eq_mul,hE,card_pair (distinct ho hy)]
  norm_num

theorem sparse (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ v, 0 < w v)
    (ht : 0 < t) (hd : ∀ v ∈ W, deg H W w v ≤ 1) :
    survive H W w t ≤ Real.exp (-(rateCurve 2 t * price w H)) := by
  have h (v : V) (hv : v ∈ W) : ∑ y ∈ W, cap H w v y ≤ w v := by
    rw [cap_rows]
    exact mul_le_of_le_one_right (hw v).le (hd v hv)
  have hf : Capacity.Feasible W W w w (cap H w) (cap H w) := by
    refine ⟨⟨cap_nn hw H,le_rfl⟩,h,fun v hv => le_trans ?_ (h v hv)⟩
    apply le_of_eq
    exact sum_congr rfl fun i _ => by simp only [cap,pair_comm i v,mul_comm (w i)]
  simpa only [cap_total hr ho, mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    using fractional hw ht hf

end
end Flagship.Containers.Routing.Pair
