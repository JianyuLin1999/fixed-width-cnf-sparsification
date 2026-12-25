import EdgeContact

/-!
# Equality forces the full edge bill to be optimal
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem tight.loopless (he : tight H W w t T) (hr : ranked H W 2)
    (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w T) : Loopless H :=
  no_loops hr.base hw ht (rebate_pos ht) (rebate_le ht.le) (he.exposed hr hw ht hc)

theorem tight.point (he : tight H W w t T) (hr : ranked H W 2)
    (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w T) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ C ⊆ W, 2*T ≤ charge H W w t θ C)
    (hx : X ⊆ W) (hl : Legal H X) : 2*T = charge H W w t θ (blocked H W X) := by
  have hs := (charge_mean hr hw ht (he.exposed hr hw ht hc) hθ).trans_eq (he.paid_eq hr hw ht hc).symm
  rw [survive,←Profile.times] at hs
  have hi := point_eq hw ht (fun Y _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h _ (block_sub H W Y)) (ok_nn H Y)) hs hx
  simpa only [okay,if_pos hl,mul_one,one_mul] using hi

theorem tight.full (he : tight H W w t T) (hr : ranked H W 2)
    (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w T) :
    T = Fragments.price w H := by
  have ho := he.loopless hr hw ht hc
  have hb := he.exposed hr hw ht hc
  obtain ⟨θ,hθ,h⟩ := cost_bound hr ho hw hc ht (fun _ hi => degree_log hr.base hw ht hb hi)
  have hi := he.point hr hw ht hc hθ h (empty_subset _) hr.base.empty_ok
  have hz : blocked H W ∅ = ∅ := by
    ext i
    have hl : Legal H {i} := (legal_at hr ho hr.base.empty_ok i).2 (by simp)
    simp [blocked,hl]
  rw [hz,charge,localGap,globalGap] at hi
  simp only [sum_empty,sdiff_empty,cross_total hr ho w] at hi
  linarith only [hi]

theorem sparse_of_full (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w (Fragments.price w H)) (i : V) :
    deg H W w i ≤ 1 := by
  have hh : Hits (outside H {i}) (outside H {i}) :=
    ⟨fun E he => ⟨E,he,Subset.rfl⟩,fun E he => (hr E (mem_filter.mp he).1).1⟩
  have hb := outside_budget hw hc {i} _ hh
  have ha : w i * deg H W w i + Fragments.price w (outside H {i}) = Fragments.price w H := by
    rw [←Pair.cap_rows,Pair.incident hr ho w,Fragments.price,outside,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun E _ => ?_
    by_cases hi : i ∈ E <;> simp [hi]
  rw [sum_singleton] at hb
  apply le_of_mul_le_mul_left _ (hw i)
  linarith only [ha,hb]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
