import HitLoss

/-!
# Deleting vertices cannot destroy too many first cliques on average
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

theorem vertex_budget (hn : 0 < n) (k : ℕ) (v : Fin n) :
    ∑ U ∈ layer n k, mark (v ∈ U) ≤ ((layer n k).card:ℝ) * ((k:ℝ)/n) := by
  have ht := sample_le hn (le_refl k) {v}
  rw [card_singleton,pow_one,above] at ht
  rw [sum_mark]
  simpa only [singleton_subset_iff] using ht

theorem witness_budget (hn : 0 < n) (k : ℕ) (hs : S.card ≤ d) :
    ((layer n k).card:ℝ) ≤ (∑ U ∈ layer n k, mark (Disjoint S U)) +
      d * ((layer n k).card * ((k:ℝ)/n)) := by
  have hc : (∑ U ∈ layer n k, ∑ v ∈ S, mark (v ∈ U)) ≤
      d * ((layer n k).card * ((k:ℝ)/n)) := by
    rw [sum_comm]
    refine (sum_le_sum (fun v _ => vertex_budget hn k v)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [←sum_add_distrib]
  conv_lhs => rw [←mul_one ((layer n k).card:ℝ),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun U _ => ?_
  by_cases h : Disjoint S U
  · rw [mark_true h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mark_nonneg _)
  obtain ⟨v,hv,hU⟩ := not_disjoint_iff.mp h
  refine le_trans ?_ (le_add_of_nonneg_left (mark_nonneg _))
  refine le_trans ?_ (single_le_sum (f:=fun v => mark (v ∈ U)) (fun _ _ => mark_nonneg _) hv)
  exact (mark_true hU).symm.le

theorem kept_average (hn : 0 < n) (hr : Run (pairs n) R) (B : Host n) (Δ k : ℕ) :
    ((layer n k).card:ℝ) * (isolatedCount Δ B) ≤
      (∑ U ∈ layer n k, ((intact Δ B R U).card:ℝ)) +
      (layer n k).card * ((↑(Δ+1:ℕ) * ((k:ℝ)/n)) * (isolatedCount Δ B)) := by
  have h := sum_le_sum (s:=unhit Δ B) fun v _ => witness_budget hn k (first_spec hr v Δ).2.1
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at h
  simp_rw [sum_mark] at h
  unfold isolatedCount intact
  convert h using 1 <;> first | rfl | ring

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
