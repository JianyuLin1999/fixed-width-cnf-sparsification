import HitDelete

/-!
# Universality on all covered vertices once only boundedly many are uncovered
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

open Twins

theorem lower_cut (s : ℕ) :
    Tendsto (fun x : ℝ => poissonLE (Real.exp (-x)) s) atBot (𝓝 0) := by
  have ht (i : ℕ) : Tendsto (fun x : ℝ => poissonOne (Real.exp (-x)) i) atBot (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)).div_const (i.factorial:ℝ)
    simpa only [comp_def,poissonOne,monoTerm,zero_div,div_mul_eq_mul_div] using h
  simpa only [poissonLE,sum_const_zero] using
    tendsto_finsetSum (range (s+1)) (fun i _ => ht i)

theorem delete_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (s : ℕ) :
    Tendsto (fun n => strandedRate n Δ s) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    refine Eventually.of_forall fun n => hy.trans_le ?_
    rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro ε he
  obtain ⟨x,hx⟩ := ((lower_cut s).eventually_lt_const he).exists
  have hh := (window_poisson hΔ x s).add (fault_bound hΔ hi x s)
  rw [add_zero] at hh
  filter_upwards [window_bounds hΔ x,hh.eventually_lt_const hx] with n hp hu
  exact (stranded_bound hp.1 hp.2.2.1 Δ s).trans_lt hu

def unpaid (Δ h : ℕ) (R : Finset (Host n)) :=
  ∃ s ≤ h, stranded Δ s R

def unpaidRate (n Δ h : ℕ) := mean (pairs n) fun R => mark (unpaid Δ h R)

theorem unpaid_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) :
    Tendsto (fun n => unpaidRate n Δ h) atTop (𝓝 0) := by
  have hl := tendsto_finsetSum (range (h+1)) fun s _ => delete_limit hΔ hi s
  rw [sum_const_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
  · intro n
    rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro n
  simp only [unpaidRate,strandedRate,←mean_sum _ _ (fun s R => mark (stranded Δ s R))]
  refine mean_order fun R _ => ?_
  by_cases hh : unpaid Δ h R
  · rw [show mark (unpaid Δ h R) = 1 from if_pos hh]
    obtain ⟨s,hs,hf⟩ := hh
    exact le_trans (show (1:ℝ) ≤ mark (stranded Δ s R) by simp [mark,hf])
      (single_le_sum (f:=fun s => mark (stranded Δ s R)) (fun _ _ => mark_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rw [show mark (unpaid Δ h R) = 0 from if_neg hh]
  exact sum_nonneg fun _ _ => mark_nonneg _

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
