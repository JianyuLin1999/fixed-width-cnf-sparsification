import LastFixed

/-!
# All prefixes and every bounded omission count, with the exact residue correction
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

def exception (Δ h : ℕ) (R : Finset (Host n)) :=
  ∃ k ≤ h, failure Δ (k+1) R

def risk (n Δ h : ℕ) := mean (pairs n) fun R => mark (exception Δ h R)

theorem risk_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) :
    Tendsto (fun n => risk n Δ h) atTop (𝓝 0) := by
  have hl := tendsto_finsetSum (range (h+1)) fun k _ => fixed_limit hΔ hi (Nat.succ_pos k)
  rw [sum_const_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
  · intro n
    rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro n
  simp only [risk,failureRate,←mean_sum _ _ (fun k R => mark (failure Δ (k+1) R))]
  refine mean_order fun R _ => ?_
  by_cases hh : exception Δ h R
  · rw [mark_true hh]
    obtain ⟨k,hk,hf⟩ := hh
    exact le_trans (mark_true hf).ge (single_le_sum (f:=fun k => mark (failure Δ (k+1) R))
      (fun _ _ => mark_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [mark_false hh]
  exact sum_nonneg fun _ _ => mark_nonneg _

def full (Δ h : ℕ) (R : Finset (Host n)) :=
  ∀ k ≤ h, exactOn (n-k) Δ (Pivot.cutoff n k Δ) R

theorem criterion (ha : sandwich Δ h R) (hb : ¬exception Δ h R) : full Δ h R := by
  intro k hk G hg
  obtain ⟨hl,hu⟩ := ha k hk G hg
  refine ⟨hu,fun hc => ?_⟩
  by_cases h : isolatedCount Δ G ≤ k
  · exact hl h
  unfold Pivot.cutoff extra at hc
  split at hc
  · omega
  next hd =>
    have hs : isolatedCount Δ G = k+1 := by omega
    have he : n-(k+1)+1 = n-k := by
      have h' : isolatedCount Δ G ≤ n := by
        simpa [isolatedCount] using card_le_card (subset_univ (unhit Δ G))
      omega
    exact by_contra fun hf => hb ⟨k,hk,by rw [he];exact mt Nat.mod_eq_zero_of_dvd hd,
      G,hg,hs,by rwa [he]⟩

theorem every_prefix (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) :
    Tendsto (fun n => mean (pairs n) fun R => mark (full Δ h R)) atTop (𝓝 1) := by
  have hl := (both_sides hΔ hi h).sub (risk_limit hΔ hi h)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    simp only [risk,sub_le_iff_le_add,←mean_add]
    exact mean_order fun R _ => split_le fun ha => or_iff_not_imp_right.mpr (criterion ha)
  intro n
  rw [←mean_const (pairs n) 1]
  exact mean_order fun _ _ => mark_one _

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
