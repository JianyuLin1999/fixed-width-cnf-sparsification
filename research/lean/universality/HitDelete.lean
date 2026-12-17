import HitLifting

/-!
# A cut-time estimate for the complement of the uncovered set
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

def stranded (Δ s : ℕ) (R : Finset (Host n)) : Prop :=
  ∃ G ∈ R, isolatedCount Δ G = s ∧ ¬AllDegree (inside (keep s (unhit Δ G)) G) Δ

def strandedRate (n Δ s : ℕ) := mean (pairs n) fun R => mark (stranded Δ s R)

def fault (Δ s n : ℕ) (_ : Finset (Fin n)) (Q : Finset (Host (n-s))) := mark (late Δ Q)

theorem fault_bound (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (x : ℝ) (s : ℕ) :
    Tendsto (fun n => trial n (window n Δ x) (Twins.toll Δ s (fault Δ s n))) atTop (𝓝 0) := by
  refine Twins.toll_limit hΔ x s (fault Δ s) (fun n S R => ⟨mark_nonneg _,by unfold fault mark; split <;> norm_num⟩) ?_
  intro η hη
  filter_upwards [((from_coverage hΔ hi).comp (tendsto_sub_atTop_nat s)).eventually_le_const hη]
    with n hh
  exact fun _ _ => hh

theorem stranded_cases (hr : Run (pairs n) R) (hb : B ∈ R) (Δ s : ℕ) :
    mark (stranded Δ s R) ≤
      mark (isolatedCount Δ B ≤ s) + Twins.toll Δ s (fault Δ s n) B R := by
  have ht : 0 ≤ Twins.toll Δ s (fault Δ s n) B R := toll_nn _ (fun _ _ => mark_nonneg _) _ _
  by_cases hh : stranded Δ s R
  · rw [show mark (stranded Δ s R) = 1 from if_pos hh]
    obtain ⟨G,hg,hs,hu⟩ := hh
    rcases hr.chain hg hb with h|h
    · rw [show mark (isolatedCount Δ B ≤ s) = 1 from if_pos ((count_anti h _).trans hs.le)]
      exact le_add_of_nonneg_right ht
    apply le_add_of_nonneg_of_le (mark_nonneg _)
    have he : (unhit Δ G).card = s := hs
    have hl : late Δ (subrun (keep s (unhit Δ G)) R) :=
      ⟨_,mem_image_of_mem _ hg,covered_inside (keep_eq he),hu⟩
    have hn : unhit Δ G ∈ layer n s := mem_powersetCard.mpr ⟨subset_univ _,he⟩
    refine le_trans ?_ (single_le_sum (f:=fun S => mark (S ⊆ unhit Δ B) *
      fault Δ s n S (subrun (keep s S) R))
      (fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)) hn)
    simp [fault,mark,hit_more h Δ,hl]
  rw [show mark (stranded Δ s R) = 0 from if_neg hh]
  exact add_nonneg (mark_nonneg _) ht

theorem stranded_bound (hp : 0 ≤ p) (hu : p ≤ 1) (Δ s : ℕ) :
    strandedRate n Δ s ≤
      (coin (pairs n) p fun G => mark (isolatedCount Δ G ≤ s)) +
        trial n p (Twins.toll Δ s (fault Δ s n)) := by
  rw [strandedRate,←trial_ordering p,←trial_base,←trial_add]
  exact trial_order hp hu fun _ _ _ hr hb => stranded_cases hr hb Δ s

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
