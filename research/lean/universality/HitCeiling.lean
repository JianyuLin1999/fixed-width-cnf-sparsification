import HitLonely

/-!
# All necessary obstructions at once, over every prefix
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

theorem paired_limit (hΔ : 2 ≤ Δ) (h : ℕ) :
    Tendsto (fun n => pairedRate n Δ h) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    refine Eventually.of_forall fun n => hy.trans_le ?_
    rw [←mean_const (pairs n) 0]
    exact mean_order fun _ _ => mark_nonneg _
  intro ε he
  obtain ⟨x,hx⟩ := ((lower_cut h).eventually_lt_const (half_pos he)).exists
  obtain ⟨y,hy⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (half_pos he)).exists
  have hz : missingLaw y < ε/2 :=
    lt_of_le_of_lt (by unfold missingLaw coveredLaw; linarith [Real.add_one_le_exp (-Real.exp (-y))]) hy
  have hh := ((window_poisson hΔ x h).add (missing_limit hΔ y)).add
    (((window_zero hΔ x).add (window_zero hΔ y)).mul (window_moments hΔ x 2))
  rw [zero_add,zero_mul,add_zero] at hh
  filter_upwards [window_bounds hΔ x,window_bounds hΔ y,
    hh.eventually_lt_const (show poissonLE (Real.exp (-x)) h + missingLaw y < ε by linarith)]
    with n hp hq ht
  exact (paired_estimate hp.1 hp.2.2.1 hq.1 hq.2.2.1 n Δ h).trans_lt ht

theorem rough_needed (hu : UniversalOn G m Δ) :
    isolatedCount Δ G ≤ n-m+Δ := by
  obtain ⟨S,T,hs,ht,_,hu⟩ := fillTest_copy hu
  have he := card_le_card hu
  rw [ht] at he
  have hx := card_le_card (sdiff_subset_sdiff (subset_univ (unhit Δ G)) (Subset.refl S))
  rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hs] at hx
  rw [isolatedCount,←card_sdiff_add_card_inter _ S]
  have hl := Nat.mod_lt m (show 0 < Δ+1 by omega)
  omega

theorem prefix_needed (hf : ¬paired Δ (h+Δ) R) (hg : G ∈ R) (hk : k ≤ h)
    (hu : UniversalOn G (n-k) Δ) : isolatedCount Δ G ≤ Pivot.cutoff n k Δ := by
  have ha := rough_needed hu
  have hm : isolatedCount Δ G ≤ h+Δ := by omega
  have he := window_barrier hu (fun E hE hs hx => hf ⟨G,hg,hm,E,hE,hs,hx⟩)
  unfold Pivot.cutoff
  omega

def sandwich (Δ h : ℕ) (R : Finset (Host n)) :=
  ∀ k ≤ h, ∀ G ∈ R, (isolatedCount Δ G ≤ k → UniversalOn G (n-k) Δ) ∧
    (UniversalOn G (n-k) Δ → isolatedCount Δ G ≤ Pivot.cutoff n k Δ)

theorem both_sides (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) :
    Tendsto (fun n => mean (pairs n) fun R => mark (sandwich Δ h R)) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((unpaid_limit hΔ hi h).add (paired_limit hΔ (h+Δ)))
  rw [add_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    change 1 - (unpaidRate n Δ h + pairedRate n Δ (h+Δ)) ≤ _
    rw [unpaidRate,pairedRate,sub_le_iff_le_add,←mean_add,←mean_add,←mean_const (pairs n) 1]
    refine mean_order fun R _ => ?_
    have hc (h₁ : ¬unpaid Δ h R) (h₂ : ¬paired Δ (h+Δ) R) : sandwich Δ h R :=
      fun _ hk _ hg => ⟨fun ha => after_delete h₁ hg ha hk,prefix_needed h₂ hg hk⟩
    unfold mark
    split_ifs <;> norm_num
    grind
  intro n
  rw [←mean_const (pairs n) 1]
  exact mean_order fun _ _ => mark_one _

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
