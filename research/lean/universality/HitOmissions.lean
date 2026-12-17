import HitDeleteLimit

/-!
# Universal near-spanning targets at a fixed number of uncovered vertices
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

theorem after_delete (hf : ¬unpaid Δ h R) (hg : G ∈ R) (hc : isolatedCount Δ G ≤ k)
    (hk : k ≤ h) : UniversalOn G (n-k) Δ := by
  apply on_smaller (m:=n-isolatedCount Δ G) _ (Nat.sub_le_sub_left hc n)
  apply on_inside (σ:=keep (isolatedCount Δ G) (unhit Δ G))
  exact by_contra fun hu => hf ⟨_,hc.trans hk,G,hg,rfl,hu⟩

def exactOn (m Δ s : ℕ) (R : Finset (Host n)) :=
  ∀ G ∈ R, UniversalOn G m Δ ↔ isolatedCount Δ G ≤ s

def agreeOn (n m Δ s : ℕ) := mean (pairs n) fun R => mark (exactOn m Δ s R)

def simultaneous (h Δ : ℕ) (R : Finset (Host n)) :=
  ∀ k ≤ h, (∀ G ∈ R, isolatedCount Δ G ≤ k → UniversalOn G (n-k) Δ) ∧
    (Δ+1 ∣ n-k → exactOn (n-k) Δ k R)

theorem successful (hf : ¬unpaid Δ h R) : simultaneous h Δ R := by
  intro k hk
  refine ⟨fun _ hg hc => after_delete hf hg hc hk,fun hd G hg => ⟨fun hu => ?_,
    fun hc => after_delete hf hg hc hk⟩⟩
  have he := divisible_needed hd hu
  omega

theorem mark_one (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

theorem good_event {P Q : Finset (Host n) → Prop} (h : ∀ R, Run (pairs n) R → ¬P R → Q R) :
    1 - (mean (pairs n) fun R => mark (P R)) ≤ (mean (pairs n) fun R => mark (Q R)) := by
  rw [sub_le_iff_le_add,←mean_add,←mean_const (pairs n) 1]
  refine mean_order fun R hr => ?_
  by_cases hp : P R
  · rw [show mark (P R) = 1 from if_pos hp]
    exact le_add_of_nonneg_left (mark_nonneg _)
  simp [mark,hp,h R hr hp]

theorem omit_process (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (h : ℕ) :
    Tendsto (fun n => mean (pairs n) fun R => mark (simultaneous h Δ R)) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (unpaid_limit hΔ hi h)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · exact fun _ => good_event (P:=unpaid Δ h) (fun _ _ hf => successful hf)
  intro n
  rw [←mean_const (pairs n) 1]
  exact mean_order fun _ _ => mark_one _

theorem progression (k Δ : ℕ) : Tendsto (fun m : ℕ => m*(Δ+1)+k) atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_mul_of_pos_right i (Nat.succ_pos Δ)).trans
    (Nat.le_add_right ..)) tendsto_id

theorem omit_divisible (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (k : ℕ) :
    Tendsto (fun m => agreeOn (m*(Δ+1)+k) (m*(Δ+1)) Δ k) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((omit_process hΔ hi k).comp (progression k Δ))
    tendsto_const_nhds ?_ ?_
  · intro m
    refine mean_order fun R _ => ?_
    have h (ha : simultaneous k Δ R) : exactOn (m*(Δ+1)) Δ k R := by
      have hh := (ha k le_rfl).2
      rw [Nat.add_sub_cancel] at hh
      exact hh (dvd_mul_left _ _)
    unfold mark
    split_ifs <;> norm_num
    exact False.elim (by grind)
  intro m
  rw [←mean_const (pairs (m*(Δ+1)+k)) 1]
  exact mean_order fun _ _ => mark_one _

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
