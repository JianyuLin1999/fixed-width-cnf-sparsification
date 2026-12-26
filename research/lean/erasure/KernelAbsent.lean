import KernelCarry

/-!
# The entropy charge for coordinates forced absent
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def missing (S X : Finset V) : ℝ := if Disjoint S X then 1 else 0

theorem missing_avg (hs : S ⊆ W) (p : ℝ) :
    avg W p (missing S) = (1-p)^S.card := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => simp [show missing (∅ : Finset V) = (fun _ => 1) by funext X; simp [missing]]
  | @insert i S hi ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have he : S ⊆ W.erase i :=
      fun x hx => mem_erase.mpr ⟨fun h => hi (h ▸ hx),hs hx⟩
    have hl : avg (W.erase i) p (missing (insert i S)) = avg (W.erase i) p (missing S) := by
      refine avg_congr (fun X hx => ?_) p
      have hn : i ∉ X := fun h => notMem_erase i W (hx h)
      simp [missing,disjoint_insert_left,hn]
    have hh : (fun X => missing (insert i S) (insert i X)) = fun _ => 0 := by
      funext X; simp [missing,disjoint_insert_left]
    conv_lhs => rw [←insert_erase hw,avg_insert (notMem_erase i W),hl,ih he,hh]
    rw [avg_const,card_insert_of_notMem hi,pow_succ]
    ring

theorem missing_cost (hf : Density W p f) (hs : S ⊆ W)
    (hh : ∀ X ⊆ W, 0 < f X → Disjoint S X) :
    p * S.card ≤ ent W p f := by
  have hp := sub_pos.mpr hf.small
  have hu : 0 < avg W p (missing S) := by rw [missing_avg hs]; exact pow_pos hp _
  have h₁ : ∀ X ⊆ W, 0 < f X → missing S X = 1 :=
    fun X hx hm => if_pos (hh _ hx hm)
  have he := tilt_le hf (g:=missing S)
    (fun X hx hm => by rw [h₁ X hx hm]; norm_num)
    (fun _ _ => by unfold missing; split <;> norm_num) hu
  rw [missing_avg hs,log_pow,
    ex_congr (h:=fun _ => 0) (fun X hx hm => by rw [h₁ X hx hm,log_one]) hf,
    hf.const] at he
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
    (show 0 ≤ (S.card:ℝ) by positivity)
  linarith

end
end Flagship.Containers.Routing.Erasure
