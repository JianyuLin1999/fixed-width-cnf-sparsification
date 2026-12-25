import RoundLinear

/-!
# Bernoulli sections of decreasing events
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def prob (W : Finset V) (p : V → ℝ) (D : Finset V → Prop) :=
  mean W p (fun X => if D X then 1 else 0)

def down (D : Finset V → Prop) := ∀ {X Y}, X ⊆ Y → D Y → D X

variable {D : Finset V → Prop}

theorem prob_nonneg (hp : Valid p) (W : Finset V) (D : Finset V → Prop) :
    0 ≤ prob W p D := by
  apply sum_nonneg
  intro X _
  exact mul_nonneg (nonneg hp _ _) (by dsimp; split <;> norm_num)

theorem prob_pos (hp : ∀ v, 0 ≤ p v ∧ p v < 1) (hd : D ∅) (W : Finset V) :
    0 < prob W p D := by
  have hv : Valid p := fun v => ⟨(hp v).1,(hp v).2.le⟩
  refine lt_of_lt_of_le ?_ (single_le_sum (s:=W.powerset)
    (f:=fun X => weight p W X * (if D X then 1 else 0)) (fun X _ =>
      mul_nonneg (nonneg hv _ _) (by split <;> norm_num)) (mem_powerset.mpr (empty_subset _)))
  simpa [weight,hd] using (prod_pos (s:=W) fun v _ => sub_pos.mpr (hp v).2)

theorem down.start (hd : down D) (hc : 0 < prob W p D) : D ∅ := by
  by_contra! hm
  have hz : ∀ X, ¬ D X := fun X h => hm (hd (empty_subset X) h)
  simp [prob,mean,hz] at hc

theorem down.partial (hd : down D) (hp : Valid p) (v : V) :
    prob W p (fun X => D (insert v X)) ≤ prob W p D := by
  refine compare hp fun X _ => ?_
  by_cases h : D (insert v X)
  · simp [h,hd (subset_insert v X) h]
  simp only [h,if_false]
  split <;> norm_num

theorem prob_step {i₀ : V} {L : Finset V} (hi : i₀ ∉ L) (p : V → ℝ) (D : Finset V → Prop) :
    prob (insert i₀ L) p D = (1-p i₀)*prob L p D +
      p i₀*prob L p (fun S => D (insert i₀ S)) := by
  unfold prob mean weight
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hn : i₀ ∉ S := fun h => hi (mem_powerset.mp hS h)
    have he : insert i₀ L \ S = insert i₀ (L \ S) := by
      ext j
      by_cases hj : j = i₀
      · subst j
        simp [hn]
      simp [hj]
    rw [he,prod_insert (show i₀ ∉ L \ S from fun h => hi (mem_sdiff.mp h).1)]
    ring
  refine sum_congr rfl fun S hS => ?_
  have hn : i₀ ∉ S := fun h => hi (mem_powerset.mp hS h)
  have he : insert i₀ L \ insert i₀ S = L \ S := by
    ext j
    by_cases hj : j = i₀
    · subst j
      simp [hi]
    simp [hj]
  rw [he,prod_insert hn]
  ring

end
end Flagship.Containers.Routing.Rounding.Mixture
