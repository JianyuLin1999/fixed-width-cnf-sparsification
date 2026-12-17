import PeakFraction

/-!
# The product of families supported on disjoint sets
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

open scoped FinsetFamily

theorem joined_rank (hd : Disjoint W U) (hr : ranked H W i) (hr' : ranked K U j) :
    ranked (H ⊻ K) (W ∪ U) (i+j) := by
  intro E he
  obtain ⟨X,hx,Y,hy,rfl⟩ := mem_sups.mp he
  obtain ⟨hn,h₁,h₂⟩ := hr X hx
  obtain ⟨_,h₃,h₄⟩ := hr' Y hy
  rw [sup_eq_union]
  exact ⟨hn.mono subset_union_left,union_subset_union h₁ h₃,
    (card_union_of_disjoint (hd.mono h₁ h₃)).trans_le (Nat.add_le_add h₂ h₄)⟩

theorem joined_cert (hd : Disjoint W U) (hr : ranked H W i) (hr' : ranked K U j)
    (hw : ∀ v, 0 < w v) (hc : Cert H W w T) (hc' : Cert K U w b) (hb : 0 ≤ b) :
    Cert (H ⊻ K) (W ∪ U) w (T*b) := by
  intro f hf a ha hs
  let g (F : Finset V) := ∑ D ∈ U.powerset, (∏ v ∈ D, w v)*f (F ∪ D)
  have hg (F) : 0 ≤ g F :=
    sum_nonneg fun D _ => mul_nonneg (prod_nonneg fun v _ => (hw v).le) (hf _)
  have he (E) (hE : E ∈ H) : b*a ≤ ∑ F ∈ E.powerset, g F := by
    let l (D : Finset V) := ∑ F ∈ E.powerset, f (F ∪ D)
    have hl (D) : 0 ≤ l D := sum_nonneg fun _ _ => hf _
    have hy (Y) (hY : Y ∈ K) : a ≤ ∑ D ∈ Y.powerset, l D := by
      have hm := hs _ (mem_sups.mpr ⟨E,hE,Y,hY,rfl⟩)
      rw [sup_eq_union,split_cube (hd.mono (hr E hE).2.1 (hr' Y hY).2.1),sum_comm] at hm
      exact hm
    have ht := hc' l hl a ha hy
    simp only [l,mul_sum] at ht
    rw [sum_comm] at ht
    exact ht
  rw [mul_assoc,split_cube hd]
  refine (hc g hg _ (mul_nonneg hb ha) he).trans ?_
  unfold g
  simp only [mul_sum]
  refine sum_le_sum fun F hF => sum_le_sum fun D hD => ?_
  rw [prod_union (hd.mono (mem_powerset.mp hF) (mem_powerset.mp hD)),mul_assoc]

end
end Flagship.Containers.Routing.Precision
