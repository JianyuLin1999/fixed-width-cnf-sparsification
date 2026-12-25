import MixTilt

/-!
# Lower bounds from the maximum size of independent sets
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

theorem space_bound (ht : 0 < t) (hs : 0 < s) (hw : ∀ E ∈ H, E.Nonempty)
    (h : ∀ X ⊆ W, free H X → (X.card:ℝ) ≤ δ * W.card) :
    (t-s-(t+1/s)*δ)*W.card ≤ loss W (fun _ => coin t) H := by
  let L := (t-s-(t+1/s)*δ)*W.card
  have hv : Valid (fun _ : V => coin s) :=
    fun _ => ⟨(coin_valid hs).1,(coin_valid hs).2.le⟩
  have hu : prob W (fun _ => coin t) (free H) ≤ exp (-L) := by
    have he : exp (-L) = exp (-L) * ∑ X ∈ W.powerset, weight (fun _ => coin s) W X := by
      rw [total,mul_one]
    rw [he,mul_sum]
    refine sum_le_sum fun X hx => ?_
    dsimp only
    split
    · rename_i hf
      rw [mul_one]
      have hw' := mem_powerset.mp hx
      refine (ratio ht hs hw').trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (nonneg hv ..))
      unfold L
      linarith only [mul_le_mul_of_nonneg_left (h X hw' hf) (by positivity : 0 ≤ t+1/s)]
    rw [mul_zero]
    exact mul_nonneg (exp_pos _).le (nonneg hv ..)
  have hu' := Real.log_le_log (prob_pos (fun _ => coin_valid ht) (free_empty hw) W) hu
  rw [log_exp] at hu'
  exact le_neg.mpr hu'

theorem price_bound (hp : Valid p) (hw : ∀ E ∈ H, E ⊆ W) (hg : Covers G H)
    (h : ∀ X ⊆ W, free H X → (X.card:ℝ) ≤ δ * W.card) :
    (∑ v ∈ W, p v) ≤ δ * W.card + price p G := by
  have h₀ : ∀ S ∈ G, S ⊆ W := fun S hm => by
    obtain ⟨_,E,he,hs⟩ := hg.2 S hm
    exact hs.trans (hw E he)
  rw [←sample_card,←observed h₀]
  have he : mean W p (fun _ => δ * W.card) = δ * W.card := by
    rw [mean,←sum_mul,total,one_mul]
  rw [←he,←both]
  refine compare hp fun X hx => ?_
  obtain ⟨Y,hy,hf,hs⟩ := erase_tests hg X
  exact (show (X.card:ℝ) ≤ (Y.card:ℝ) + (within G X).card by exact_mod_cast hs).trans
    (add_le_add_left (h Y (hy.trans (mem_powerset.mp hx)) hf) _)

end
end Flagship.Containers.Routing.Rounding.Mixture
