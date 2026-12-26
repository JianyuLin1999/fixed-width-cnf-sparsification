import SplitCyclic

/-!
# A conditional trace estimate for any set of labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem Family.trace_bound (h : Family W w f T) (p : RowAt f J P)
    (hs : Q ⊆ J) (hd : Disjoint P Q) (hi : i ∈ J) (hip : i ∉ P)
    (hc : ∀ R, RowAt f J R → Disjoint P R → i ∈ R → ((Q ∩ R).card:ℝ) ≤ b) :
    (2-extra W w f J P)*Q.card ≤ b := by
  have hx := h.gain p
  let x := extra W w f J P
  change 1 ≤ x at hx
  by_cases hb : (Q.card:ℝ) ≤ b
  · exact le_trans (mul_le_of_le_one_left (by positivity) (by linarith : 2-x ≤ 1)) hb
  let U := pool W f J P
  have ha : 1 ≤ mass w (U \ f i) := by
    dsimp only [U]
    rw [pool_charge hi]
    exact h.charge p hi hip
  have hm : (∑ v ∈ U, w v * ((Q ∩ omissions f J v).card:ℝ)) ≤
      mass w U * Q.card - mass w (U \ f i) * (Q.card-b) := by
    have he : U \ f i = U.filter fun v => v ∉ f i := by ext; simp
    rw [he,mass,mass,sum_filter,sum_mul,sum_mul,←sum_sub_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    next hv' =>
      obtain ⟨hr,hd⟩ := p.neighbor hv
      have hu : ((Q ∩ omissions f J v).card:ℝ) ≤ b := by
        exact hc _ hr hd (mem_omissions.mpr ⟨hi,hv'⟩)
      linarith [mul_le_mul_of_nonneg_left hu (h.pos v)]
    next =>
      rw [zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_left) (h.pos v)
  have h₁ := (h.count p hs hd).trans hm
  have hu : mass w U = x := rfl
  change (2-x)*Q.card ≤ b
  rw [hu] at h₁
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (le_of_not_ge hb))]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
