import SplitCross

/-!
# The cost of a label outside both rows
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

theorem Family.loss (h : Family W w f T) (p : Match f J P Q)
    (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q) (h₀ : 0 ≤ b)
    (hc : ∀ R, RowAt f Q R → (R.card:ℝ) ≤ b) :
    (2-extra W w f J P)*Q.card ≤ b := by
  have hx := h.gain p.first
  let x := extra W w f J P
  change 1 ≤ x at hx
  by_cases hb : (Q.card:ℝ) ≤ b
  · exact le_trans (mul_le_of_le_one_left (by positivity) (by linarith : 2-x ≤ 1)) hb
  let U := pool W f J P
  have ha : 1 ≤ mass w (U \ f i) := by
    dsimp only [U]
    rw [pool_charge hi]
    exact h.charge p.first hi hip
  have hm : (∑ v ∈ U, w v * ((Q ∩ omissions f J v).card:ℝ)) ≤
      mass w U * Q.card - mass w (U \ f i) * (Q.card-b) := by
    have he : U \ f i = U.filter fun v => v ∉ f i := by ext; simp
    rw [he,mass,mass,sum_filter,sum_mul,sum_mul,←sum_sub_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    next hv' =>
      obtain ⟨hr,hd⟩ := p.first.neighbor hv
      have hu : ((Q ∩ omissions f J v).card:ℝ) ≤ b := by
        by_cases hn : (Q ∩ omissions f J v).Nonempty
        · exact hc _ (p.cross hr hd (mem_omissions.mpr ⟨hi,hv'⟩) hiq hn)
        rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
        exact h₀
      linarith [mul_le_mul_of_nonneg_left hu (h.pos v)]
    next =>
      rw [zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_left) (h.pos v)
  have h₁ := (h.count p.first p.second.sub.1 p.apart).trans hm
  have hu : mass w U = x := rfl
  change (2-x)*Q.card ≤ b
  rw [hu] at h₁
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (le_of_not_ge hb))]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
