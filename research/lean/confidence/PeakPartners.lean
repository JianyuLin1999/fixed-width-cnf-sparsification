import PeakSum

/-!
# Keeping the original constraint while reducing the rank of its partner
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

theorem partners (h : Late r t ζ) (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hT : 1/2 ≤ T) (hu : T ≤ 1)
    (hi : i ≤ r) (hk : ranked K W i) (ha : 0 ≤ α) (he : α+i*ζ^10 ≤ ζ^9)
    (hb : Costly K w (T*(1-α))) :
    survive (H ∪ K) W w t ≤ i*(1+8*ζ^2)*Real.exp (-(t*T)) := by
  have hz := h.pos
  have ht := h.tp
  induction i generalizing K α with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at he
    exact (no_link hk hb (mul_pos (by linarith) (by linarith [h.low_nine]))).elim
  | succ i ih =>
    rw [Nat.cast_succ] at he ⊢
    have hi' := Nat.le_of_succ_le hi
    let β := α + ζ^10
    have hp : 0 ≤ β := by unfold β; positivity
    have he' : β+i*ζ^10 ≤ ζ^9 := by unfold β; linarith
    have hq : β ≤ ζ^9 := by linarith [show 0 ≤ (i:ℝ)*ζ^10 by positivity]
    obtain ⟨G,hg⟩ := minimize hk.base w β
    rcases le_total (∑ v ∈ sites G W, w v) (ζ/16) with hs|hs
    · have hb' : Costly K w (T*(1-β+ζ^10)) := by
        rw [show 1-β+ζ^10 = 1-α by unfold β; ring]
        exact hb
      refine (loss_mono hw ht.le subset_union_right W).trans
        ((small_sites h hk hi hw hg hp hq hb' hT hs).trans ?_)
      exact le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_mul_of_one_le_of_one_le (by simp) (by nlinarith [sq_nonneg ζ]))
    have hf (v) (hv : v ∈ sites G W) :
        survive (H ∪ branch K (sites G W) v) W w t ≤ i*(1+8*ζ^2)*Real.exp (-(t*T)) := by
      by_cases h₀ : ∅ ∈ branch K (sites G W) v
      · rw [null (mem_union_right _ h₀)]
        positivity
      apply ih hi' (enlarge_rank (link_rank hk h₀) le_rfl) hp he'
      intro A hA
      exact (mul_le_of_le_one_left (by linarith [h.low_nine] : 0 ≤ 1-β) hu).trans
        (link_price hw hg hp hv A hA)
    refine (large_sites h hr hw hc (sites_in _ _) hs hf (fun _ => from_link h hk hi hw hg hp hq)).trans ?_
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_of_le_one_right ht.le hu))) (show 0 ≤ 2*ζ^3 by positivity)
    have hn := mul_le_mul_of_nonneg_right (h.charge hi') (Real.exp_pos (-(t*T))).le
    rw [mul_div_right_comm]
    linarith

theorem boundary (h : Late r t ζ) (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hT : 1/2 ≤ T) (hu : T ≤ 1) :
    survive H W w t ≤ r*(1+8*ζ^2)*Real.exp (-(t*T)) := by
  have he : 0+(r:ℝ)*ζ^10 ≤ ζ^9 := by linarith [mul_le_mul_of_nonneg_right h.rank (pow_pos h.pos 9).le]
  simpa using partners h hr hw hc hT hu le_rfl hr le_rfl he (by simpa)

end
end Flagship.Containers.Routing.Precision
