import PeakDiscount

/-!
# The loss on a private link is bounded by the discount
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

theorem link_price (hw : ∀ v, 0 < w v) (hg : Best H W w α G)
    (ha : 0 ≤ α) (hv : v ∈ sites G W) :
    Costly (branch H (sites G W) v) w (1-α) := by
  apply lower hw
  intro A hA
  have hu := hg.2 _ (exchange_site hg.1 hv hA)
  have h₁ := (union_bill hw (G.erase {v}) (lift_at A v)).trans
    (add_le_add le_rfl (lift_bound hw hA))
  have h₂ := mul_le_mul_of_nonneg_left (kept_sites w hw hv (lift_at A v)) ha
  have he := add_sum_erase G (fun E => ∏ v ∈ E, w v) (mem_filter.mp hv).2
  rw [prod_singleton] at he
  apply le_of_mul_le_mul_left _ (hw v)
  unfold adjusted at hu
  unfold Fragments.price at *
  linarith

theorem link_rank (hr : ranked H W (i+1)) (hn : ∅ ∉ branch H S v) :
    ranked (branch H S v) (W \ S) i := by
  intro F hf
  obtain ⟨hf',hs,_⟩ := branch_rank hr hn _ hf
  refine ⟨hf',hs,?_⟩
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨h,h'⟩ := mem_filter.mp he
  have hv : v ∈ E ∩ S := by rw [h'];simp
  rw [card_erase_of_mem (mem_inter.mp hv).1]
  have := (hr E h).2.2
  omega

theorem enlarge_rank (hr : ranked H (W \ S) i) (hi : i ≤ k) :
    ranked H W k := fun E he => ⟨(hr E he).1,(hr E he).2.1.trans sdiff_subset,
      (hr E he).2.2.trans hi⟩

omit [DecidableEq V] in
theorem no_link (hr : ranked H W 0) (hc : Costly H w T) (hp : 0 < T) : False := by
  have h : Hits ∅ H := by
    refine ⟨fun E he => ?_, by simp⟩
    exact ((card_pos.mpr (hr E he).1).not_ge (hr E he).2.2).elim
  have h₁ := hc _ h
  exact hp.not_ge (by simpa [Fragments.price] using h₁)

end
end Flagship.Containers.Routing.Precision
