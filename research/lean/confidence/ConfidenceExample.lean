import ConfidenceProduct

/-!
# Singleton families and the exact failure probability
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

theorem unique (W : Finset V) (hg : Covers G (singles W)) : G = singles W := by
  refine Subset.antisymm ?_ ?_
  · intro F hf
    obtain ⟨hn,E,he,hs⟩ := hg.2 F hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    rcases subset_singleton_iff.mp hs with h|h
    · exact (hn.ne_empty h).elim
    exact h.symm ▸ mem_image_of_mem _ hv
  intro F hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  obtain ⟨E,he,hs⟩ := hg.1 _ (mem_image_of_mem (fun x => ({x}:Finset V)) hv)
  rcases subset_singleton_iff.mp hs with h|h
  · exact ((hg.2 E he).1.ne_empty h).elim
  rw [←h];exact he

theorem point_price (W : Finset V) (hg : Covers G (singles W)) (q : ℝ) :
    (∑ F ∈ G, q^F.card) = W.card * q := by
  rw [unique W hg]
  simpa only [Fragments.price,prod_const,sum_const,nsmul_eq_mul] using
    sites_price W (fun _ => q)

theorem point_probability (W : Finset V) (p : ℝ) :
    coin W p (okay (singles W)) = (1-p)^W.card := by
  unfold coin
  rw [sum_eq_single_of_mem ∅ (by simp)]
  · have h : Legal (singles W) ∅ := by
      intro F hf h
      obtain ⟨v,_,rfl⟩ := mem_image.mp hf
      simp at h
    simp [okay,h]
  intro X hx hn
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hn
  have hl : ¬ Legal (singles W) X := fun h =>
    h {v} (mem_image.mpr ⟨v,mem_powerset.mp hx hv,rfl⟩) (singleton_subset_iff.mpr hv)
  simp [okay,hl]

theorem price_tail (hu : p < 1) (hn : n*p < L*(1-p)) :
    Real.exp (-L) < (1-p)^n := by
  have h₀ : 0 < 1-p := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at he
  have h : -Real.log (1-p) ≤ p/(1-p) := by
    apply he.trans;field_simp;linarith
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  rw [←mul_div_assoc] at hm
  rw [←Real.exp_log (pow_pos h₀ n),Real.log_pow,Real.exp_lt_exp]
  linarith [(div_lt_iff₀ h₀).mpr hn]

end
end Flagship.Containers.Routing.Precision
