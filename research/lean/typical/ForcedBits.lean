import ThinnedWindow

/-!
# Conditioning a decreasing weight on mandatory bits

Enumerating the deleted subset gives the finite conditioning identities
used in the lower-tail estimate. No independence lemma is assumed.
-/
namespace Typical.Dependent
open Finset Trials
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem split_bits (F : Finset E) (g : Finset E → ℝ) :
    ∑ H ∈ hosts F, ∑ U ∈ F.powerset, g (H \ U) = ∑ H : Finset E, g H := by
  rw [← sum_product']
  refine sum_bij' (fun z _ => z.1 \ z.2) (fun H _ => (H ∪ F, F \ H))
    (fun _ _ => mem_univ _) (fun H _ =>
      mem_product.mpr ⟨mem_hosts.mpr subset_union_right,mem_powerset.mpr sdiff_subset⟩)
    ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨H,U⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have hf : F ⊆ H := mem_hosts.mp h₁
    have hu : U ⊆ F := mem_powerset.mp h₂
    apply Prod.ext <;> ext v <;> simp only [mem_union,mem_sdiff] <;> grind
  · intro H _
    ext v
    simp only [mem_union,mem_sdiff]
    tauto

theorem weighed_le (F : Finset E) (g : Finset E → ℝ)
    (hg : ∀ G H, G ⊆ H → g H ≤ g G) :
    ∑ H ∈ hosts F, g H ≤ (1/(2:ℝ)^F.card) * ∑ H : Finset E, g H := by
  rw [← split_bits F g,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),sum_mul]
  apply sum_le_sum
  intro H _
  have h : ∑ _ ∈ F.powerset, g H = g H * (2:ℝ)^F.card := by
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [← h]
  exact sum_le_sum fun U _ => hg _ _ sdiff_subset

theorem weighed_eq (F : Finset E) (g : Finset E → ℝ)
    (hg : ∀ H U, U ⊆ F → g (H \ U) = g H) :
    ∑ H ∈ hosts F, g H = (1/(2:ℝ)^F.card) * ∑ H : Finset E, g H := by
  rw [← split_bits F g,one_div,← div_eq_inv_mul,eq_div_iff (by positivity),sum_mul]
  refine sum_congr rfl fun H _ => ?_
  rw [sum_congr rfl (show ∀ U ∈ F.powerset, g (H \ U) = g H from
    fun U h => hg H U (mem_powerset.mp h)),sum_const,nsmul_eq_mul,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat,mul_comm]

end
end Typical.Dependent
