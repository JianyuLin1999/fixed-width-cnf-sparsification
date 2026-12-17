import LeafPrice

/-!
# A family of positive price has at least one member with bounded intersection
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

omit [DecidableEq V] in
theorem power_bill (C : Finset V) (q : ℝ) :
    bill q C.powerset = (1+q)^C.card := by
  rw [←prod_const (s := C),prod_one_add (f := fun _ => q),bill_sum]
  simp

theorem some_small_core (hh : Heavy q ((1/2:ℝ)^h) A) (hq : 0 ≤ q)
    (C : Finset V) :
    ∃ E ∈ A, ((E ∩ C).card : ℝ) ≤ h + 4*q*C.card := by
  by_contra! hu
  let L := ((h:ℝ)+4*q*C.card)
  have hl : 0 ≤ L := by unfold L; positivity
  let G := A.image fun E => E ∩ C
  have hG (F) (hf : F ∈ G) : L < (F.card : ℝ) := by
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    exact hu E he
  have hone : (1/2:ℝ)^h ≤ bill q G := by
    apply pay hh hq
    · intro E he
      exact ⟨E ∩ C,mem_image_of_mem _ he,inter_subset_left⟩
    · intro F hf
      exact card_pos.mp (by exact_mod_cast (lt_of_le_of_lt hl (hG F hf)))
  have hn : G.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀,bill_none] at hone
    exact (by positivity : (0:ℝ) < (1/2:ℝ)^h).not_ge hone
  have hq' : 0 < q := by
    rcases eq_or_lt_of_le hq with he|he
    · exfalso
      rw [bill_sum] at hone
      have h0 : (∑ F ∈ G, q^F.card) = 0 := by
        apply sum_eq_zero
        intro F hf
        have hc : 0 < F.card := by exact_mod_cast (lt_of_le_of_lt hl (hG F hf))
        rw [←he,zero_pow hc.ne']
      rw [h0] at hone
      exact (by positivity : (0:ℝ) < (1/2:ℝ)^h).not_ge hone
    · exact he
  have hi : G ⊆ C.powerset := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    exact mem_powerset.mpr inter_subset_right
  have hscale : Real.exp (L*Real.log 2) * (1/2:ℝ)^h < Real.exp ((C.card:ℝ)*(2*q)) := by
    calc
      _ ≤ Real.exp (L*Real.log 2) * bill q G := mul_le_mul_of_nonneg_left hone (by positivity)
      _ < bill (2*q) G := by
        rw [bill_sum,bill_sum,mul_sum]
        apply sum_lt_sum_of_nonempty hn
        intro F hf
        rw [mul_pow]
        apply mul_lt_mul_of_pos_right _ (by positivity)
        apply lt_of_lt_of_eq (Real.exp_lt_exp.mpr
          (mul_lt_mul_of_pos_right (hG F hf) (Real.log_pos (by norm_num : (1:ℝ)<2))))
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _ ≤ bill (2*q) C.powerset := by
        rw [bill_sum,bill_sum]
        exact sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => by positivity
      _ ≤ _ := by
        rw [power_bill,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2*q)]) _
  rw [one_div,inv_pow] at hscale
  have he : ((2:ℝ)^h)⁻¹ = Real.exp (-(h:ℝ)*Real.log 2) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [he,←Real.exp_add,Real.exp_lt_exp] at hscale
  unfold L at hscale
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith
    [Real.log_two_gt_d9]) (show (0:ℝ) ≤ 4*q*C.card by positivity)]

end
end Flagship.Containers.Routing.Leaves
