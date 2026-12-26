import RateDesignGraph

/-!
# Counting words that may precede a legal selection
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

def alphabet (m : ℕ) (S : Finset (Fin n)) (j : Fin n) : Finset (Fin m) :=
  if j ∈ S then univ.filter (fun x => x.val ≠ 0) else univ

def choices (m : ℕ) (S : Finset (Fin n)) : Finset (Word n m) :=
  Fintype.piFinset (alphabet m S)

def charge (m : ℕ) : ℝ := 1/((m:ℝ)-1)

theorem alphabet_lower (hm : 1 < m) (S : Finset (Fin n)) (j : Fin n) :
    (m:ℝ) * exp (if j ∈ S then -charge m else 0) ≤ (alphabet m S j).card := by
  have h₁ : 1 < (m:ℝ) := by exact_mod_cast hm
  have h₂ : 0 < (m:ℝ)-1 := by linarith
  unfold alphabet
  by_cases hj : j ∈ S
  · let z : Fin m := ⟨0,by omega⟩
    have he : (univ.filter fun x : Fin m => x.val ≠ 0) = univ.erase z := by
      ext x
      simp [z,Fin.ext_iff]
    rw [if_pos hj,if_pos hj,he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega),Nat.cast_one,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    calc
      _ = ((m:ℝ)-1)*(charge m+1) := by unfold charge; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) h₂.le
  simp [hj]

theorem choices_lower (hm : 1 < m) (X : Finset (Site n m)) :
    (m:ℝ)^n * exp (-(charge m*X.card)) ≤ (choices m (X.image Prod.fst)).card := by
  let S := X.image Prod.fst
  have h₁ : (S.card:ℝ) ≤ X.card := by exact_mod_cast card_image_le
  have h₂ : 0 ≤ charge m := by
    have : 1 < (m:ℝ) := by exact_mod_cast hm
    unfold charge
    exact one_div_nonneg.mpr (by linarith)
  have hu := Finset.prod_le_prod (s:=univ) (fun _ _ => mul_nonneg
    (Nat.cast_nonneg m) (exp_pos _).le) (fun j _ => alphabet_lower hm S j)
  rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Real.exp_sum,
    ←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,←Nat.cast_prod] at hu
  rw [choices,Fintype.card_piFinset]
  refine le_trans ?_ hu
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left h₁ h₂])) (by positivity)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
