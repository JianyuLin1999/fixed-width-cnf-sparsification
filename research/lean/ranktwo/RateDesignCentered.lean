import RateDesignGraph

/-!
# Centered indicators of a uniform word are pairwise orthogonal
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

def center (z : Fin m) : ℝ := (if z.val = 0 then 1 else 0) - 1 / m

theorem center_mean (hm : 0 < m) : ∑ z : Fin m, center z = 0 := by
  let o : Fin m := ⟨0,hm⟩
  have hz (z : Fin m) : z.val = 0 ↔ z = o := by exact ⟨fun he => Fin.ext he, fun he => by rw [he]⟩
  simp only [center,hz,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem center_sq (hm : 0 < m) (z : Fin m) : center z ^ 2 ≤ 1 := by
  have h : (1:ℝ) / m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
  have k : 0 ≤ (1:ℝ) / m := by positivity
  have l : |center z| ≤ 1 := by
    rw [center,abs_le]
    split <;> constructor <;> linarith only [h,k]
  exact (sq_le_sq.mpr (by simpa using l : |center z| ≤ |(1:ℝ)|)).trans (by norm_num)

theorem orthogonal (hm : 0 < m) {j k : Fin n} (h : j ≠ k) :
    ∑ x : Word n m, center (x j) * center (x k) = 0 := by
  let f (i : Fin n) (z : Fin m) :=
    (if i = j then center z else 1) * (if i = k then center z else 1)
  have hp (x : Word n m) : ∏ i, f i (x i) = center (x j) * center (x k) := by
    simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  simp_rw [←hp]
  rw [←Fintype.prod_sum]
  apply prod_eq_zero (mem_univ j)
  simpa [f,h] using center_mean hm

theorem word_count (n m : ℕ) : (↑(univ : Finset (Word n m)).card : ℝ) = (m : ℝ)^n := by
  simp [Word]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
