import RateDesignBound
import RateDesignRectangle

/-!
# Rank-two cover and repair prices of the finite design
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

theorem prices_at {δ : ℝ} (hn : 0 < n) (hm : 4 ≤ m) (hw : 0 < W)
    (hd : 3*W^2 / √n ≤ δ) (he : δ ≤ 1/16) :
    Costly (network n m) (mass n m W) (W - (m : ℝ)/2 - δ/2) ∧
    W - (m : ℝ)/4 - δ ≤ rho (network n m) (mass n m W) univ := by
  have hm' : 0 < m := by omega
  have h : Flat (network n m) (mass n m W) m δ :=
    fun A B => (discrepancy hn hm' hw.le A B).trans hd
  have ha := h.costly (mass_pos hn hm' hw) (rank n m) (loopless n m) (by positivity)
  have hb := h.rho_lower (mass_pos hn hm' hw) (by exact_mod_cast hm) he univ
  rw [total_mass hn hm' W] at ha hb
  exact ⟨ha,hb⟩

theorem prices (hn : 0 < n) (hm : 4 ≤ m) (hw : 0 < W)
    (he : 3*W^2 / √n ≤ 1/16) :
    Costly (network n m) (mass n m W) (W - (m : ℝ)/2 - (3*W^2 / √n)/2) ∧
    W - (m : ℝ)/4 - 3*W^2 / √n ≤ rho (network n m) (mass n m W) univ :=
  prices_at hn hm hw le_rfl he

theorem exists_size_at (W x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ x < n ∧ 3*W^2 / √n ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max x ((3*W^2 / δ)^2))
  have ht := (le_max_right _ _).trans_lt hn
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (sq_nonneg _) ht
  have hs : 3*W^2 / δ ≤ √n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hp.le]
    exact ht.le
  refine ⟨n,by exact_mod_cast hp,(le_max_left _ _).trans_lt hn,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm δ]
  exact (div_le_iff₀ hδ).mp hs

theorem exists_size (W x : ℝ) :
    ∃ n : ℕ, 0 < n ∧ x < n ∧ 3*W^2 / √n ≤ 1/16 :=
  exists_size_at W x (by norm_num)

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
