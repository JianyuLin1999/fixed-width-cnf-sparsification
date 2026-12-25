import SpectrumModel
import SpectrumIndex

/-!
# A price shift on the row contained in every column
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {u : Row n → ℝ}

def addCommon (u : Row n → ℝ) (a : ℝ) (D : Row n) := u D + if D = univ then a else 0

theorem common_le (ha : 0 ≤ a) (D : Row n) : u D ≤ addCommon u a D := by
  unfold addCommon
  split <;> linarith

theorem common_column (i : Fin n) (a : ℝ) :
    (∑ D ∈ column i, addCommon u a D) = (∑ D ∈ column i, u D) + a := by
  simp [addCommon,sum_add_distrib,column]

theorem common_gap (i j : Fin n) (a : ℝ) :
    (∑ D ∈ column i \ column j, addCommon u a D) = (∑ D ∈ column i \ column j, u D) := by
  simp [addCommon,sum_add_distrib,column]

theorem common_cost (hr : 1 ≤ r) (hu : ∀ D, 0 ≤ u D) (ha : 0 ≤ a)
    (hc : Costly (model r n) u T) :
    Costly (model r n) (addCommon u a) (T+a) := by
  intro J hj
  have he : {univ} ∈ model r n := by
    refine mem_filter.mpr ⟨mem_univ _,singleton_nonempty _,by simpa,?_⟩
    exact fun i => ⟨univ,mem_singleton_self _,mem_univ i⟩
  obtain ⟨F,hf,hs⟩ := hj.1 _ he
  have hh : F = {univ} := by
    obtain ⟨D,hd⟩ := hj.2 _ hf
    have : D = univ := mem_singleton.mp (hs hd)
    exact Subset.antisymm hs (singleton_subset_iff.mpr (this ▸ hd))
  subst F
  have hg : (∑ F ∈ J.erase {univ}, ∏ D ∈ F, u D) ≤
      ∑ F ∈ J.erase {univ}, ∏ D ∈ F, addCommon u a D :=
    sum_le_sum fun _ _ => prod_le_prod (fun D _ => hu D) (fun D _ => common_le ha D)
  refine (add_le_add_left (hc _ hj) a).trans ?_
  unfold Fragments.price
  rw [←sum_erase_add _ _ hf,←sum_erase_add J (fun F => ∏ D ∈ F, addCommon u a D) hf,
    prod_singleton,prod_singleton,addCommon,if_pos rfl]
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum
