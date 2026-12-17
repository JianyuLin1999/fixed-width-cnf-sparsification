import TotalProfile

/-!
# From the common upper curve to the worst normalized charge
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {f : Meter} {φ : ℝ → ℝ}

def profileCost (φ : ℝ → ℝ) (x : ℝ) := (1-x)*φ x

theorem at_max (hφ : Tariff φ) (hm : IsMaxOn (profileCost φ) (Set.Icc 0 1) x) :
    0 ≤ profileCost φ x := by
  have h : profileCost φ 0 ≤ profileCost φ x := hm ⟨le_rfl,zero_le_one⟩
  simpa [profileCost,hφ.zero] using h

theorem moved_cost {θ : ℝ} (hφ : Tariff φ) (hm : IsMaxOn (profileCost φ) (Set.Icc 0 1) x)
    (ht : θ ∈ Set.Icc (0:ℝ) 1) (ha : 0 < α) (hu : α < 1) :
    (1-θ)*φ (θ+α) ≤ profileCost φ x + α*φ 2 := by
  have hp := add_nonneg ht.1 ha.le
  have hl : θ+α ≤ 2 := by linarith [ht.2]
  have h₂ := mul_le_mul_of_nonneg_left (hφ.mono hp (by norm_num : (0:ℝ) ≤ 2) hl) ha.le
  by_cases h : θ+α ≤ 1
  · have he : (1-(θ+α))*φ (θ+α) ≤ profileCost φ x := hm ⟨hp,h⟩
    linarith only [he,h₂]
  have he := mul_le_mul_of_nonneg_right (show 1-θ ≤ α by linarith) (hφ.nonneg hp)
  exact (he.trans h₂).trans (le_add_of_nonneg_left (at_max hφ hm))

theorem charge_ceiling (hf : Admissible f) (hφ : Tariff φ)
    (hm : IsMaxOn (profileCost φ) (Set.Icc 0 1) x)
    (ha : 0 < α) (hu : α < 1) (hr : Upper ε α) (hs : 0 < scale ε) :
    Possible (Aggregate f φ ε) ε (profileCost φ x + α * φ 2 + φ α) := by
  have h₁ := at_max hφ hm
  have h₂ := hφ.nonneg (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := hφ.nonneg ha.le
  apply from_partition (by positivity)
  filter_upwards [hr] with n hn
  intro F hw
  obtain ⟨M,G,hM,hG,_,h⟩ := hn F hw
  refine ⟨M,G,hM,hG,?_⟩
  intro i
  obtain ⟨hv,θ,ht,hb⟩ := h i
  exact ⟨hv,(box_charge hf hφ hs ha ht.1 hb).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (moved_cost hφ hm ht ha hu) _)
      (Nat.cast_nonneg _))⟩

end
end Flagship.Binary.Paper
