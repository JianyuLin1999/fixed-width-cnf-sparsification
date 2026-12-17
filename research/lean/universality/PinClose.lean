import PinSupply
import RootCost

/-!
# A real-valued potential on the target, independent of the ambient order
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

def energy (J : Host m) (a : ℝ) (A : Finset (Fin m)) :=
  (A.card:ℝ) - a * (innerEdges J A).card

theorem enclose (J : Host m) (ha : 0 ≤ a) (A₀ : Finset (Fin m)) :
    ∃ B, A₀ ⊆ B ∧ guarded J B a ∧ energy J a B ≤ A₀.card := by
  let P := univ.filter (A₀ ⊆ ·)
  obtain ⟨B,hB,h⟩ := exists_min_image P (energy J a)
    ⟨A₀,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩
  have hs := (mem_filter.mp hB).2
  refine ⟨B,hs,?_,(h A₀ (mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩)).trans ?_⟩
  swap
  · exact sub_le_self _ (mul_nonneg ha (Nat.cast_nonneg _))
  intro F hf he
  let A := vertices F ∪ B
  have hb : B ⊆ A := subset_union_right
  have ht := h A (mem_filter.mpr ⟨mem_univ _,hs.trans hb⟩)
  have hu : F ⊆ innerEdges J A \ innerEdges J B :=
    fun E hE => mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf hE,(supported hE).trans subset_union_left⟩,
      fun h' => he E hE (mem_filter.mp h').2⟩
  have hc := Nat.add_le_add_right (card_le_card hu) (innerEdges J B).card
  rw [card_sdiff_add_card_eq_card (inner_grows J hb)] at hc
  have hh : (F.card:ℝ) + (innerEdges J B).card ≤ (innerEdges J A).card := by exact_mod_cast hc
  have hh' : ((vertices F \ B).card:ℝ) + B.card = A.card := by
    have h₁ := card_sdiff_add_card_eq_card hb
    dsimp only [A] at *
    rw [union_sdiff_right] at h₁
    exact_mod_cast h₁
  unfold energy at ht
  linarith [mul_le_mul_of_nonneg_left hh ha]

theorem one_small (ho : One J ρ) (hr : 0 < ρ) (hh : B₀ ⊆ A₀)
    {F : Host m} (hf : F ⊆ J) (ht : vertices F ⊆ B₀) :
    (F.card:ℝ) ≤ ρ * A₀.card := by
  by_cases h : F.Nonempty
  · exact (ho F hf h).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans
        (Nat.cast_le.mpr (card_le_card (ht.trans hh)))) hr.le)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  positivity

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
