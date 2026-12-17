import PinMean
import AnchorBad
import PivotPrice

/-!
# Splitting residual tests by whether they meet a prescribed patch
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

open Fragments

def away (Z : Finset (Fin n)) (Λ : Finset (Host n)) :=
  Λ.filter fun C => Disjoint (vertices C) Z

def touched (J : Host m) (Z : Finset (Fin n)) (e : Fin n → Fin m) (Λ : Finset (Host n)) :=
  Λ.filter fun C => ¬Disjoint (vertices C) Z ∧ ∃ f, Match C J Z e f

theorem split_test (hC : C ∈ Λ) (hf : Match C J Z e f) :
    C ∈ away Z Λ ∨ C ∈ touched J Z e Λ := by
  by_cases h : Disjoint (vertices C) Z
  · exact .inl (mem_filter.mpr ⟨hC,h⟩)
  exact .inr (mem_filter.mpr ⟨hC,h,f,hf⟩)

theorem cover_tests (h : Covers Λ (rest (admitted G d J) G₀)) (ho : One J ρ) :
    admissibleCover G₀ Λ ∧ ∀ C ∈ Λ, One C ρ := by
  have h' (C) (hc : C ∈ Λ) : (C.Nonempty ∧ C ⊆ pairs n ∧ Disjoint C G₀) ∧ One C ρ := by
    obtain ⟨hn,F,hF,hC⟩ := h.2 _ hc
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hF
    have hl : C ⊆ A := hC.trans sdiff_subset
    refine ⟨⟨hn,hl.trans (mem_powerset.mp (mem_filter.mp hA).1),
      disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hC hz)).2⟩,?_⟩
    obtain ⟨W,_,_,f,hi,rfl⟩ := (mem_filter.mp hA).2
    exact pull_one hi hl ho
  exact ⟨fun C hc => (h' C hc).1,fun C hc => (h' C hc).2⟩

theorem valid_sub (hl : admissibleCover G₀ Λ) (hg : Γ ⊆ Λ) :
    Valid Γ := fun C hc => ⟨(hl C (hg hc)).1,(hl C (hg hc)).2.1⟩

theorem away_price (hq : 0 ≤ q) (Z : Finset (Fin n)) (Λ : Finset (Host n)) :
    Routing.bill q (away Z Λ) ≤ Routing.bill q Λ := by
  unfold Routing.bill Fragments.price
  simp only [prod_const]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => pow_nonneg hq _

theorem touch_lock (ha : Patch J G₀ X Z e a) (hl : admissibleCover G₀ Λ)
    (ho : One J ρ) (hr : 0 < ρ) (hb : a ≤ 1 / ρ) :
    ∀ C ∈ touched J Z e Λ, locked C Z a := by
  intro C hc
  obtain ⟨hc,_,f,h⟩ := mem_filter.mp hc
  exact ha.lock (hl C hc).2.2 h ho hr hb

theorem touch_fringe (ha : Patch J G₀ X Z e a) (hl : admissibleCover G₀ Λ)
    (hc : C ∈ touched J Z e Λ) :
    ∃ v ∈ Z \ X, v ∈ vertices C := by
  obtain ⟨hc,ht,f,h⟩ := mem_filter.mp hc
  obtain ⟨v,hv,hz⟩ := not_disjoint_iff.mp ht
  exact ⟨v,mem_sdiff.mpr ⟨hz,disjoint_left.mp (ha.exclude (hl C hc).2.2 h) hv⟩,hv⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
