import PinPatch
import PivotEligible

/-!
# Placement makes every realised obstruction pass the sampling test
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

theorem Match.one (h : Match C J Z e f) (ho : One J ρ) : One C ρ := by
  intro B hb hn
  have hm := h.sub hb
  have ht : pushGraph B f ⊆ J := image_subset_iff.mpr hm.edges
  have he := ho _ ht (hn.image _)
  rw [push_card hm.inj subset_union_left,push_vertices,
    card_image_of_injOn (hm.inj.mono (show ↑(vertices B) ⊆ (↑(vertices B ∪ Z) : Set (Fin n))
      from subset_union_left))] at he
  exact he

theorem Patch.lock (ha : Patch J G₀ X Z e a) (hg : Disjoint C G₀)
    (h : Match C J Z e f) (ho : One J ρ) (hr : 0 < ρ) (hb : a ≤ 1/ρ) : locked C Z a := by
  intro B hB hn
  by_cases hs : Disjoint (vertices B) Z
  · rw [if_pos hs,sdiff_eq_self_of_disjoint hs]
    have hz : (B.card:ℝ)/ρ ≤ (vertices B).card - (1:ℝ) := by
      rw [div_le_iff₀ hr,mul_comm]
      exact h.one ho B hB hn
    rw [div_eq_mul_one_div] at hz
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) B.card)]
  rw [if_neg hs,add_zero]
  exact ha.transfer (hg.mono_left hB) (h.sub hB)

def loose (C : Host n) (Z : Finset (Fin n)) := vertices C \ Z

def allows (Z : Finset (Fin n)) (D : ℕ) (U : Finset (Fin n)) (C : Host n) :=
  D * (loose C Z \ U).card ≤ D * freeParts C Z + 2*C.card

theorem pass_test (hn : C.Nonempty) (hc : C ⊆ pairs n)
    (hw : loose C Z ⊆ W) (h : Match C J Z e f)
    (hs : separated J ((W \ U).image f) D)
    (hf : far J ((W \ U).image f) (Z.image e) D) :
    allows Z D U C := by
  have ht : loose C Z \ U ⊆ W \ U := sdiff_subset_sdiff hw Subset.rfl
  have hv : loose C Z \ U ⊆ vertices C := sdiff_subset.trans sdiff_subset
  have h₁ : separated C (loose C Z \ U) D := by
    intro x hx y hy ha
    exact h.inj (mem_union_left _ (hv hx)) (mem_union_left _ (hv hy))
      (hs _ (mem_image_of_mem _ (ht hx)) _ (mem_image_of_mem _ (ht hy)) (h.edges.ball ha))
  have h₂ : far C (loose C Z \ U) Z D := by
    intro x hx y hy ha
    apply hf _ (mem_image_of_mem _ (ht hx)) (e y) (mem_image_of_mem _ hy)
    rw [←h.ext _ hy]
    exact h.edges.ball ha
  exact ((budget hn hc Z).gap h₁ hv h₂).trans (Nat.add_le_add_left (vertex_bound hc) _)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
