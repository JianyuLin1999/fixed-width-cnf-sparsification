import GateTriangle

/-!
# A three-row section at any rank
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

namespace Quota
variable {D : Finset ℕ} {X S Y : Finset (ℕ × ℕ)}

def taken (k : ℕ) : Finset (ℕ × ℕ) := (range k).image fun i => (i+3,0)
def three (m : ℕ) := range 3 ×ˢ range m
def minor (m k : ℕ) := residual (rows (range (k+3)) m (k+1)) (taken k) (three m)

theorem taken_count (k : ℕ) : ((taken k).image Prod.fst).card = k := by
  rw [taken,image_image]
  have h : Injective (Prod.fst ∘ fun i : ℕ => (i+3,(0:ℕ))) := by
    intro x y h
    simpa using h
  rw [card_image_of_injective _ h,card_range]

theorem taken_in (k : ℕ) (hm : 0 < m) :
    taken k ⊆ range (k+3) ×ˢ range m := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hi) 3),mem_range.mpr hm⟩

theorem three_in (m k : ℕ) : three m ⊆ range (k+3) ×ˢ range m := by
  intro x hx
  obtain ⟨hi,hw⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) (by omega)),hw⟩

theorem taken_off (k : ℕ) (hx : X ⊆ three m) :
    Disjoint ((taken k).image Prod.fst) (X.image Prod.fst) := by
  apply disjoint_left.mpr
  intro i hi he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz,ht⟩ := mem_image.mp he
  have h := mem_range.mp (mem_product.mp (hx hz)).1
  change z.1 = j+3 at ht
  omega

theorem taken_three (k m : ℕ) : Disjoint (taken k) (three m) :=
  disjoint_left.mpr fun _ hi hh => disjoint_left.mp (taken_off k (Subset.rfl (s:=three m)))
    (mem_image_of_mem _ hi) (mem_image_of_mem _ hh)

theorem taken_legal (k : ℕ) (hm : 0 < m) :
    Legal (rows (range (k+3)) m (k+1)) (taken k) := by
  rw [rows_legal (taken_in k hm),taken_count]
  omega

theorem restricted (k : ℕ) (hm : 0 < m) (hx : X ⊆ three m) :
    Legal (minor m k) X ↔ (X.image Prod.fst).card ≤ 1 := by
  have he := union_subset (taken_in k hm) (hx.trans (three_in m k))
  rw [minor,residual_legal hx,rows_legal he,image_union,card_union_of_disjoint (taken_off k hx),
    taken_count]
  omega

theorem tiny (hm : 0 < m) (k : ℕ) (P : Finset (ℕ × ℕ) → Prop)
    (he : ∀ X ⊆ three m, Legal (minor m k) X ↔ P X) : wedge P ∅ (0,0) (1,0) (2,0) := by
  have h (X) (hx : X ⊆ three m) : P X ↔ (X.image Prod.fst).card ≤ 1 :=
    (he X hx).symm.trans (restricted k hm hx)
  have h₀ : (0,0) ∈ three m := by simp [three,hm]
  have h₁ : (1,0) ∈ three m := by simp [three,hm]
  have h₂ : (2,0) ∈ three m := by simp [three,hm]
  unfold wedge
  rw [h _ (insert_subset h₀ (empty_subset _)),h _ (insert_subset h₁ (empty_subset _)),
    h _ (insert_subset h₂ (empty_subset _)),
    h _ (insert_subset h₀ (insert_subset h₁ (empty_subset _))),
    h _ (insert_subset h₀ (insert_subset h₂ (empty_subset _))),
    h _ (insert_subset h₁ (insert_subset h₂ (empty_subset _)))]
  decide

end Quota



end
end Flagship.Containers.Routing
