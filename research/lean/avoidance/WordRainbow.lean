import WordDistance

/-!
# Almost full coordinates in every large family
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def holes (A : Finset (ι → J)) : Finset (ι × J) :=
  univ.filter fun e => ∀ x ∈ A, x e.1 ≠ e.2

def dense (A : Finset (ι → J)) (δ : ℝ) : Prop :=
  A.Nonempty ∧ A.card ≤ Fintype.card J ∧ (holes A).card < δ * Fintype.card ι

variable [AddGroup J] {A : Finset (ι → J)}

def row (h : A.Nonempty) (x : ι → J) (j : J) := closeTo A h (x+fun _ => j)

def batch (h : A.Nonempty) (x : ι → J) : Finset (ι → J) := univ.image (row h x)

theorem missing (ha : A.Nonempty) (x : ι → J) :
    (holes (batch ha x)).card ≤ ∑ j : J, walks A ha (x+fun _ => j) := by
  let L (j : J) := univ.filter fun i => x i+j ≠ row ha x j i
  let B (j : J) := (L j).image fun i => (i,x i+j)
  have h : holes (batch ha x) ⊆ univ.biUnion B := by
    rintro ⟨i,y⟩ hu
    let j := -x i + y
    have he : x i + j = y := add_neg_cancel_left _ _
    have hx := (mem_filter.mp hu).2 (row ha x j)
      (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    have hn : x i + j ≠ row ha x j i := he.symm ▸ Ne.symm hx
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,hn⟩,by simp [he]⟩⟩
  have hh : (holes (batch ha x)).card ≤ ∑ j : J, (L j).card :=
    (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  change ((holes (batch ha x)).card:ℝ) ≤ ∑ j : J, ((L j).card:ℝ)
  exact_mod_cast hh

theorem enough (h : A.Nonempty) (x : ι → J) : (batch h x).Nonempty ∧
    batch h x ⊆ A ∧ (batch h x).card ≤ Fintype.card J := by
  refine ⟨⟨_,mem_image.mpr ⟨(0:J),mem_univ _,rfl⟩⟩,?_,card_image_le.trans (le_of_eq card_univ)⟩
  exact image_subset_iff.mpr fun j _ => (within h _).1

theorem rainbow_mean (h : A.Nonempty)
    (ho : ∀ B ⊆ A, ¬dense B δ) :
    δ * Fintype.card ι ≤ Fintype.card J * avg (walks A h) := by
  have h₁ : ∀ x : ι → J, δ * Fintype.card ι ≤ ∑ j : J, walks A h (x+fun _ => j) := by
    intro x
    obtain ⟨h₁,h₂,h₃⟩ := enough h x
    exact le_trans (not_lt.mp (fun h₄ => ho _ h₂ ⟨h₁,h₃,h₄⟩)) (missing h x)
  apply le_of_le_of_eq ((avg_const (J:=ι → J) _).symm.le.trans (avg_le h₁))
  unfold avg
  rw [sum_comm]
  have h₂ (j : J) : ∑ x, walks A h (x + fun _ => j) = ∑ x, walks A h x :=
    Fintype.sum_equiv (Equiv.addRight (fun _ => j)) _ _ (fun _ => rfl)
  simp_rw [h₂]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_assoc]

theorem rainbow (hm : 0 < Fintype.card ι) (hδ : 0 < δ)
    (ho : ∀ B ⊆ A, ¬dense B δ) :
    A.card * δ^2 * Fintype.card ι ≤ (Fintype.card (ι → J):ℝ) * (Fintype.card J:ℝ)^2 := by
  rcases A.eq_empty_or_nonempty with he|h
  · rw [he,card_empty,Nat.cast_zero,zero_mul,zero_mul]
    positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (rainbow_mean h ho) 2)
    (Nat.cast_nonneg (α:=ℝ) A.card)
  have h₂ := mul_le_mul_of_nonneg_left (dense_mean h)
    (sq_nonneg (Fintype.card J:ℝ))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hm)
  nlinarith only [h₁,h₂]

end
end Flagship.Containers.Routing.Sprinkle.Words
