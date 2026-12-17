import RobustCriterion

/-!
# Products of local systems with disjoint label alphabets
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {I X L : Type} [Fintype I]

def tagged (F : I → Finset L) : Finset (I × L) :=
  univ.biUnion fun i => (F i).image (fun l => (i,l))

@[simp] theorem tagged_mem {F : I → Finset L} {i : I} {l : L} :
    (i,l) ∈ tagged F ↔ l ∈ F i := by simp [tagged]

theorem tagged_rows (F : I → Finset L) (i : I) :
    rows (tagged F) i = F i := by ext; simp

theorem rows_card (D : Finset (I × L)) : ∑ i, ((rows D i).card:ℝ) = D.card :=
  (rows_total D).symm

theorem tagged_card (F : I → Finset L) :
    ((tagged F).card:ℝ) = ∑ i, ((F i).card:ℝ) := by
  rw [← rows_card]
  simp only [tagged_rows]

theorem tagged_hits (F : I → Finset L) (D : Finset (I × L)) :
    hits (tagged F) D = ∑ i, hits (F i) (rows D i) := by
  unfold hits
  rw [← rows_card]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  ext l
  simp

namespace Side

def product (P : Side X L) (I : Type) [Fintype I] : Side (I → X) (I × L) where
  base := Fintype.piFinset fun _ => P.base
  full := Fintype.piFinset fun _ => P.full
  label x := tagged fun i => P.label (x i)
  proxy x := tagged fun i => P.proxy (x i)

@[simp] theorem base_prod {P : Side X L} {x : I → X} :
    x ∈ (P.product I).base ↔ ∀ i, x i ∈ P.base :=
  Fintype.mem_piFinset

@[simp] theorem full_prod {P : Side X L} {x : I → X} :
    x ∈ (P.product I).full ↔ ∀ i, x i ∈ P.full :=
  Fintype.mem_piFinset

theorem norm_prod (P : Side X L) (I : Type) [Fintype I] :
    (P.product I).norm = P.norm ^ Fintype.card I := by
  simp [product,norm,Fintype.card_piFinset]

theorem sum_prod (P : Side X L) (g : I → X → ℝ) :
    (∑ x ∈ (P.product I).base, ∏ i, g i (x i)) = ∏ i, ∑ a ∈ P.base, g i a :=
  sum_prod_piFinset P.base g

theorem Base.product {P : Side X L} {w : ℝ} (h : P.Base w) (I : Type) [Fintype I] :
    (P.product I).Base (size I*w) := by
  refine ⟨fun _ hx => base_prod.mpr (fun i => h.full (full_prod.mp hx i)),?_,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := h.has
    exact ⟨fun _ => x,full_prod.mpr (fun _ => hx)⟩
  · intro x hx
    rw [Side.product,tagged_card]
    rw [sum_congr rfl (fun i _ => h.count _ (full_prod.mp hx i)),sum_const,
      nsmul_eq_mul,card_univ,size]
  · intro x hx e he
    rcases e with ⟨i,l⟩
    simp only [Side.product,tagged_mem] at he ⊢
    exact h.sub _ (base_prod.mp hx i) he
  intro x hx
  rw [Side.product,tagged_card]
  refine (sum_le_sum fun i _ => h.cap _ (base_prod.mp hx i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,size]

end Side
end
end Robust
