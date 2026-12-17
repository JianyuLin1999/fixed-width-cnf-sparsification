import RowTuples

/-!
# Upper and lower exceptional sets for an arbitrary bounded vertex weight
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {C : A → A → Prop} {c s : ℝ} {f : A → ℝ}

def kernel (C : A → A → Prop) (c : ℝ) (x y : A) := if C x y then c else 0
def restricted (C : A → A → Prop) (f : A → ℝ) (x y : A) := if C x y then f y else 0
def total (f : A → ℝ) := ∑ y, f y

theorem UnitWeight.nn (h : UnitWeight f) : 0 ≤ total f := sum_nonneg fun _ _ => (h _).1

omit [Fintype A] in
theorem UnitWeight.restrict (h : UnitWeight f) (C : A → A → Prop) (x : A) :
    UnitWeight (restricted C f x) := by
  intro y
  unfold restricted
  split
  · exact h y
  norm_num

theorem sub_total (hf : UnitWeight f) (C : A → A → Prop) (x : A) :
    total (restricted C f x) ≤ total f := by
  refine sum_le_sum fun y _ => ?_
  unfold restricted
  split
  · exact le_rfl
  exact (hf _).1

def Jumbled (C : A → A → Prop) (c s : ℝ) :=
  ∀ f, UnitWeight f → ∀ U : Finset A,
    |∑ x ∈ U, (c*total (restricted C f x) - total f)| ≤ s^2

theorem from_cut {e : ℝ} (h : Mixed (kernel C c) e) (he : e*size A^2 ≤ s^2) :
    Jumbled C c s := by
  intro f hf U
  let g := fun x => if x ∈ U then (1:ℝ) else 0
  have hg : UnitWeight g := fun x => by unfold g; split <;> norm_num
  have hh := (h g f hg hf).trans he
  have hj (x y : A) :
      g x * f y * (kernel C c x y-1) = if x ∈ U then c*restricted C f x y - f y else 0 := by
    simp only [g,kernel,restricted]
    split_ifs <;> ring
  simp only [bilinear,hj,sum_ite_irrel,sum_const_zero,sum_sub_distrib,← mul_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter] at hh
  simpa only [total,sum_sub_distrib,← mul_sum] using hh

def above (C : A → A → Prop) (c s : ℝ) (f : A → ℝ) :=
  univ.filter fun x => total f + s < c*total (restricted C f x)

def below (C : A → A → Prop) (c s : ℝ) (f : A → ℝ) :=
  univ.filter fun x => c*total (restricted C f x) < total f - s

theorem Jumbled.above_size (h : Jumbled C c s) (hs : 0 < s) (hf : UnitWeight f) :
    ((above C c s f).card:ℝ) ≤ s := by
  apply le_of_mul_le_mul_right _ hs
  rw [← nsmul_eq_mul,← sum_const,← sq]
  refine (sum_le_sum ?_).trans (abs_le.mp (h f hf (above C c s f))).2
  intro x hx
  linarith only [(mem_filter.mp hx).2]

theorem Jumbled.below_size (h : Jumbled C c s) (hs : 0 < s) (hf : UnitWeight f) :
    ((below C c s f).card:ℝ) ≤ s := by
  apply le_of_mul_le_mul_right _ hs
  rw [← nsmul_eq_mul,← sum_const,← sq]
  have hb := (abs_le'.mp (h f hf (below C c s f))).2
  rw [← sum_neg_distrib] at hb
  refine (sum_le_sum ?_).trans hb
  intro x hx
  linarith only [(mem_filter.mp hx).2]

end
end Robust.Mixing
