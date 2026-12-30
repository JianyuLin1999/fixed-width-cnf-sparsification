import SixBase

/-!
# Linear counts with identical omission rows combined
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

def mark (h : Prop) : ℝ := if h then 1 else 0

theorem mark_nn (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num
theorem mark_le (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num
@[simp] theorem yes {p : Prop} (h : p) : mark p = 1 := if_pos h
@[simp] theorem no {p : Prop} (h : ¬p) : mark p = 0 := if_neg h

def bill (A : Finset I) (g : Finset I → ℝ) : ℝ :=
  ∑ v ∈ living a.W a.f A, a.w v * g (omissions a.f A v)

def amt (A : Finset I) (g : Finset I → Prop) : ℝ := a.bill A (fun R => mark (g R))
def u (A S : Finset I) : ℝ := a.amt A (fun R => R = S)
def β (A : Finset I) : ℝ := mass a.w (living a.W a.f A) - a.z A

theorem less {g h : Finset I → ℝ} (ht : ∀ R, a.row A R → g R ≤ h R) :
    a.bill A g ≤ a.bill A h := by
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (ht _ (mem_filter.mp hv).2) (a.pos v).le

theorem agree {g h : Finset I → ℝ} (ht : ∀ R, a.row A R → g R = h R) :
    a.bill A g = a.bill A h :=
  le_antisymm (a.less fun R hr => (ht R hr).le) (a.less fun R hr => (ht R hr).ge)

theorem plus (A : Finset I) (g h : Finset I → ℝ) :
    a.bill A g + a.bill A h = a.bill A (fun R => g R + h R) := by
  simp only [bill,mul_add,sum_add_distrib]

theorem minus (A : Finset I) (g h : Finset I → ℝ) :
    a.bill A g - a.bill A h = a.bill A (fun R => g R - h R) := by
  simp only [bill,mul_sub,sum_sub_distrib]

theorem times (A : Finset I) (c : ℝ) (g : Finset I → ℝ) :
    c * a.bill A g = a.bill A (fun R => c * g R) := by
  simp only [bill,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem zero (A : Finset I) : a.bill A (fun _ => 0) = 0 := by simp [bill]

theorem total (A : Finset I) : a.β A + a.z A = a.bill A (fun _ => 1) := by
  simp [β,bill,mass]

theorem nn (A : Finset I) (g : Finset I → Prop) : 0 ≤ a.amt A g := by
  rw [← a.zero A]
  exact a.less fun _ _ => mark_nn _

theorem un (A S : Finset I) : 0 ≤ a.u A S := a.nn _ _

theorem inc {g h : Finset I → Prop} (ht : ∀ R, a.row A R → g R → h R) :
    a.amt A g ≤ a.amt A h := by
  apply a.less
  intro R hr
  by_cases h : g R
  · simp [h,ht R hr h]
  simpa only [no h] using mark_nn _

theorem select (A : Finset I) (g : Finset I → Prop) :
    a.amt A g = mass a.w ((living a.W a.f A).filter fun v => g (omissions a.f A v)) := by
  simp [amt,bill,mass,sum_filter,mark]

theorem total_omitted (hi : i ∈ A) : a.β A = a.amt A (fun R => i ∈ R) := by
  rw [select,β,sub_eq_of_eq_add (joint_omitted a.opt hi).symm]
  congr 1
  ext
  simp [hi]

theorem entries (A : Finset I) :
    (A.card : ℝ) * a.β A = a.bill A (fun R => (R.card:ℝ)) := by
  calc
    _ = ∑ _i ∈ A, a.β A := by simp
    _ = ∑ i ∈ A, mass a.w (living a.W a.f A \ a.f i) := by
      refine sum_congr rfl fun i hi => ?_
      exact sub_eq_iff_eq_add.mpr (joint_omitted a.opt hi).symm
    _ = _ := by
      rw [incidences (Subset.rfl : A ⊆ A)]
      exact sum_congr rfl fun v hv => by rw [inter_eq_right.mpr (mem_filter.mp hv).2.sub.1]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
