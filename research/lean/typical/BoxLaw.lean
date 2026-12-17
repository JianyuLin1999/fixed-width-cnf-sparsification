import Mathlib

/-!
# Finite probability laws for the random box construction
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]


structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem yes {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] theorem no {P : Prop} (h : ¬P) : flag P = 0 := if_neg h
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag;split <;>norm_num
theorem flag_sq (P : Prop) : flag P * flag P = flag P := by unfold flag;split <;>norm_num

theorem sum_flags (s : Finset A) (P : A → Prop) [DecidablePred P] :
    ∑ i ∈ s, flag (P i) = ((s.filter P).card:ℝ) := by
  have he := sum_filter (s:=s) P (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  exact sum_congr rfl (fun i _ => by by_cases h : P i <;> simp [h])

namespace Law

def E (μ : Law X) (f : X → ℝ) : ℝ := ∑ x, μ.mass x * f x

variable (μ : Law X) (ν : Law Y)

theorem bound {f g : X → ℝ} (h : ∀ i, 0 < μ.mass i → f i ≤ g i) :
    μ.E f ≤ μ.E g := by
  refine sum_le_sum fun i _ => ?_
  rcases (μ.nn i).eq_or_lt with he|hi
  · simp [←he]
  exact mul_le_mul_of_nonneg_left (h i hi) hi.le

theorem mono {f g : X → ℝ} (h : ∀ i, f i ≤ g i) : μ.E f ≤ μ.E g :=
  μ.bound fun i _ => h i

theorem eq {f g : X → ℝ} (h : ∀ i, f i = g i) : μ.E f = μ.E g := congrArg _ (funext h)

theorem pos {f : X → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ μ.E f :=
  sum_nonneg fun i _ => mul_nonneg (μ.nn i) (h i)

@[simp] theorem const (c : ℝ) : μ.E (fun _ => c) = c := by
  simp [E,←sum_mul,μ.total]

theorem le {f : X → ℝ} (h : ∀ i, f i ≤ c) : μ.E f ≤ c :=
  (μ.mono h).trans_eq (μ.const _)

theorem ge {f : X → ℝ} (h : ∀ i, c ≤ f i) : c ≤ μ.E f :=
  (μ.const _).symm.trans_le (μ.mono h)

theorem plus (f g : X → ℝ) :
    μ.E (fun x => f x + g x) = μ.E f + μ.E g := by simp [E,mul_add,sum_add_distrib]

theorem minus (f g : X → ℝ) :
    μ.E (fun x => f x - g x) = μ.E f - μ.E g := by simp [E,mul_sub,sum_sub_distrib]

theorem mul (c : ℝ) (f : X → ℝ) :
    μ.E (fun x => c * f x) = c * μ.E f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mul' (f : X → ℝ) (c : ℝ) :
    μ.E (fun x => f x * c) = μ.E f * c := by simp [E,sum_mul,mul_assoc]

theorem sum (s : Finset A) (f : A → X → ℝ) :
    μ.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E,mul_sum]
  rw [Finset.sum_comm]

theorem swap (f : X → Y → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem find (f : X → ℝ) : ∃ x, μ.E f ≤ f x := by
  have hn : (univ : Finset X).Nonempty := by
    by_contra h
    have he := μ.total
    simp [not_nonempty_iff_eq_empty.mp h] at he
  obtain ⟨i,_,h⟩ := exists_max_image univ f hn
  exact ⟨i,μ.le (fun j => h _ (mem_univ j))⟩

theorem find_small (f : X → ℝ) : ∃ x, f x ≤ μ.E f := by
  obtain ⟨x,h⟩ := μ.find (fun i => (-1)*f i)
  rw [mul] at h
  exact ⟨x,by linarith⟩

def unit (x : X) : Law X :=
  ⟨fun y => flag (x=y),fun _ => flag_nn _,by simp [flag]⟩

@[simp] theorem unit_apply (x : X) (f : X → ℝ) : (unit x).E f = f x := by
  simp [unit,E,flag]

def flat (X : Type) [Fintype X] [Nonempty X] : Law X :=
  ⟨fun _ => (Fintype.card X:ℝ)⁻¹,fun _ => by positivity,by simp [Fintype.card_ne_zero]⟩

def prod (μ : Law X) (ν : Law Y) : Law (X × Y) :=
  ⟨fun z => μ.mass z.1 * ν.mass z.2,fun z => mul_nonneg (μ.nn _) (ν.nn _),by
    simp only [Fintype.sum_prod_type,←Finset.mul_sum,ν.total,mul_one,μ.total]⟩

theorem pair (f : X × Y → ℝ) :
    (μ.prod ν).E f = μ.E (fun x => ν.E (fun y => f (x,y))) := by
  simp [E,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

def coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Law Bool :=
  ⟨fun i => if i then p else 1-p,fun i => by split <;> linarith,by simp⟩

theorem toss (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Bool → ℝ) :
    (coin p hp hp').E f = p * f true + (1-p)*f false := by simp [E,coin]
end Law

end
end Typical.Boxes
