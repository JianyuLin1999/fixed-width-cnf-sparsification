import Bernoulli

/-!
# Product weights on arbitrary finite coordinate sets
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}


def prodAvg (p : ℝ) (S : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ Y ∈ S.powerset, (p^Y.card * (1-p)^(S.card-Y.card)) * f Y

theorem monotone (hp : 0 ≤ p) (hp' : p ≤ 1) {S : Finset V} {f g : Finset V → ℝ}
    (h : ∀ Y ⊆ S, f Y ≤ g Y) : prodAvg p S f ≤ prodAvg p S g := by
  have hn := sub_nonneg.mpr hp'
  exact sum_le_sum fun _ hy => mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp hy)) (by positivity)

theorem add (p : ℝ) (S : Finset V) (f g : Finset V → ℝ) :
    prodAvg p S (fun Y => f Y + g Y) = prodAvg p S f + prodAvg p S g := by
  simp [prodAvg,mul_add,sum_add_distrib]

theorem sub (p : ℝ) (S : Finset V) (f g : Finset V → ℝ) :
    prodAvg p S (fun Y => f Y - g Y) = prodAvg p S f - prodAvg p S g := by
  simp [prodAvg,mul_sub,sum_sub_distrib]

theorem scale (p t : ℝ) (S : Finset V) (f : Finset V → ℝ) :
    prodAvg p S (fun Y => t * f Y) = t * prodAvg p S f := by
  rw [prodAvg,prodAvg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq V] {s t : Finset V}

omit [DecidableEq V] in
@[simp] theorem empty (p : ℝ) (f : Finset V → ℝ) : prodAvg p ∅ f = f ∅ := by simp [prodAvg]

theorem next {v : V} (h : v ∉ s) (p : ℝ) (f : Finset V → ℝ) :
    prodAvg p (insert v s) f = (1-p)*prodAvg p s f + p*prodAvg p s (fun Y => f (insert v Y)) := by
  rw [prodAvg,sum_powerset_insert h,prodAvg,prodAvg,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun Y hy => ?_
    have hh := card_le_card (mem_powerset.mp hy)
    rw [card_insert_of_notMem h,show s.card+1-Y.card = s.card-Y.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl fun Y hy => ?_
  have hv : v ∉ Y := fun he => h (mem_powerset.mp hy he)
  rw [card_insert_of_notMem hv,card_insert_of_notMem h,Nat.add_sub_add_right,pow_succ]
  ring

omit [DecidableEq V] in
@[simp] theorem const (p t : ℝ) (s : Finset V) : prodAvg p s (fun _ => t) = t := by
  induction s using Finset.induction_on with
  | empty => exact empty p _
  | insert v s h ih => rw [next h,ih];ring

theorem separate (p : ℝ) (hd : Disjoint s t) (f : Finset V → ℝ) :
    prodAvg p (s ∪ t) f = prodAvg p s (fun X => prodAvg p t (fun Y => f (X ∪ Y))) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert v s h ih =>
    obtain ⟨hv,hs⟩ := disjoint_insert_left.mp hd
    rw [insert_union,next (by simp [h,hv]),next h,ih hs,ih hs]
    simp only [insert_union]

theorem factor (p : ℝ) (hd : Disjoint s t) (f g h : Finset V → ℝ)
    (split : ∀ X ⊆ s, ∀ Y ⊆ t, f (X ∪ Y) = g X * h Y) :
    prodAvg p (s ∪ t) f = prodAvg p s g * prodAvg p t h := by
  rw [separate p hd]
  have hh : prodAvg p s (fun X => prodAvg p t (fun Y => f (X ∪ Y))) =
      prodAvg p s (fun X => g X * prodAvg p t h) := by
    refine sum_congr rfl (fun X hx => ?_)
    change _ * prodAvg p t (fun Y => f (X ∪ Y)) = _ * (g X * prodAvg p t h)
    rw [← scale p (g X) t h]
    apply congrArg (fun y : ℝ => p^X.card*(1-p)^(s.card-X.card)*y)
    unfold prodAvg
    refine sum_congr rfl fun Y hy => ?_
    dsimp only
    rw [split X (mem_powerset.mp hx) Y (mem_powerset.mp hy)]
  rw [hh,mul_comm]
  simpa only [mul_comm (prodAvg p t h)] using scale p (prodAvg p t h) s g

end
end Flagship.Containers.Test
