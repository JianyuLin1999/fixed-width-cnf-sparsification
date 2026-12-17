import ReachMaps

/-!
# Uniform averages on a finite word space
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {f g : J → ℝ}

def avg (f : J → ℝ) := (∑ u, f u)/(Fintype.card J:ℝ)

theorem avg_mul (f : J → ℝ) (a : ℝ) : avg (fun x => a * f x) = a * avg f := by
  unfold avg
  rw [← Finset.mul_sum,mul_div_assoc]

theorem avg_sub (f g : J → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [sum_sub_distrib,sub_div]

theorem avg_add (f g : J → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib,add_div]

theorem avg_const [Nonempty J] (a : ℝ) : avg (fun _ : J => a) = a := by
  have h : (Fintype.card J:ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀ _ h]

theorem avg_le (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_centre [Nonempty J] (f : J → ℝ) :
    avg (fun x => (f x-avg f)^2) = avg (fun x => (f x)^2) - (avg f)^2 := by
  simp_rw [show ∀ x, (f x-avg f)^2 = (f x)^2-(2*avg f)*f x + (avg f)^2 from fun x => by ring]
  rw [avg_add,avg_const,avg_sub,avg_mul]
  ring

theorem avg_change (i : ι) (f : (ι → J) → ℝ) :
    avg (fun x => avg (fun y => f (update x i y))) = avg f := by
  let e : ((ι → J) × J) → ((ι → J) × J) := fun p => (update p.1 i p.2,p.1 i)
  have he : Involutive e := by intro p; simp [e]
  let σ := Involutive.toPerm e he
  have hh := Fintype.sum_equiv σ (fun z => f (update z.1 i z.2)) (fun z => f z.1)
    (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  by_cases hJ : Nonempty J
  · have hp : (Fintype.card J:ℝ) ≠ 0 := by positivity
    unfold avg
    rw [← sum_div,hh]
    simp [← Finset.mul_sum,mul_div_cancel_left₀ _ hp]
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    have : IsEmpty (ι → J) := ⟨fun g => isEmptyElim (g i)⟩
    simp [avg]

end
end Flagship.Containers.Routing.Sprinkle.Words
