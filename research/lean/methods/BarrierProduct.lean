import BarrierMaps

/-!
# Independence on disjoint coordinates
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem joint (hd : Disjoint W D) (a : ℝ) (f : Finset V → ℝ) :
    law (W ∪ D) a f = law W a (fun X => law D a (fun Y => f (X ∪ Y))) := by
  simp only [law,op,split_cube hd,card_union_of_disjoint hd,pow_add,
    div_eq_mul_inv,mul_inv_rev]
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro X hx
  rw [sum_mul]
  have : ∀ Y ⊆ D, (X ∪ Y).card = X.card+Y.card := fun Y hy =>
    card_union_of_disjoint (hd.mono (mem_powerset.mp hx) hy)
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro Y hy
  rw [this _ (mem_powerset.mp hy),pow_add];ring

omit [DecidableEq V] in
theorem law_left (W : Finset V) (a x : ℝ) (f : Finset V → ℝ) :
    law W a (fun X => x * f X) = x * law W a f := by
  rw [law,law,←mul_div_assoc,op,op,mul_sum]
  exact congrArg (· / Real.exp a ^ W.card) (sum_congr rfl (fun _ _ => by ring))

omit [DecidableEq V] in
theorem law_right (W : Finset V) (a x : ℝ) (f : Finset V → ℝ) :
    law W a (fun X => f X * x) = law W a f * x := by
  simp only [mul_comm _ x,law_left]

theorem independent (hd : Disjoint W D) (a : ℝ)
    (he : ∀ X ⊆ W, ∀ Y ⊆ D, h₀ (X ∪ Y) = f X * g Y) :
    law (W ∪ D) a h₀ = law W a f * law D a g := by
  rw [joint hd,←law_right]
  apply law_congr _ a
  intro X hx
  rw [←law_left]
  exact law_congr (he X hx) a

theorem swap (W D : Finset V) (t u : ℝ) (K : Graph V) :
    law W t (Sprinkle.Z K D u) = law D u (Sprinkle.Z K W t) := by
  unfold Sprinkle.Z law op
  simp only [div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by rw [union_comm X Y];ring

end
end Flagship.Containers.Routing.RatioBound.Barrier
