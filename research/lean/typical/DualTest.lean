import LinearMarks

/-!
# Lifting a uniform test over sets to real coefficients by finite duality
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
variable {w : Point n → ℝ}


theorem test_decomposition (H : Graph n 2) (ψ w : Point n → ℝ) (h : ℕ) (X : Point n)
    (v : Fin n) (G : Finset (Point n)) :
    ∑ E ∈ G, ψ E * test H {E} h (fun _ Y => w Y) X v =
      fluct H (fun E => if E ∈ G then ψ E else 0) w h X v := by
  simp only [test,mul_sum]
  rw [sum_comm,fluct]
  refine sum_congr rfl fun Y _ => ?_
  rw [←shake_linear,mul_sum]
  exact sum_congr rfl fun E _ => mul_left_comm _ _ _

theorem test_atoms (H : Graph n 2) (φ ψ w : Point n → ℝ)
    (A : Finset (Point n)) (i r h : ℕ) (G : Finset (Point n)) :
    (∑ E ∈ G, ψ E * tip A i (fun X v =>
       expansion φ r X * test H {E} h (fun _ Y => w Y) X v)) =
    tip A i (fun X v =>
       expansion φ r X * fluct H (fun E => if E ∈ G then ψ E else 0) w h X v) := by
  simp only [← tip_mul]
  rw [← tip_sum]
  congr 1
  funext X v
  rw [←test_decomposition,mul_sum]
  exact sum_congr rfl fun E _ => mul_left_comm _ _ _

theorem sum_sign {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (hb : ∀ U : Finset ι, |∑ u ∈ U, f u| ≤ b) (ha : 0 ≤ a)
    (hg : ∀ u, |g u| ≤ a) :
    |∑ u, g u * f u| ≤ a * (2*b) := by
  have hs : ∑ u, |f u| ≤ 2*b := by
    let p := fun u => 0 ≤ f u
    have hh : ∑ u ∈ univ.filter p, |f u| = ∑ u ∈ univ.filter p, f u :=
      sum_congr rfl fun _ hu => abs_of_nonneg (mem_filter.mp hu).2
    have hh' : ∑ u ∈ univ.filter (fun u => ¬ p u), |f u| =
        -∑ u ∈ univ.filter (fun u => ¬ p u), f u := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun _ hu => abs_of_neg (lt_of_not_ge (mem_filter.mp hu).2)
    rw [←sum_filter_add_sum_filter_not univ p,hh,hh']
    linarith only [(abs_le.mp (hb (univ.filter p))).2,
      (abs_le.mp (hb (univ.filter (fun u => ¬ p u)))).1]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs ha)
  rw [mul_sum]
  exact sum_le_sum fun u _ => by rw [abs_mul];exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)

end
end Typical.Survival
