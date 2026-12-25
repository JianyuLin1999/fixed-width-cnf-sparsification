import BendEvent

/-!
# Bounding the number of ordered explanations of a prescribed trace
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

def both (H : Graph V) (W : Finset V) (i j : V) (X : Finset V) :=
  if i ∈ blocked H W X ∧ j ∈ blocked H W X then okay H X else 0

theorem witness_sum (H : Graph V) (W : Finset V) (w : V → ℝ) (i j : V) :
    ∑ x ∈ adj H W i, ∑ y ∈ adj H W j, witness H w x y =
      common H W w i j + openPaths H W w i j := by
  simp only [witness,sum_add_distrib,common,openPaths]
  congr 1
  apply sum_congr rfl
  intro x hx
  simp [adj, (adj_mem.mp hx).1]

theorem short_trace {A : Finset V} (h : A.card ≤ 2) (U : Finset V) :
    ∑ x ∈ U, (if x ∈ A then (1:ℝ) else 0) ≤ 2 := by
  rw [sum_boole]
  have he : #(U.filter (· ∈ A)) ≤ 2 :=
    (card_le_card (show U.filter (· ∈ A) ⊆ A from fun _ hx => (mem_filter.mp hx).2)).trans h
  exact_mod_cast he

theorem multiplicity (hb : Based H W) (i j : V) (X : Finset V) :
    (∑ x ∈ adj H W i, ∑ y ∈ adj H W j, traceOn H (hood H W i j) {x,y} X) ≤
      4*both H W i j X := by
  let A := X ∩ hood H W i j
  by_cases h : ∃ x ∈ adj H W i, ∃ y ∈ adj H W j, A = {x,y}
  · obtain ⟨x,hx,y,hy,he⟩ := h
    have hi := blocked_by hb (adj_mem.mp hx).2
      ((mem_inter.mp (show x ∈ A by rw [he]; simp)).1)
    have hj := blocked_by hb (adj_mem.mp hy).2
      ((mem_inter.mp (show y ∈ A by rw [he]; simp)).1)
    have ha : A.card ≤ 2 := by rw [he]; exact card_le_two
    let f (v : V) : ℝ := if v ∈ A then 1 else 0
    have hn (v : V) : 0 ≤ f v := by unfold f; split <;> norm_num
    rw [both,if_pos ⟨hi,hj⟩]
    apply le_trans (b:=((∑ v ∈ adj H W i, f v) * (∑ v ∈ adj H W j, f v)) * okay H X)
    · rw [Finset.sum_mul,Finset.sum_mul]
      apply sum_le_sum
      intro l _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply sum_le_sum
      intro r _
      unfold traceOn
      change (if A = _ then _ else _) ≤ _
      split
      next hr => simp [f,hr]
      exact mul_nonneg (mul_nonneg (hn l) (hn r)) (ok_nn _ _)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (short_trace ha _) (short_trace ha _) (sum_nonneg fun v _ => hn v)
        zero_le_two).trans_eq (by norm_num)) (ok_nn _ _)
  push Not at h
  have hz : (∑ x ∈ adj H W i, ∑ y ∈ adj H W j, traceOn H (hood H W i j) {x,y} X) = 0 :=
    sum_eq_zero fun _ hx => sum_eq_zero fun _ hy => if_neg (h _ hx _ hy)
  rw [hz,both]
  apply mul_nonneg (by norm_num)
  split <;> [exact ok_nn _ _; exact le_rfl]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
