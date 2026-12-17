import LinkUpdate

/-!
# Selection of one legal set controlling both today's cost and the subsequent budget
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def factor (r k s : ℕ) : ℝ := 2^k * (1/256:ℝ)^s * feeCount r (k-s)

theorem factor_nn (r k s : ℕ) : 0 ≤ factor r k s := by unfold factor; positivity

theorem affordable (hr : ranked H W r) (ha : A ⊆ H) (hA : ranked A W k)
    (hq : 0 < q) (ht : thinLinks H W q x d) (hu : d ≤ 1/2) (hd : 0 ≤ d)
    (hs : k-s = 1 ∨ k-s ≤ s) (hb : 0 ≤ b) (m : ℕ) :
    ∃ X, Legal H X ∧ bill q (delayed H A X s) +
      b * envelope W (256*q) (x+d*X.card) d m ≤
        (factor r k s + b) * ((1+2*d) * envelope W (256*q) x d (m+1)) := by
  let I := inputs H W
  let w := tilt H W (256*q) q
  let f := factor r k s
  let E := fun X : Finset V => envelope W (256*q) (x+d*X.card) d m
  let B := (1+2*d) * envelope W (256*q) x d (m+1)
  let C := fun X => bill q (delayed H A X s)
  have hf : 0 ≤ f := factor_nn _ _ _
  have hw (X : Finset V) : 0 < w X := by unfold w tilt; positivity
  have hm : ∑ X ∈ I, w X * C X ≤ f * ∑ X ∈ I, w X * E X := by
    refine (marked_switch (p := 256*q) (a := q) (α := 1/256)
      (fun E he => (hr E he).2.2) ha hA (by positivity) hq.le
      (by norm_num) (by norm_num) (by linarith) le_rfl hs).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun X hX =>
      mul_le_mul_of_nonneg_left ?_ (hw X).le) hf
    exact (ht X (mem_filter.mp hX).2).trans (le_add_of_nonneg_right (by positivity))
  have hh : ∑ X ∈ I,w X*E X ≤ (∑ X ∈ I,w X)*B :=
    one_step (by positivity) hq.le hr.base ht hu hd m
  have hi : I.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hr.base.empty_ok⟩⟩
  have hi' : (∑ X ∈ I, w X * (C X + b*E X)) ≤ ∑ X ∈ I, w X * ((f+b) * B) := by
    calc
      _ = ∑ X ∈ I, w X*C X + b * ∑ X ∈ I,w X*E X := by
        rw [mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun X _ => by ring
      _ ≤ (f+b) * ∑ X ∈ I,w X*E X := by rw [add_mul]; gcongr
      _ ≤ (f+b) * ((∑ X ∈ I,w X)*B) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [← sum_mul]; ring
  obtain ⟨X,hX,hc⟩ := exists_le_of_sum_le hi hi'
  exact ⟨X,(mem_filter.mp hX).2, le_of_mul_le_mul_left hc (hw X)⟩

end
end Flagship.Containers.Routing
