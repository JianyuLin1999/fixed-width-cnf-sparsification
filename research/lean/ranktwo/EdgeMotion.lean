import EdgePartition

/-!
# A moving test function under exposure of only part of the ground set
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem increasing_test (hw : ∀ v, 0 < w v) (ht : 0 < t)
    {F G : ℝ → Finset V → ℝ} (hs : S ⊆ W)
    (h₀ : ∀ Y, Disjoint S Y → F 0 Y = 0)
    (hd : ∀ s ∈ Set.Icc 0 t, ∀ X, HasDerivAt (fun r => F r X) (G s X) s)
    (h : ∀ s ∈ Set.Icc 0 t, ∀ X, 0 ≤ advance S w (F s) X + G s X) :
    0 ≤ mean W w t (F t) := by
  have hsj : Disjoint (W \ S) S := sdiff_disjoint
  have hu : (W \ S) ∪ S = W := sdiff_union_of_subset hs
  conv_rhs => rw [←hu,Profile.blocks hsj]
  rw [←Profile.fixed (W \ S) w t 0]
  apply Profile.monotone ht.le (fun i _ => (hw i).le)
  intro Y hy
  have hi := hsj.symm.mono_right hy
  let A := fun s (X : Finset V) => F s (X ∪ Y)
  let D := fun s (X : Finset V) => G s (X ∪ Y)
  have hp := rising ht.le (F:=fun s => pool S w s (A s))
    (g:=fun s => pool S w s (fun X => advance S w (A s) X + D s X))
    (fun s hs' => varying S w (F:=A) (fun X => hd s hs' (X ∪ Y))) (by
      intro s hs'
      refine sum_nonneg fun X hx => mul_nonneg
        (line_nn hs'.1 (fun i _ => (hw i).le) (mem_powerset.mp hx)) ?_
      simpa only [advance,A,D,insert_union] using h s hs' (X ∪ Y))
  rw [pool_zero,show A 0 ∅ = 0 by simp [A,h₀ Y hi],←scale_pool] at hp
  have hq := nonneg_of_mul_nonneg_right hp (exp_pos _)
  simpa only [A,union_comm Y] using hq

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
