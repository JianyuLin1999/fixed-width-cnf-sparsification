import WalkBranch

/-!
# An exponential inequality for arbitrary ranks and ground sets
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}
variable {O : Finset Ω} {μ : Ω → ℝ} {g : Ω → V → ℝ}

/-- No independence is assumed. The products in Joint are taken on sets,
so no moment with a repeated exponent is needed. -/
theorem moment (hr : ranked H W r) (ha : 0 ≤ a) (hu : ∀ i, 1 ≤ u i)
    (hb : 0 ≤ β) (hs : (r:ℝ)*β*(1+β)^r ≤ 1)
    (hm : ∀ ω ∈ O, 0 ≤ μ ω) (hg : ∀ ω ∈ O, ∀ i, 0 ≤ g ω i)
    (hc : 0 ≤ c) (hJ : Joint O μ a β c u g W) :
    (∑ ω ∈ O, μ ω * debt H a u (g ω)) ≤ c := by
  induction W using Finset.strongInductionOn generalizing H μ g c with
  | _ W ih =>
    rcases H.eq_empty_or_nonempty with he|⟨E,he⟩
    · subst H
      simpa [debt,value_empty] using hJ ∅ (empty_subset _)
    have hE := (hr E he).2.1
    have hL := (hr E he).2.2
    calc
      _ ≤ ∑ ω ∈ O, ∑ v ∈ E,
          branch μ a u g E v ω * debt (cut H v) a u (raised E (g ω)) := by
        refine sum_le_sum fun ω hω => ?_
        refine (mul_le_mul_of_nonneg_left (step ha hu (hg ω hω) hr he) (hm ω hω)).trans_eq ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      _ ≤ ∑ _v ∈ E, c * β * (1+β)^r := by
        rw [sum_comm]
        exact sum_le_sum fun v hv => ih (W.erase v) (erase_ssubset (hE hv)) (rank_cut hr v)
          (branch_nn hm a u g E v) (fun ω hω => raised_nn (hg ω hω) E) (by positivity)
          (hJ.next hm ha hu hc hb hE hL hv)
      _ ≤ c := by
        rw [sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (by positivity)).trans ?_
        linarith only [mul_le_mul_of_nonneg_left hs hc]

theorem expectation (hr : ranked H W r) (ha : 0 < a) (hu : ∀ i, 1 ≤ u i)
    (hb : 0 ≤ β) (hs : (r:ℝ)*β*(1+β)^r ≤ 1)
    (hm : ∀ ω ∈ O, 0 ≤ μ ω) (h₀ : ∑ ω ∈ O, μ ω = 1)
    (hg : ∀ ω ∈ O, ∀ i, 0 ≤ g ω i) (hJ : Joint O μ a β 1 u g W) :
    value u H ≤ ∑ ω ∈ O, μ ω * value (g ω) H := by
  have h := moment hr ha.le hu hb hs hm hg zero_le_one hJ
  have hl : (∑ ω ∈ O, μ ω * (a * (value u H - value (g ω) H) + 1)) ≤ 1 :=
    (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
        (hm ω hω)).trans h
  simp_rw [mul_add,mul_one,mul_sub] at hl
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,h₀] at hl
  have he : (∑ ω ∈ O, μ ω * (a * value (g ω) H)) =
      a * ∑ ω ∈ O, μ ω * value (g ω) H := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at hl
  exact le_of_mul_le_mul_left (by linarith only [hl]) ha

end
end Flagship.Containers.Routing.Half.Walk
