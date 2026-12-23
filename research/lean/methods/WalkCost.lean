import WalkMany

/-!
# An upper bound on the expected sampled price
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates
variable {j : ℕ}

theorem sampled_cost (m j : ℕ) (hn : k < n) (hy : 0 ≤ y)
    (Z : Finset (Site n k × Fin m)) :
    value (quote y Z) (family n k) ≤
      y * (j + ((k:ℝ)+1)*m * ∏ i : Fin n, bad j i (counts Z)) := by
  have hw : ∀ v, 0 ≤ quote y Z v := fun _ => by unfold quote;positivity
  by_cases h : ∃ i : Fin n, candidate j i (counts Z)
  · obtain ⟨i,hi⟩ := h
    have hj : ∀ u : Fin k, ∃ v ∈ block i u, quote y Z v = 0 := by
      intro u
      obtain ⟨v,hv,hs⟩ := hi.2 u
      exact ⟨v,hv,by rw [quote,show (fibre Z v).card = 0 from hs,Nat.cast_zero,mul_zero]⟩
    rw [prod_eq_zero (mem_univ i) (by rw [bad,if_pos hi]),mul_zero,add_zero]
    exact (reduced hn hw hj).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.1) hy)
  have hh : (∏ i : Fin n, bad j i (counts Z)) = 1 :=
    prod_eq_one fun i _ => if_neg (fun hi => h ⟨i,hi⟩)
  have hl : ∀ v, quote y Z v ≤ y*m := by
    intro v
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_univ (fibre Z v)).trans (Fintype.card_fin _).le)) hy
  rw [hh,mul_one]
  exact (fallback hn hw hl).trans (by linarith [mul_nonneg hy (Nat.cast_nonneg (α:=ℝ) j)])

theorem expected (hm : 0 < m) (hn : k < n) (j : ℕ) (hy : 0 ≤ y) :
    mean m (family n k) y ≤ y * (j + ((k:ℝ)+1)*m * (1 - success m n k j)^n) := by
  have hr := rank hn le_rfl
  unfold mean
  simp_rw [compression hr hm hy]
  have h := law_mono (W := (univ : Finset (Site n k × Fin m)))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (fun Z _ => sampled_cost m j hn hy Z)
  rw [law_scale,law_plus,law_const] at h
  rw [←no_center m n k j]
  exact h

end Gates

end
end Flagship.Containers.Routing.Half.Walk
