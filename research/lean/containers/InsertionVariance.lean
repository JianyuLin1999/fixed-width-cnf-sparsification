import OverlapRows

/-!
# A dimension-free local bound above the two-part threshold
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable [Fintype V] [DecidableEq V] {G : Graph V} {A F E E' D : Finset V}


theorem Good.second (h : Good G r p a) (hu : 0 < u) (hg : 0 < gap r a)
    (hc : 2*d*u ≤ gap r a ^ 2)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → u^b * load G p B b ≤ 1) (A : Finset V) :
    u^d * avg (mu p G) (fun Y => count G A d Y ^ 2) ≤ load G p A d * gap r a ^ 2 := by
  have he (Y) : count G A d Y ^ 2 =
      ∑ E ∈ link G A d, ∑ E' ∈ link G A d, mark (Opens G A E Y) * mark (Opens G A E' Y) := by
    simp only [count,sq,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [he]
  rw [avg_sum _ _ (fun E Y =>
    ∑ E' ∈ link G A d, mark (Opens G A E Y) * mark (Opens G A E' Y)),mul_sum]
  calc
    _ ≤ ∑ _E ∈ link G A d, p^d * gap r a ^ 2 := by
      refine sum_le_sum fun E he' => ?_
      rw [avg_sum _ _ (fun E' Y => mark (Opens G A E Y) * mark (Opens G A E' Y))]
      exact h.row hu hg hc ih he'
    _ = _ := by simp [load]; ring

theorem Good.step (h : Good G r p a) (hu : 0 < u) (hg : 0 < gap r a)
    (hc : 2*d*u ≤ gap r a ^ 2)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → u^b * load G p B b ≤ 1)
    (ha : A.Nonempty) (hd : 0 < d) :
    u^d * load G p A d ≤ deficit G (mu p G) A := by
  let W := count G A d
  let t := gap r a
  have ht : 0 < t := hg
  have hm (Y : Finset V) :
      (2*t*u^d)*W Y ≤ (u^d)^2*(W Y)^2 + t^2*mark (¬ Legal G (Y ∪ A)) := by
    by_cases hl : Legal G (Y ∪ A)
    · have hzero : W Y = 0 := sum_eq_zero fun E he =>
        mark_false (fun hw => hw.forces (mem_link.mp he).1 hl)
      rw [hzero,mark_false (not_not.mpr hl)]
      simp
    rw [mark_true hl]
    linarith only [sq_nonneg (u^d*W Y-t)]
  have hh := avg_mono (pos h.pp h.ps h.no_empty) hm
  rw [avg_scale,avg_add,avg_scale,avg_scale] at hh
  change 2*t*u^d * avg (mu p G) W ≤
    (u^d)^2*avg (mu p G) (fun Y => W Y ^ 2) + t^2*deficit G (mu p G) A at hh
  have h₁ : t*load G p A d ≤ avg (mu p G) W := h.first ha hd
  have h₂ : u^d*avg (mu p G) (fun Y => W Y ^ 2) ≤ load G p A d*t^2 :=
    h.second hu hg hc ih A
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*t*u^d),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ u^d)]

end
end Flagship.Containers.Test
