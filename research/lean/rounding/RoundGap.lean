import RoundComplete

/-!
# The gap approaches the rank at every fixed probability
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem large (hr : 0 < r) (ht : 0 < t) (hc : c < r) (a : ℝ) :
    ∃ n : ℕ, r ≤ n ∧ a < n*t/r ∧ c*(n*t/r) + (r-1:ℕ) < n*t := by
  let z := max a (((r-1:ℕ):ℝ)/(r-c))
  have hrc := sub_pos.mpr hc
  obtain ⟨n,h⟩ := exists_nat_gt (max (r:ℝ) (z*r/t))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  have h₃ := (lt_div_iff₀ (show 0 < (r:ℝ) by positivity)).mpr ((div_lt_iff₀ ht).mp h₂)
  obtain ⟨ha,h₄⟩ := max_lt_iff.mp h₃
  refine ⟨n,by exact_mod_cast h₁.le,ha,?_⟩
  have he := (div_lt_iff₀ hrc).mp h₄
  rw [mul_sub,div_mul_cancel₀ _ (by positivity)] at he
  linarith

/-- The fractional solution uses only singletons. The integral solution
may use arbitrary nonempty subsets of targets. -/
theorem gap (hr : 0 < r) (ht : 0 < t) (hp : t ≤ 1) (hc : c < r) (a : ℝ) :
    ∃ n : ℕ, r ≤ n ∧
      (∀ E ∈ powersetCard r (univ : Finset (Fin n)),
        1 ≤ full (pins univ) (fun _ => (1:ℝ)/r) E) ∧
      a < fractional (pins (univ : Finset (Fin n))) (fun _ => (1:ℝ)/r) (fun _ => t) ∧
      ∀ G, Covers G (powersetCard r (univ : Finset (Fin n))) →
        c * fractional (pins (univ : Finset (Fin n))) (fun _ => (1:ℝ)/r) (fun _ => t)
          < price (fun _ => t) G := by
  obtain ⟨n,hn,ha,hc'⟩ := large hr ht hc a
  refine ⟨n,hn,fun _ he => pin_cover hr he,?_,?_⟩
  · simpa only [pin_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ha
  intro G hg
  have h := lower (p:=fun _ => t) (fun _ => ⟨ht.le,hp⟩) hg
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [pin_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

end
end Flagship.Containers.Routing.Rounding
