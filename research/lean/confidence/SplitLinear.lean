import SplitBoundary

/-!
# A linear envelope throughout every unit interval
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem Family.linear (h : Family W w f T) (J : Finset I) (h₀ : 0 ≤ t) (ht : t < 1)
    (hu : left W w f T J ≤ m+t) : (J.card:ℝ) ≤ (2:ℝ)^m * line t := by
  induction J using Finset.strongInductionOn generalizing t m with
  | _ J ih =>
    by_cases hn : 1 < J.card
    case neg =>
      have hh : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hn
      exact hh.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (line_one h₀))
    have prior (u : ℝ) (ha : 0 ≤ u) (hb : u < 1) : Prior W w f T J u (line u) :=
      fun R hr _ _ hl => ih R hr ha hb hl
    obtain ⟨P,Q,p,hy⟩ := h.oriented hn
    by_cases he : J ⊆ P ∪ Q
    · exact h.whole p (Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he)
        (prior t h₀ ht) ht hu
    obtain ⟨i,hi,hx⟩ := not_subset.mp he
    obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hx)
    by_cases hs : t+1 < extra W w f J P
    · exact (h.across p hi hip hiq prior hy hu h₀ ht hs).1
    let x := extra W w f J P
    have hx₁ : 1 ≤ x := h.gain p.first
    have ha : 0 ≤ t+1-x := sub_nonneg.mpr (le_of_not_gt hs)
    have hb : t+1-x < 1 := by linarith
    have h₁ := h.advance p hi hip hiq (prior _ ha hb) hb (zero_le_one.trans (line_one ha)) hy
      (m:=m) (k:=0) (by norm_num; dsimp [x] at *; linarith)
    rw [pow_zero,div_one] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (same_interval hx₁ h₀ ht.le) (by positivity))

theorem Family.prior (h : Family W w f T) (J : Finset I) (u : ℝ)
    (ha : 0 ≤ u) (hb : u < 1) : Prior W w f T J u (line u) :=
  fun R _ _ _ hl => h.linear R ha hb hl

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
