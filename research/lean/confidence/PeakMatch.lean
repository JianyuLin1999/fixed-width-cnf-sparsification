import PeakOverlap

/-!
# Matching rank-uniform lower examples in the ordinary product space
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem matching (h : Late (i+1) t ζ) (hT : ζ ≤ T) (hu : T ≤ 1) :
    ∃ (W : Finset ℕ) (H : Graph ℕ) (p q : ℝ), 0 < q ∧ 0 < p ∧ p < 1 ∧
      p/q = t ∧ ranked H W (i+1) ∧ (∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) ∧
      (T < 1 → ∀ G, Covers G H → T < ∑ F ∈ G, q^F.card) ∧
      Real.exp (-(t*T)) + (i-3*ζ)*Real.exp (-t) ≤ coin W p (okay H) := by
  obtain ⟨W,H,q,hq,hp,hr,hc,hs,he⟩ := approach h.tp (mul_pos (pow_pos h.pos 3)
    (Real.exp_pos (-t))) (h.pos.le.trans hT) hu i
  exact ⟨W,H,t*q,q,hq,mul_pos h.tp hq,hp,mul_div_cancel_right₀ t hq.ne',hr,hc,hs,
    by linarith [he.trans (h.overlap hT)]⟩

theorem sharp_second (h : Late (i+1) t ζ) :
    ∃ (W : Finset ℕ) (H : Graph ℕ) (p q : ℝ), 0 < q ∧ 0 < p ∧ p < 1 ∧
      p/q = t ∧ ranked H W (i+1) ∧ (∀ G, Covers G H → 1/2 < ∑ F ∈ G, q^F.card) ∧
      Real.exp (-(t/2)) + (i-3*ζ)*Real.exp (-t) ≤ coin W p (okay H) := by
  obtain ⟨W,H,p,q,hq,hp,hu,he,hr,_,hs,hh⟩ :=
    matching h (T:=1/2) (by linarith [h.small]) (by norm_num)
  exact ⟨W,H,p,q,hq,hp,hu,he,hr,hs (by norm_num),by simpa only [mul_one_div] using hh⟩

theorem sharp_boundary (h : Late (i+1) t ζ) :
    ∃ (W : Finset ℕ) (H : Graph ℕ) (p q : ℝ), 0 < q ∧ 0 < p ∧ p < 1 ∧
      p/q = t ∧ ranked H W (i+1) ∧ (∀ G, Covers G H → 1 ≤ ∑ F ∈ G, q^F.card) ∧
      ((i:ℝ)+1-3*ζ)*Real.exp (-t) ≤ coin W p (okay H) := by
  obtain ⟨W,H,p,q,hq,hp,hu,he,hr,hc,_,hh⟩ := matching h h.unit le_rfl
  exact ⟨W,H,p,q,hq,hp,hu,he,hr,hc,by rw [mul_one] at hh; linarith⟩

end
end Flagship.Containers.Routing.Precision
