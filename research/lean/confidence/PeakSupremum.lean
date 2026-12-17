import PeakPolynomial

/-!
# The exact supremum, including the cost-one endpoint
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

def outcomes (r : ℕ) (T t : ℝ) (strict : Bool) : Set ℝ :=
  {z | ∃ (W : Finset ℕ) (H : Graph ℕ) (p q : ℝ), 0 < q ∧ 0 ≤ p ∧ p ≤ 1 ∧
    p/q = t ∧ ranked H W r ∧ (∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) ∧
    (strict = true → ∀ G, Covers G H → T < ∑ F ∈ G, q^F.card) ∧ z = coin W p (okay H)}

def worst (r : ℕ) (T t : ℝ) (strict : Bool) := sSup (outcomes r T t strict)

theorem Late.full (h : Late (i+1) t ζ) :
    (((i+1:ℕ):ℝ)*(1+8*ζ^2))*Real.exp (-t) ≤
      Real.exp (-(t*1)) + (i+10*ζ)*Real.exp (-t) := by
  rw [mul_one]
  have hh := mul_le_mul_of_nonneg_right h.rank h.pos.le
  have hn := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-t)).le
  push_cast at *
  linarith [mul_pos h.pos (Real.exp_pos (-t))]

theorem bracket (h : Late (i+1) t ζ) (hT : ζ ≤ T) (hu : T ≤ 1-2*ζ^2 ∨ T = 1)
    {strict : Bool} (hs : strict = true → T < 1) :
    Real.exp (-(t*T))+(i-3*ζ)*Real.exp (-t) ≤ worst (i+1) T t strict ∧
    worst (i+1) T t strict ≤ Real.exp (-(t*T))+(i+10*ζ)*Real.exp (-t) := by
  have hl : T ≤ 1 := by rcases hu with hu|hu <;> linarith [sq_nonneg ζ]
  obtain ⟨W,H,p,q,hq,hp,hp',he,hr,hc,hc',hv⟩ := matching h hT hl
  have hm : coin W p (okay H) ∈ outcomes (i+1) T t strict :=
    ⟨W,H,p,q,hq,hp.le,hp'.le,he,hr,hc,fun hh => hc' (hs hh),rfl⟩
  have hb (z) (hz : z ∈ outcomes (i+1) T t strict) :
      z ≤ Real.exp (-(t*T))+(i+10*ζ)*Real.exp (-t) := by
    obtain ⟨V,K,u,b,hb,hu',hp,he',hr',hc'',_,rfl⟩ := hz
    rw [←he'] at h ⊢
    rcases hu with hu|rfl
    · exact second_bernoulli h hr' hb hu' hp hc'' hT hu
    exact (boundary_bernoulli h hr' hb hu' hp hc'').trans h.full
  exact ⟨hv.trans (le_csSup ⟨_,fun _ hz => hb _ hz⟩ hm),csSup_le ⟨_,hm⟩ hb⟩

end
end Flagship.Containers.Routing.Precision
