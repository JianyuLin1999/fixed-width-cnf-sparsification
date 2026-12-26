import EraseLinear

/-!
# Relative entropy, support and strictness
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def ent (W : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  ex W p f (fun X => log (f X))

def Supports (W : Finset V) (g f : Finset V → ℝ) :=
  ∀ X ⊆ W, 0 < f X → 0 < g X

theorem avg_strict (hp : 0 < p) (hp' : p < 1) (hfg : ∀ Y ⊆ W, f Y ≤ g Y)
    (hx : X ⊆ W) (ht : f X < g X) : avg W p f < avg W p g :=
  sum_lt_sum (fun Y hy => mul_le_mul_of_nonneg_left (hfg Y (mem_powerset.mp hy))
    (cell_pos hp hp' _ _).le) ⟨X,mem_powerset.mpr hx,
      mul_lt_mul_of_pos_left ht (cell_pos hp hp' _ _)⟩

theorem log_tangent_strict (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (hne : x ≠ y) :
    x * (log y-log x) < y-x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [zero_mul,sub_zero]
    exact hy.lt_of_ne hne
  have hg := hs h
  have hh := log_lt_sub_one_of_pos (div_pos hg h) (fun he =>
    hne ((div_eq_one_iff_eq h.ne').mp he).symm)
  rw [log_div hg.ne' h.ne'] at hh
  rw [←lt_div_iff₀' h,sub_div,div_self h.ne']
  exact hh

theorem gibbs_point (hf : Density W p f) (hg : Density W p g) (hs : Supports W g f)
    (X : Finset V) (hx : X ⊆ W) :
    f X * (log (g X)-log (f X)) ≤ g X-f X := by
  by_cases he : f X = g X
  · simp [he]
  exact (log_tangent_strict (hf.nn X hx) (hg.nn X hx) (hs _ hx) he).le

theorem gibbs (hf : Density W p f) (hg : Density W p g) (hs : Supports W g f) :
    ex W p f (fun X => log (g X)) ≤ ent W p f := by
  have hh := avg_le hf.pos.le hf.small.le (gibbs_point hf hg hs)
  rw [avg_minus,hg.one,hf.one,sub_self] at hh
  exact sub_nonpos.mp ((ex_minus _ _ _ _ _).symm.le.trans hh)

theorem gibbs_eq (hf : Density W p f) (hg : Density W p g) (hs : Supports W g f)
    (he : ent W p f ≤ ex W p f (fun X => log (g X))) :
    ∀ X ⊆ W, f X = g X := by
  intro X hx
  by_contra hn
  have hh := avg_strict hf.pos hf.small (gibbs_point hf hg hs) hx
    (log_tangent_strict (hf.nn X hx) (hg.nn X hx) (hs _ hx) hn)
  rw [avg_minus,hg.one,hf.one,sub_self] at hh
  exact (not_lt_of_ge he) (sub_neg.mp ((ex_minus _ _ _ _ _).symm.le.trans_lt hh))

theorem ent_nn (hf : Density W p f) : 0 ≤ ent W p f := by
  have hg : Density W p (fun _ => 1) :=
    ⟨hf.pos,hf.small,fun _ _ => zero_le_one,avg_const _ _ _⟩
  simpa only [log_one,hf.const] using gibbs hf hg (fun _ _ _ => one_pos)

end
end Flagship.Containers.Routing.Erasure
