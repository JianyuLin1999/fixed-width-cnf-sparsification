import EraseCube

/-!
# Probability densities on a cube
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

def ex (W : Finset V) (p : ℝ) (f h : Finset V → ℝ) :=
  avg W p (fun X => f X * h X)

structure Density (W : Finset V) (p : ℝ) (f : Finset V → ℝ) : Prop where
  pos : 0 < p
  small : p < 1
  nn : ∀ X ⊆ W, 0 ≤ f X
  one : avg W p f = 1

theorem ex_congr (he : ∀ X ⊆ W, 0 < f X → g X = h X) (hf : Density W p f) :
    ex W p f g = ex W p f h := by
  refine avg_congr (fun X hx => ?_) p
  rcases (hf.nn X hx).eq_or_lt with he'|he'
  · rw [←he',zero_mul,zero_mul]
  rw [he X hx he']

theorem Density.le (hf : Density W p f) (hgh : ∀ X ⊆ W, 0 < f X → g X ≤ h X) :
    ex W p f g ≤ ex W p f h := by
  apply avg_le hf.pos.le hf.small.le
  intro X hx
  rcases (hf.nn X hx).eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hgh X hx he) he.le

theorem Density.const (hf : Density W p f) (x : ℝ) : ex W p f (fun _ => x) = x := by
  rw [ex,avg_mul,hf.one,one_mul]

theorem Density.lower (hf : Density W p f) (hx : ∀ X ⊆ W, 0 < f X → x ≤ h X) :
    x ≤ ex W p f h := (hf.const x) ▸ hf.le (g:=fun _ => x) hx

theorem Density.upper (hf : Density W p f) (hx : ∀ X ⊆ W, 0 < f X → g X ≤ x) :
    ex W p f g ≤ x := (hf.const x) ▸ hf.le (h:=fun _ => x) hx

theorem Density.positive (hf : Density W p f) (hg : ∀ X ⊆ W, 0 < f X → 0 < g X) :
    0 < ex W p f g := by
  obtain ⟨X,hX,hp⟩ : ∃ X, X ⊆ W ∧ 0 < f X := by
    by_contra! hx
    have := avg_mono hf.pos.le hf.small.le hx
    linarith [hf.one]
  apply sum_pos'
  · exact fun Y hy => mul_nonneg (cell_pos hf.pos hf.small W Y).le
      (by
        dsimp only
        rcases (hf.nn Y (mem_powerset.mp hy)).eq_or_lt with he|he
        · rw [←he,zero_mul]
        exact (mul_pos he (hg Y (mem_powerset.mp hy) he)).le)
  exact ⟨X,mem_powerset.mpr hX,mul_pos (cell_pos hf.pos hf.small W X)
    (mul_pos hp (hg X hX hp))⟩

end
end Flagship.Containers.Routing.Erasure
