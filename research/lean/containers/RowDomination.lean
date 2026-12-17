import SampleRotation

/-!
# Choosing one representative in every occupied row is dominated by the product sample
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

variable [NeZero m] [Fintype V]

theorem rotate_resp {f : Finset (V × Fin m) → ℝ} (hf : Monotone f)
    (L : Finset (V × Fin m)) :
    (∑ t : V → Fin m, f (copy (downstairs L) t)) ≤
    ∑ d : V → Fin m, f (L.image (rotate d)) := by
  obtain ⟨t,ht⟩ := first_in_row L
  rw [←Equiv.sum_comp (Equiv.addLeft t) (fun t => f (copy (downstairs L) t))]
  refine sum_le_sum fun d _ => hf ?_
  exact image_subset_iff.mpr fun v hv => mem_image.mpr
    ⟨(v,t v),ht (in_copy.mpr ⟨hv,rfl⟩),rfl⟩

theorem one_per_row (ha : 0 ≤ a) {f : Finset (V × Fin m) → ℝ} (hf : Monotone f)
    (W : Finset V) :
    (∑ t : V → Fin m, law W (m*a) (fun X => f (copy X t))) ≤
    ∑ _t : V → Fin m, law (W ×ˢ univ) a f := by
  have h₁ : law (W ×ˢ (univ : Finset (Fin m))) a (fun L => ∑ t : V → Fin m, f (copy (downstairs L) t)) =
      ∑ t : V → Fin m, law W (m*a) (fun X => f (copy X t)) := by
    rw [collapse_law _ _ _ (fun X => ∑ t : V → Fin m, f (copy X t))]
    exact law_sum univ (fun t X => f (copy X t)) _ _
  have h₂ : law (W ×ˢ univ) a (fun L => ∑ d : V → Fin m, f (L.image (rotate d))) =
      ∑ _t : V → Fin m, law (W ×ˢ univ) a f := by
    rw [law_sum univ (fun d L => f (L.image (rotate d)))]
    exact sum_congr rfl fun d _ => rotate_law d _ _ _
  rw [←h₁,←h₂]
  exact law_mono ha fun L _ => rotate_resp hf L



end
end Flagship.Containers.Routing
