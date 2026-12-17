import PointAlert

/-!
# Symmetry of clone rows and a product law on the nonempty rows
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

theorem collapse_law (W : Finset V) (m : ℕ) (a : ℝ) (f : Finset V → ℝ) :
    law (W ×ˢ (univ : Finset (Fin m))) a (fun X => f (downstairs X)) =
    law W (m*a) f := by
  unfold law op
  rw [collapse,odds_one,card_product,card_univ,Fintype.card_fin,
    Real.exp_nat_mul,←pow_mul,Nat.mul_comm]
  rw [odds,Real.exp_nat_mul]

theorem law_relabel (e : Equiv.Perm V) (h : ∀ v, e v ∈ W ↔ v ∈ W)
    (a : ℝ) (f : Finset V → ℝ) :
    law W a (fun Y => f (Y.image e)) = law W a f := by
  unfold law op
  congr 1
  refine sum_bij' (fun X _ => X.image e) (fun Y _ => Y.image e.symm) ?_ ?_ ?_ ?_ ?_
  · intro X hx
    exact mem_powerset.mpr (image_subset_iff.mpr fun v hv => (h v).mpr (mem_powerset.mp hx hv))
  · intro Y hy
    refine mem_powerset.mpr (image_subset_iff.mpr fun v hv => (h (e.symm v)).mp ?_)
    rw [Equiv.apply_symm_apply]
    exact mem_powerset.mp hy hv
  · intro X _
    simp [image_image,Function.comp_def]
  · intro Y _
    simp [image_image,Function.comp_def]
  · intro X _
    rw [card_image_of_injective _ e.injective]

variable [NeZero m]

def rotate (d : V → Fin m) : Equiv.Perm (V × Fin m) where
  toFun v := (v.1, v.2 + d v.1)
  invFun v := (v.1, v.2 - d v.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem rotate_law (d : V → Fin m) (W : Finset V) (a : ℝ)
    (f : Finset (V × Fin m) → ℝ) :
    law (W ×ˢ univ) a (fun Y => f (Y.image (rotate d))) =
    law (W ×ˢ univ) a f :=
  law_relabel (rotate d) (fun v => by simp [rotate]) a f

theorem first_in_row (L : Finset (V × Fin m)) :
    ∃ t : V → Fin m, copy (downstairs L) t ⊆ L := by
  have hex (v : V) : ∃ i : Fin m, v ∈ downstairs L → (v,i) ∈ L := by
    by_cases hv : v ∈ downstairs L
    · obtain ⟨⟨w,i⟩,hi,rfl⟩ := mem_image.mp hv
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => (hv h).elim⟩
  choose t ht using hex
  exact ⟨t,image_subset_iff.mpr ht⟩



end
end Flagship.Containers.Routing
