import SpectrumTeeth

/-!
# More than r minimum pure covers before price two in every rank at least three
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def leaf (i : Fin (r+1)) : Finset (Bool × Fin r) :=
  Fin.cases (univ.image (Prod.mk false)) (fun j => {(false,j),(true,j)}) i

theorem leaf_mark (j : Fin r) (i : Fin (r+1)) :
    (true,j) ∈ leaf i ↔ i = j.succ := by
  induction i using Fin.cases with
  | zero => simp [leaf,Ne.symm (Fin.succ_ne_zero j)]
  | succ i => simp [leaf,eq_comm]

theorem leaf_inj (r : ℕ) : Injective (@leaf r) := by
  intro i k he
  induction k using Fin.cases with
  | zero =>
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      have h := (leaf_mark j _).mpr rfl
      rw [he,leaf_mark] at h
      exact h.symm
  | succ j =>
    rw [←leaf_mark,he,leaf_mark]

theorem leaf_pure (he : (r:ℝ)*q = q+1) (i : Fin (r+1)) :
    Pure (teeth r) univ (tariff q) (q+1) (leaf i) := by
  refine ⟨subset_univ _,?_,touches.mpr ?_⟩
  · induction i using Fin.cases with
    | zero =>
      simp only [leaf,Fin.cases_zero]
      rw [sum_image (show Injective (Prod.mk (α:=Bool) (β:=Fin r) false) from
        fun _ _ h => by simpa using h).injOn]
      simpa [tariff] using he
    | succ i => simp [leaf,tariff]
  intro E hE
  obtain ⟨j,_,rfl⟩ := mem_image.mp hE
  induction i using Fin.cases with
  | zero => exact ⟨(false,j),mem_insert_self _ _,by simp [leaf]⟩
  | succ i =>
    by_cases h : i = j
    · exact ⟨(false,j),mem_insert_self _ _,by simp [leaf,h]⟩
    exact ⟨(true,i),(in_tooth _ _ _).mpr (.inr ⟨rfl,h⟩),(leaf_mark i _).mpr rfl⟩

theorem extra (hm : 1 ≤ m) :
    m+2 ≤ index (m+1) (1+1/(m:ℝ)) := by
  rw [add_comm (1:ℝ)]
  have hq : 0 < 1/(m:ℝ) := by positivity
  have hu : 1/(m:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hm
  exact contains (tariff_pos hq) (teeth_rank _) (teeth_price hq hu (leaf_total hm))
    (leaf_inj _) (leaf_pure (leaf_total hm))

end
end Flagship.Containers.Routing.Precision.Spectrum
