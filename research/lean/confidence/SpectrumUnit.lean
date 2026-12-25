import SpectrumModel
import SpectrumUniform

/-!
# The one-column model and nonempty ordinary spectra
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

theorem one_price (hr : 1 ≤ r) (hT : 0 ≤ T) :
    Costly (model r 1) (fun _ => T) T := by
  intro G hg
  have he : ({univ} : Finset (Row 1)) ∈ model r 1 := by
    simp [model,hr]
  obtain ⟨F,hf,hs⟩ := hg.1 _ he
  have he' := (subset_singleton_iff.mp hs).resolve_left (hg.2 F hf).ne_empty
  have h₁ : (∏ _ ∈ F, T) ≤ Fragments.price (fun _ => T) G :=
    single_le_sum (f:=fun D => ∏ _ ∈ D, T) (fun _ _ => prod_nonneg (fun _ _ => hT)) hf
  simpa [he'] using h₁

theorem feasible_one (hr : 1 ≤ r) (hT : 0 ≤ T) : Feasible r T 1 := by
  refine ⟨fun _ => T,fun _ => hT,?_,?_,one_price hr hT⟩
  · intro i
    have he : column i = {univ} := by
      ext D
      simp only [column,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hi
        exact eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi
      rintro rfl; exact mem_univ _
    simp [he]
  exact fun i j hij => (hij (Subsingleton.elim i j)).elim

theorem available (hr : 1 ≤ r) (hT : 0 < T) (ht : 0 < t) (strict : Bool) :
    (outcomes r T t strict).Nonempty := by
  exact ⟨_,inflate_uniform (model_rank r 1) ht hT hT (one_price hr hT.le)
    (lt_add_one _) strict⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
