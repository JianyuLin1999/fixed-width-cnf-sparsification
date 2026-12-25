import SpectrumMenu

/-!
# Existence of a maximizing finite table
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

theorem panel_compact (r n : ℕ) (T : ℝ) :
    IsCompact {u | Panel r T n u} := by
  let S : Set (Row n → ℝ) := Set.Icc (fun _ => 0) (fun _ => T+1)
  let A : Set (Row n → ℝ) :=
    {u | ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ D ∈ column i \ column j, u D}
  let B : Set (Row n → ℝ) := {u | Costly (model r n) u T}
  have he : {u | Panel r T n u} = S ∩ (A ∩ B) := by
    ext u
    exact ⟨fun h => ⟨⟨fun D => (h.1 D).1,fun D => (h.1 D).2⟩,h.2⟩,
      fun h => ⟨fun D => ⟨h.1.1 D,h.1.2 D⟩,h.2⟩⟩
  rw [he]
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
  · simp only [A,Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ?_
    fun_prop
  simp only [B,Costly,Set.ofPred_forall]
  refine isClosed_iInter fun G => isClosed_iInter fun _ =>
    isClosed_le continuous_const ?_
  unfold Fragments.price
  fun_prop

theorem values_compact (r k : ℕ) (T t : ℝ) : IsCompact (values r k T t) := by
  have he : values r k T t =
      ⋃ n ∈ Set.Icc 1 k, score T t '' {u | Panel r T n u} := by
    ext s
    simp only [values,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_Icc,Set.mem_image]
    constructor
    · rintro ⟨n,hn,hk,hu⟩
      exact ⟨n,⟨hn,hk⟩,hu⟩
    rintro ⟨n,⟨hn,hk⟩,hu⟩
    exact ⟨n,hn,hk,hu⟩
  rw [he]
  refine (Set.finite_Icc _ _).isCompact_biUnion (fun n _ =>
    (panel_compact _ _ _).image ?_)
  unfold score
  fun_prop

theorem maximize (hr : 1 ≤ r) (hT : 0 ≤ T) (hk : 1 ≤ k) (t : ℝ) :
    ∃ n, 1 ≤ n ∧ n ≤ k ∧ ∃ u, Panel r T n u ∧ score T t u = envelope r k T t :=
  (values_compact r k T t).sSup_mem ⟨_,1,le_rfl,hk,_,Panel.base hr hT,rfl⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
