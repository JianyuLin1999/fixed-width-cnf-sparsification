import SpectrumMaximum

/-!
# The least extra cost of simultaneously retaining a given number of columns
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

def ranges (r : ℕ) (T : ℝ) (A : Finset (Fin n)) : Set ℝ :=
  {d | d ∈ Set.Icc 0 1 ∧ ∃ u, Panel r T n u ∧
    ∀ i ∈ A, (∑ D ∈ column i, u D) ≤ T+d}

def tolerances (r k : ℕ) (T : ℝ) (j : ℕ) :=
  ⋃ n ∈ Set.Icc 1 k, ⋃ A ∈ {A : Finset (Fin n) | j ≤ A.card}, ranges r T A

def deficit (r k : ℕ) (T : ℝ) (j : ℕ) := sInf (tolerances r k T j)

theorem mem_tolerances :
    δ ∈ tolerances r k T j ↔ ∃ n, (1 ≤ n ∧ n ≤ k) ∧
      ∃ A : Finset (Fin n), j ≤ A.card ∧ δ ∈ ranges r T A := by
  simp only [tolerances,Set.mem_iUnion,Set.mem_Icc,Set.mem_ofPred_eq,exists_prop]

theorem ranges_compact (r : ℕ) (T : ℝ) (A : Finset (Fin n)) : IsCompact (ranges r T A) := by
  let S : Set (ℝ × (Row n → ℝ)) :=
    {p | ∀ i ∈ A, (∑ D ∈ column i, p.2 D) ≤ T+p.1}
  let B := (Set.Icc (0:ℝ) 1) ×ˢ {u | Panel r T n u}
  have he : ranges r T A = Prod.fst '' (B ∩ S) := by
    ext y
    constructor
    · rintro ⟨hy,u,hu,hx⟩
      exact ⟨(y,u),⟨⟨hy,hu⟩,hx⟩,rfl⟩
    rintro ⟨⟨z,u⟩,⟨⟨hz,hu⟩,hx⟩,rfl⟩
    exact ⟨hz,u,hu,hx⟩
  rw [he]
  refine ((isCompact_Icc.prod (panel_compact r n T)).inter_right ?_).image continuous_fst
  simp only [S,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

theorem tolerances_compact (r k : ℕ) (T : ℝ) (j : ℕ) :
    IsCompact (tolerances r k T j) :=
  (Set.finite_Icc 1 k).isCompact_biUnion fun _ _ =>
    (Set.toFinite _).isCompact_biUnion fun _ _ => ranges_compact _ _ _

theorem deficit_le (hd : δ ∈ tolerances r k T j) : deficit r k T j ≤ δ :=
  csInf_le (tolerances_compact _ _ _ _).bddBelow hd

theorem deficit_mem (hd : (tolerances r k T j).Nonempty) :
    deficit r k T j ∈ tolerances r k T j :=
  (tolerances_compact _ _ _ _).sInf_mem hd

end
end Flagship.Containers.Routing.Precision.Spectrum
