import DensityRate

/-! The usual real infimum of nonnegative feasible densities.
Calabro's external upper bound is a premise of the matching-rate implication.
No external mathematical theorem is postulated as an axiom. -/
namespace ExactWidth.Optimum
open Phase3.DensityRate

def feasible (k : ℕ) (ε : ℝ) : Set ℝ := {C | 0≤C ∧ SparsifiesAt k C ε}
noncomputable def density (k : ℕ) (ε : ℝ) : ℝ := sInf (feasible k ε)
noncomputable def profile (k : ℕ) (ε : ℝ) : ℝ := (Real.log (1/ε)/ε)^(k-1)

/-- For an ordinary real-valued infimum, a nonempty feasible set is required.
Every admissible lower estimate transfers without any uniformity loss. -/
theorem lower {k : ℕ} {ε L : ℝ} (non : (feasible k ε).Nonempty)
    (lo : ∀ C, 0≤C → SparsifiesAt k C ε → L≤C) : L≤density k ε := by
  apply le_csInf non
  exact fun C hC => lo C hC.1 hC.2

theorem upper {k : ℕ} {ε C : ℝ} (nn : 0≤C) (hyp : SparsifiesAt k C ε) :
    density k ε≤C := by
  apply csInf_le (s:=feasible k ε) ⟨0,fun _ hm => hm.1⟩
  exact ⟨nn,hyp⟩

/-- The upper premise concerns one natural occurrence budget for every
signed literal in each output. The already formalized counting argument
discards pieces containing an empty clause and supplies density at most 2D. -/
theorem interval_of_occurrence {k : ℕ} {ε L U : ℝ} {D : ℕ}
    (lo : ∀ C, 0≤C → SparsifiesAt k C ε → L≤C)
    (occ : OccurrenceSparsifiesAt k D ε) (cost : (D:ℝ)≤U) :
    L≤density k ε ∧ density k ε≤2*U := by
  have actual := density_of_occurrences occ
  have nn : 0≤2*(D:ℝ) := by positivity
  have non : (feasible k ε).Nonempty := ⟨_,nn,actual⟩
  exact ⟨lower non lo, (upper nn actual).trans (by linarith)⟩

/-- The two-sided fixed-width asymptotic for the infimum, conditional on the
external published upper estimate on maximum occurrences in its exact model. -/
theorem tight_of_occurrence {k : ℕ} {a b τ σ : ℝ}
    (ap : 0<a) (bp : 0<b) (tp : 0<τ) (sp : 0<σ)
    (lo : ∀ ε C : ℝ, 0<ε → ε≤τ → 0≤C → SparsifiesAt k C ε → a*profile k ε≤C)
    (published : ∀ ε : ℝ, 0<ε → ε≤σ → ∃ D : ℕ,
      OccurrenceSparsifiesAt k D ε ∧ (D:ℝ)≤b*profile k ε) :
    ∃ l r δ : ℝ, 0<l ∧ 0<r ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      l*profile k ε≤density k ε ∧ density k ε≤r*profile k ε := by
  refine ⟨a,2*b,min τ σ,ap,by positivity,lt_min tp sp,?_⟩
  intro ε ep eδ
  obtain ⟨D,occ,cap⟩ := published ε ep (eδ.trans (min_le_right ..))
  have both := interval_of_occurrence (fun C => lo ε C ep (eδ.trans (min_le_left ..))) occ cap
  simpa only [mul_assoc] using both
/-- Conversion to the manuscript's base-two logarithm involves just a
positive width-dependent constant, with an exact identity. -/
theorem profile_base_two (k : ℕ) (ε : ℝ) :
    profile k ε=(Real.log 2)^(k-1)*(Real.logb 2 (1/ε)/ε)^(k-1) := by
  rw [←mul_pow]
  unfold profile Real.logb
  congr 1
  have nz : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp

end ExactWidth.Optimum
