import SpectrumFiber

/-!
# Profiles of n candidate covers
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

abbrev Row (n : ℕ) := Finset (Fin n)

def column (i : Fin n) : Finset (Row n) := univ.filter (i ∈ ·)

def model (r n : ℕ) : Graph (Row n) :=
  univ.filter fun E => E.Nonempty ∧ E.card ≤ r ∧ ∀ i : Fin n, ∃ D ∈ E, i ∈ D

def pattern (f : Fin n → Finset V) (v : V) : Row n := univ.filter (v ∈ f ·)

def active (f : Fin n → Finset V) : Finset V := univ.biUnion f

def table (f : Fin n → Finset V) (w : V → ℝ) := masses (active f) w (pattern f)

theorem model_rank (r n : ℕ) : ranked (model r n) univ r := by
  intro E he
  exact ⟨(mem_filter.mp he).2.1,subset_univ _,(mem_filter.mp he).2.2.1⟩

theorem column_hits (r : ℕ) (i : Fin n) :
    Hits (singles (column i)) (model r n) := by
  constructor
  · intro E he
    obtain ⟨D,hd,hi⟩ := (mem_filter.mp he).2.2.2 i
    exact ⟨{D},mem_image_of_mem _ (show D ∈ column i by simpa [column] using hi),
      singleton_subset_iff.mpr hd⟩
  intro F hf
  obtain ⟨D,_,rfl⟩ := mem_image.mp hf
  exact singleton_nonempty D

theorem active_in (f : Fin n → Finset V) (i : Fin n) : f i ⊆ active f :=
  fun _ hv => mem_biUnion.mpr ⟨i,mem_univ _,hv⟩

theorem mass_sum (f : Fin n → Finset V) (w : V → ℝ) (S : Finset (Row n)) :
    (∑ D ∈ S, table f w D) = ∑ v ∈ active f with pattern f v ∈ S, w v := by
  simp only [table,masses,sum_filter]
  rw [sum_comm]
  simp

theorem column_sum (f : Fin n → Finset V) (w : V → ℝ) (i : Fin n) :
    (∑ D ∈ column i, table f w D) = ∑ v ∈ f i, w v := by
  rw [mass_sum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp [column,pattern,active_in f i]

theorem gap_sum (f : Fin n → Finset V) (w : V → ℝ) (i j : Fin n) :
    (∑ D ∈ column i \ column j, table f w D) = ∑ v ∈ f i \ f j, w v := by
  rw [mass_sum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp [column,pattern,and_iff_right_iff_imp]
  exact fun h _ => active_in f i h

end
end Flagship.Containers.Routing.Precision.Spectrum
