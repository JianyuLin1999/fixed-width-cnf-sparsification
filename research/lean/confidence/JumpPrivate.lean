import JumpStep

/-!
# Private and shared vertices of the columns at a distinguished index
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def own (L : Finset I) (C : I → Finset V) (i : I) :=
  C i \ (L.erase i).biUnion C

def jointly (L : Finset I) (C : I → Finset V) (h i : I) :=
  (C i \ C h) \ own L C i

variable {C : I → Finset V} {o : I}

theorem own_only (hv : v₀ ∈ own L C i₀) (hj : j₀ ∈ L) (hn : j₀ ≠ i₀) : v₀ ∉ C j₀ :=
  fun h => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨j₀,mem_erase.mpr ⟨hn,hj⟩,h⟩)

theorem part (ho : o ∈ L) (hi : i₀ ∈ L.erase o) :
    own L C i₀ ∪ jointly L C o i₀ = C i₀ \ C o := by
  have h : own L C i₀ ⊆ C i₀ \ C o := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,own_only hv ho (mem_erase.mp hi).1.symm⟩
  unfold jointly
  exact union_sdiff_of_subset h

theorem joint_old (hi : i₀ ∈ L) (hv : v₀ ∈ jointly L C o i₀) :
    ∃ j ∈ (L.erase o).erase i₀, v₀ ∈ jointly L C o j := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h₁
  have hn : v₀ ∈ (L.erase i₀).biUnion C :=
    Classical.byContradiction fun h => h₂ (mem_sdiff.mpr ⟨ha,h⟩)
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hn
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  refine ⟨j,mem_erase.mpr ⟨hne,mem_erase.mpr ⟨fun h => hb (h ▸ hj'),hj⟩⟩,
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj',hb⟩,?_⟩⟩
  intro hh
  exact own_only hh hi hne.symm ha

theorem sites (L : Finset I) (C : I → Finset V) (o : I) :
    SeparatedSites (L.erase o) (own L C) (jointly L C o) := by
  constructor
  · intro i hi v hv h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    by_cases h : i = j
    · exact (mem_sdiff.mp hv).2 (h.symm ▸ hj)
    exact own_only hj (mem_of_mem_erase hi) h (mem_sdiff.mp (mem_sdiff.mp hv).1).1
  intro i _ j hj h v hv hv'
  exact own_only hv (mem_of_mem_erase hj) h.symm (mem_sdiff.mp hv').1

theorem joint_mass (w : V → ℝ) (ho : o ∈ L) (hi : i₀ ∈ L.erase o) :
    mass w (jointly L C o i₀) = mass w (C i₀) - mass w (C i₀ ∩ C o) -
      mass w (own L C i₀) := by
  have hh := mass_split (C i₀ \ C o) (own L C i₀) w
  have hs : own L C i₀ ⊆ C i₀ \ C o := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,own_only hv ho (mem_erase.mp hi).1.symm⟩
  rw [inter_eq_right.mpr hs] at hh
  unfold jointly
  linarith [mass_split (C i₀) (C o) w]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
