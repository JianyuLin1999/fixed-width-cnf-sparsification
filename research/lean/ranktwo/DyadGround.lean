import ConfidenceSites
import ConfidenceSpeed

/-!
# Weighted neighbours and the blocked singleton tests
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

def adj (H : Graph V) (W : Finset V) (v : V) : Finset V :=
  W.filter fun u => ({v,u} : Finset V) ∈ H

def deg (H : Graph V) (W : Finset V) (w : V → ℝ) (v : V) :=
  ∑ u ∈ adj H W v, w u

def blocked (H : Graph V) (W X : Finset V) :=
  W.filter fun v => ¬Legal H (insert v X)

def Loopless (H : Graph V) := ∀ v, ({v} : Finset V) ∉ H

theorem adj_mem : y₀ ∈ adj H W v ↔ y₀ ∈ W ∧ ({v,y₀} : Finset V) ∈ H :=
  mem_filter

theorem adj_sub (H : Graph V) (W : Finset V) (v : V) :
    adj H W v ⊆ W := filter_subset _ _

theorem block_sub (H : Graph V) (W X : Finset V) : blocked H W X ⊆ W :=
  filter_subset _ _

theorem distinct (h : Loopless H) (hu : y₀ ∈ adj H W v) : v ≠ y₀ := by
  rintro rfl
  exact h v (by simpa using (adj_mem.mp hu).2)

theorem degree_nn (hw : ∀ v, 0 < w v) (H : Graph V) (W : Finset V) (v : V) :
    0 ≤ deg H W w v :=
  sum_nonneg fun y _ => (hw y).le

theorem block_site (hx : Legal H X) (W : Finset V) :
    singles (blocked H W X) ⊆ live H X := by
  intro F hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  have hn := (mem_filter.mp hv).2
  unfold Legal at hn
  push Not at hn
  obtain ⟨E,he,h⟩ := hn
  have ht : ({v} : Finset V) ∈ tails H X := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨E,he,?_⟩,singleton_nonempty _⟩
    have ha : (E \ X).Nonempty := sdiff_nonempty.mpr (hx E he)
    refine ha.subset_singleton_iff.mp ?_
    intro u hu
    exact mem_singleton.mpr ((mem_insert.mp (h (mem_sdiff.mp hu).1)).resolve_right
      (mem_sdiff.mp hu).2)
  exact mem_filter.mpr ⟨ht,fun S hs hS => (mem_filter.mp hs).2.subset_singleton_iff.mp hS⟩

theorem pair_of_mem (hr : ranked H W 2) (ho : Loopless H)
    (he : E ∈ H) (hv : v ∈ E) :
    ∃ u ∈ adj H W v, E = {v,u} := by
  obtain ⟨hn,hs,hc⟩ := hr E he
  have ha : #E ≠ 1 := by
    intro heq
    obtain ⟨x,rfl⟩ := card_eq_one.mp heq
    exact ho x he
  have h₀ := hn.card_pos
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (show #E = 2 by omega)
  rcases mem_insert.mp hv with rfl|h
  · exact ⟨y,adj_mem.mpr ⟨hs (by simp),he⟩,rfl⟩
  have h' := mem_singleton.mp h
  subst v
  rw [pair_comm] at he ⊢
  exact ⟨x,adj_mem.mpr ⟨hs (by simp),he⟩,rfl⟩

end
end Flagship.Containers.Routing.Precision.Dyad
