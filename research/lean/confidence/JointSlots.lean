import JointCube
import JointAtom

/-!
# Paying for the fixed coordinates of a binary word
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

variable {D₀ : V → Finset V} {g l : I → Finset V}


def slots (w : V → ℝ) (E : Finset V) (D : V → Finset V)
    (R : Finset V) : Finset (Finset V) :=
  (E.image D).filter fun B => 1 ≤ mass w ((E \ R).filter fun x => D x = B)

theorem slots_price (hw : ∀ v, 0 < w v) :
    ((slots w E D₀ A).card:ℝ) ≤ mass w (E \ A) := by
  let S := slots w E D₀ A
  let t := fun B => (E \ A).filter fun x => D₀ x = B
  have hd : (S : Set (Finset V)).PairwiseDisjoint t := by
    intro B _ B' _ hne
    exact disjoint_left.mpr fun _ hx hy =>
      hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp [S]
    _ ≤ ∑ B ∈ S, mass w (t B) := sum_le_sum fun _ hb => (mem_filter.mp hb).2
    _ = mass w (S.biUnion t) := by unfold mass; rw [sum_biUnion hd]
    _ ≤ _ := vol_mono hw (biUnion_subset.mpr fun _ _ => filter_subset _ _)

/-- A pair must disagree on a coordinate fixed by both words. -/
theorem joint_slots (hw : ∀ v, 0 < w v) (b : I → ℕ)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∃ B ∈ slots w E D₀ (g i), B ∈ slots w E D₀ (g j) ∧ ¬(B ⊆ l i ↔ B ⊆ l j))
    (hb : ∀ i ∈ J, (b i:ℝ) + mass w (E \ g i) < m + 1) :
    ∑ i ∈ J, 2^(b i) ≤ (2:ℕ)^m := by
  let S := fun i => slots w E D₀ (g i)
  let O := fun i => (S i).filter fun B => B ⊆ l i
  let Z := fun i => S i \ O i
  have ho (i) : O i ⊆ S i := filter_subset _ _
  have hm (i) : S i ⊆ E.image D₀ := filter_subset _ _
  refine joint_cube_budget (Z:=Z) (O:=O)
    (fun i _ => sdiff_subset.trans (hm i)) (fun i _ => (ho i).trans (hm i))
    (fun i _ => disjoint_sdiff_self_left) ?_ ?_
  · intro i hi j hj hne
    obtain ⟨B,h₁,h₂,hn⟩ := hs i hi j hj hne
    by_cases hx : B ⊆ l i
    · exact Or.inr ⟨B,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₂,fun hh =>
        hn (iff_of_true hx (mem_filter.mp hh).2)⟩,mem_filter.mpr ⟨h₁,hx⟩⟩⟩
    have hy : B ⊆ l j := by_contra fun hy => hn (iff_of_false hx hy)
    exact Or.inl ⟨B,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₁,fun hh => hx (mem_filter.mp hh).2⟩,
      mem_filter.mpr ⟨h₂,hy⟩⟩⟩
  intro i hi
  rw [add_assoc,show (Z i).card + (O i).card = (S i).card from card_sdiff_add_card_eq_card (ho i)]
  have ht : (b i:ℝ) + ((S i).card:ℝ) < m + 1 :=
    lt_of_le_of_lt (add_le_add le_rfl (slots_price hw)) (hb i hi)
  have : b i + (S i).card < m + 1 := by exact_mod_cast ht
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
