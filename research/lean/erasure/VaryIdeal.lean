import VaryData

/-!
# Finite ideals and admissible probability densities
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

structure IdealOn (W : Finset V) (K : Graph V) : Prop where
  empty : ∅ ∈ K
  ground : ∀ ⦃X⦄, X ∈ K → X ⊆ W
  lower : ∀ ⦃X Y⦄, Y ⊆ X → X ∈ K → Y ∈ K

def Inside (W : Finset V) (K : Graph V) (f : Finset V → ℝ) :=
  ∀ X ⊆ W, 0 < f X → X ∈ K

theorem IdealOn.sub (hk : IdealOn W K) : K ⊆ W.powerset :=
  fun _ hx => mem_powerset.mpr (hk.ground hx)

variable [DecidableEq V]

def mark (K : Graph V) (X : Finset V) : ℝ := if X ∈ K then 1 else 0
def mass (W : Finset V) (p : ℝ) (K : Graph V) := avg W p (mark K)

theorem mark_nn (K : Graph V) (X : Finset V) : 0 ≤ mark K X := by
  unfold mark; split <;> norm_num

theorem mark_pos : 0 < mark K X ↔ X ∈ K := by
  simp only [mark]
  split <;> simp_all

theorem mass_pos (hk : IdealOn W K) (hp : 0 < p) (hp' : p < 1) :
    0 < mass W p K :=
  avg_positive_at hp hp' (fun X _ => mark_nn K X) (empty_subset _) (mark_pos.mpr hk.empty)

theorem mass_le (hp : 0 < p) (hp' : p < 1) (ha : G ⊆ K) :
    mass W p G ≤ mass W p K := by
  apply avg_le hp.le hp'.le
  intro X _
  by_cases he : X ∈ G
  · simp [mark,he,ha he]
  simpa only [mark,he,if_false] using mark_nn K X

def ordinary (W : Finset V) (p : ℝ) (K : Graph V) := unitize W p (mark K)

theorem conditioned (hk : IdealOn W K) (hp : 0 < p) (hp' : p < 1) :
    Density W p (ordinary W p K) ∧ Inside W K (ordinary W p K) := by
  have hm := mass_pos hk hp hp'
  exact ⟨normal hp hp' (fun X _ => mark_nn K X) hm,
    fun _ _ h => mark_pos.mp ((normal_pos hm).mp h)⟩

theorem Inside.proj (hk : IdealOn W K) (hf : Density W p f) (hi : Inside W K f)
    (hb : β < 1) : Inside W K (Erasure.proj W p β f) := by
  intro Y hy h
  obtain ⟨X,hx,hyx,hX⟩ := proj_below hf hb hy h
  exact hk.lower hyx (hi X hx hX)

end
end Flagship.Containers.Routing.Erasure
