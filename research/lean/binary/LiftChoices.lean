import Existential

/-!
# Gluing two zero supports coordinate by coordinate
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {X Ω : Type*} {f : Ω → X → Bool} {W U S : Finset Ω} {p r : X} {t : X → Bool}

def Fixed (f : Ω → X → Bool) (U : Finset Ω) (j : X) (b : Bool) :=
  ∀ w ∈ U, f w j = b

def Matches (f : Ω → X → Bool) (U : Finset Ω) (j : X) (b : Bool) :=
  ∃ w ∈ U, f w j = b

/-- Agreement with both supports away from their two exceptional coordinates. -/
def Compatible (f : Ω → X → Bool) (U S : Finset Ω) (p r : X) :=
  ∀ j, j ≠ p → j ≠ r → ∀ c d, Fixed f U j c → Fixed f S j d → c = d

theorem flip {j : X} {b : Bool} (h : ¬ Matches f U j b) : Fixed f U j (!b) := by
  intro w hw
  have hn : f w j ≠ b := fun he => h ⟨w,hw,he⟩
  cases b <;> simpa using hn

theorem choiceAt (hu : U.Nonempty) (hs : S.Nonempty)
    (hp : Fixed f U p false) (hr : Fixed f S r false)
    (hc : Compatible f U S p r) (j : X) (e : Bool) :
    ∃ b, (j = p → b = false) ∧ (j = r → b = false) ∧
      (j ≠ r → Matches f U j b) ∧ (j ≠ p → Matches f S j b) ∧
      (b ≠ e → Fixed f U j b ∨ Fixed f S j b) := by
  obtain ⟨u,h₁⟩ := hu
  obtain ⟨v,h₂⟩ := hs
  by_cases hj : j = p
  · subst j
    exact ⟨false,fun _ => rfl,fun _ => rfl,fun _ => ⟨u,h₁,hp _ h₁⟩,
      fun h => (h rfl).elim,fun _ => .inl hp⟩
  by_cases hk : j = r
  · subst j
    exact ⟨false,fun _ => rfl,fun _ => rfl,fun h => (h rfl).elim,
      fun _ => ⟨v,h₂,hr _ h₂⟩,fun _ => .inr hr⟩
  by_cases h : Matches f U j e ∧ Matches f S j e
  · exact ⟨e,fun he => (hj he).elim,fun he => (hk he).elim,fun _ => h.1,
      fun _ => h.2,fun he => (he rfl).elim⟩
  have hd : Fixed f U j (!e) ∨ Fixed f S j (!e) := (not_and_or.mp h).imp flip flip
  refine ⟨!e,fun he => (hj he).elim,fun he => (hk he).elim,fun _ => ?_,fun _ => ?_,
    fun _ => hd⟩
  · rcases hd with hd | hd
    · exact ⟨u,h₁,hd _ h₁⟩
    by_contra hb
    have hh := hc j hj hk _ _ (flip hb) hd
    cases e <;> contradiction
  · rcases hd with hd | hd
    · by_contra hb
      have hh := hc j hj hk _ _ hd (flip hb)
      cases e <;> contradiction
    exact ⟨v,h₂,hd _ h₂⟩

end
end Flagship.Binary.Lift
