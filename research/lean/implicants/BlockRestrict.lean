import BlockFactor

/-!
# Two restrictions outside the previously used coordinates
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

namespace Family
variable (T : Family V k)

theorem stays (hv : v ∈ T.free) : T.saved.sites ⊆ T.ground.erase v := by
  intro u hu
  exact mem_erase.mpr ⟨by rintro rfl;exact (mem_sdiff.mp hv).2 hu,T.inside hu⟩

def yes (hv : v ∈ T.free) : Family V k where
  saved := T.saved
  ground := T.ground.erase v
  rows := remaining T.rows v
  sets := found T.sets v
  reward := addBack v T.reward
  payoff := addBack v T.payoff
  inside := T.stays hv
  width := fun E he => T.width E (mem_filter.mp he).1
  chosen := on_success T.chosen v
  pos := fun _ => T.pos _
  major := found_major T.major (mem_sdiff.mp hv).1
  agree := by
    intro S hs
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
    exact T.saved.away v (mem_sdiff.mp hv).2 _ (T.agree R (mem_filter.mp hr).1)

def no (hv : v ∈ T.free) : Family V k where
  saved := T.saved
  ground := T.ground.erase v
  rows := T.rows
  sets := remaining T.sets v
  reward := T.reward
  payoff := T.payoff
  inside := T.stays hv
  width := T.width
  chosen := on_miss T.chosen v
  pos := T.pos
  major := miss_major T.major v
  agree := fun R hr => T.agree R (mem_filter.mp hr).1

theorem further (he : T.required E) (hv : v ∈ T.free) (hn : v ∉ E) :
    (T.yes hv).required E := by
  constructor
  · intro u hu
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (he.1 hu)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact hn hu,h₁⟩,h₂⟩
  intro S hs
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
  obtain ⟨u,hu,hR⟩ := not_disjoint_iff.mp (he.2 R (mem_filter.mp hr).1)
  exact not_disjoint_iff.mpr ⟨u,hu,mem_erase.mpr ⟨by rintro rfl;exact hn hu,hR⟩⟩

theorem reduced (he : T.required E) (hv : v ∈ T.free) :
    (T.no hv).required (E.erase v) := by
  constructor
  · intro u hu
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (he.1 hu)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,h₁⟩,h₂⟩
  intro R hr
  obtain ⟨hr,hn⟩ := mem_filter.mp hr
  obtain ⟨u,hu,hR⟩ := not_disjoint_iff.mp (he.2 _ hr)
  exact not_disjoint_iff.mpr ⟨u,mem_erase.mpr ⟨by rintro rfl;exact hn hR,hu⟩,hR⟩

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
