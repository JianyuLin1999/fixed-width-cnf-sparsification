import KeepBounds

/-!
# A legal core is the local obstruction to equality
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def bad (H : Graph V) (Z : Finset V) :=
  (core H Z).Nonempty ∧ Legal H (core H Z)

def regular (H : Graph V) (W : Finset V) :=
  ∀ Z ⊆ W, ¬bad H Z

theorem bad_iff : bad H Z ↔ (core H Z).Nonempty ∧ (repairs H Z).Nonempty := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have hs : Legal H (Z \ spare H Z) := legal_sub h (by
      intro v hv
      obtain ⟨hv,hh⟩ := mem_sdiff.mp hv
      by_contra hn
      exact hh (mem_sdiff.mpr ⟨hv,hn⟩))
    have hr := Subset.refl (spare H Z)
    obtain ⟨S,hs,_⟩ := Transversal.existence ((residual_iff hr).mpr hs) hr
    exact ⟨S,hs⟩
  rintro ⟨R,hr⟩
  obtain ⟨hr,hy,_⟩ := repair_iff.mp hr
  exact legal_sub hy (fun _ hv => mem_sdiff.mpr
    ⟨core_sub _ _ hv,fun h => (mem_sdiff.mp (hr h)).2 hv⟩)

theorem enlarge_core (hv : v ∈ spare H Z) (hz : ¬Legal H Z) :
    ¬Legal H (Z.erase v) ∧ core H Z ⊆ core H (Z.erase v) := by
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  have he : ¬Legal H (Z.erase v) := mt (pivotal hv hz).mpr hn
  exact ⟨he,fun _ hu => mem_filter.mpr
    ⟨mem_erase.mpr ⟨by rintro rfl;exact hn hu,core_sub _ _ hu⟩,he,
    fun E hE hs => (mem_filter.mp hu).2.2 _ hE (hs.trans (erase_subset ..))⟩⟩

theorem new_vertex (hb : bad H Z) (hv : v ∈ spare H Z) (hn : ¬bad H (Z.erase v)) :
    ∃ u ∈ spare H Z, u ≠ v ∧ Legal H ((Z.erase v).erase u) := by
  obtain ⟨x,hx⟩ := hb.1
  obtain ⟨he,hs⟩ := enlarge_core hv (mem_filter.mp hx).2.1
  have hh : ¬core H (Z.erase v) ⊆ core H Z := fun h =>
    hn ⟨⟨x,hs hx⟩,legal_sub hb.2 h⟩
  obtain ⟨u,hu,hk⟩ := not_subset.mp hh
  have ht := core_sub _ _ hu
  exact ⟨u,mem_sdiff.mpr ⟨(mem_erase.mp ht).2,hk⟩,(mem_erase.mp ht).1,
    (pivotal ht he).mp hu⟩

end
end Flagship.Containers.Routing.Persistence
