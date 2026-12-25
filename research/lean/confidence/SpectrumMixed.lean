import SpectrumTwo

/-!
# Mixed tests for a link meeting three other covers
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

def solo (A B C D : Finset V) := A \ (B ∪ C ∪ D)
def duo (A B C D : Finset V) := (A ∩ B) \ (C ∪ D)
def trio (A B C D : Finset V) := (B ∩ C ∩ D) \ A

def mixed (B D F S : Finset V) :=
  singles ((D ∩ F) \ B) ∪
    rectangle (duo D S B F) (duo F S B D) ∪
    rectangle (duo D S B F) (solo F B D S) ∪
    rectangle (duo F S B D) (solo D B F S)

theorem at_most_two_sites {u v z : V} (h : E.card ≤ 2)
    (hu : u ∈ E) (hv : v ∈ E) (hz : z ∈ E) (hne : u ≠ v) : z = u ∨ z = v := by
  have hh : (E.erase u).card ≤ 1 := by rw [card_erase_of_mem hu]; omega
  by_cases he : z = u
  · exact Or.inl he
  exact Or.inr (card_le_one_iff.mp hh (mem_erase.mpr ⟨he,hz⟩)
    (mem_erase.mpr ⟨hne.symm,hv⟩))

theorem mixed_hit (he : E.card ≤ 2)
    (hd : ∃ u ∈ E, u ∈ D \ B) (hf : ∃ v ∈ E, v ∈ F \ B) (hs : ∃ z ∈ E, z ∈ S \ B) :
    ∃ R ∈ mixed B D F S, R ⊆ E := by
  obtain ⟨u,hu,hu'⟩ := hd
  obtain ⟨v,hv,hv'⟩ := hf
  obtain ⟨z,hz,hz'⟩ := hs
  obtain ⟨huD,huB⟩ := mem_sdiff.mp hu'
  obtain ⟨hvF,hvB⟩ := mem_sdiff.mp hv'
  have hpay (x) (hx : x ∈ E) (hp : x ∈ (D ∩ F) \ B) :
      ∃ R ∈ mixed B D F S, R ⊆ E :=
    ⟨{x},mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ hp))),singleton_subset_iff.mpr hx⟩
  by_cases huF : u ∈ F
  · exact hpay u hu (by simp [huF,huD,huB])
  by_cases hvD : v ∈ D
  · exact hpay v hv (by simp [hvD,hvF,hvB])
  by_cases huS : u ∈ S
  · have ha : u ∈ duo D S B F := by simp [duo,huD,huS,huB,huF]
    by_cases hvS : v ∈ S
    · have hb : v ∈ duo F S B D := by simp [duo,hvF,hvS,hvB,hvD]
      obtain ⟨R,hr,hsub⟩ := rectangle_hits ha hb hu hv
      exact ⟨R,mem_union_left _ (mem_union_left _ (mem_union_right _ hr)),hsub⟩
    have hb : v ∈ solo F B D S := by simp [solo,hvF,hvS,hvB,hvD]
    obtain ⟨R,hr,hsub⟩ := rectangle_hits ha hb hu hv
    exact ⟨R,mem_union_left _ (mem_union_right _ hr),hsub⟩
  have hvS : v ∈ S := by
    rcases at_most_two_sites he hu hv hz (fun eq => hvD (eq ▸ huD)) with rfl|rfl
    · exact (huS (mem_sdiff.mp hz').1).elim
    exact (mem_sdiff.mp hz').1
  have ha : v ∈ duo F S B D := by simp [duo,hvF,hvS,hvB,hvD]
  have hb : u ∈ solo D B F S := by simp [solo,huD,huS,huB,huF]
  obtain ⟨R,hr,hsub⟩ := rectangle_hits ha hb hv hu
  exact ⟨R,mem_union_right _ hr,hsub⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
