import PinFuse
import LiftInduce
import LiftTrials

/-!
# Adjoining the distinguished vertex to a source of tileable complements
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

variable {τ : Fin n → Fin n}

variable {σ : Fin m ↪ Fin n}

theorem outside_map (he : univ.map σ = univ \ {v}) (U : Finset (Fin m)) :
    v ∉ U.map σ := by
  intro hv
  have h := (map_subset_map (f:=σ) |>.mpr (subset_univ U)) hv
  rw [he] at h
  exact (mem_sdiff.mp h).2 (mem_singleton_self v)

theorem raise_set (he : univ.map σ = univ \ {v}) (hg : J.image (Finset.map σ) ⊆ G)
    (ha : available J d A₀) : available G d (insert v (A₀.map σ)) := by
  obtain ⟨M,hM,rfl⟩ := ha
  have h := push_tiles hM σ
  refine ⟨_,⟨h.1,h.2.trans hg⟩,?_⟩
  rw [holes,holes,tile_vertices_map,Finset.map_sdiff,he]
  ext x
  by_cases hx : x = v
  · subst x
    simp [outside_map he]
  simp [hx]

theorem raise_level (he : univ.map σ = univ \ {v}) (hg : J.image (Finset.map σ) ⊆ G)
    (hm : m+1=n) (ha : abundant J d j) : supplied G d v (j+1) := by
  have hc : (above (j+1) {v}).card = (layer m j).card := by
    rw [above_count _ (by omega),layer,card_powersetCard,card_univ,Fintype.card_fin,←hm]
    simp
  unfold supplied
  rw [hc]
  refine ha.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
    (fun U : Finset (Fin m) => insert v (U.map σ)) ?_ ?_))
  · intro U hu
    obtain ⟨hu,h⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨above_iff.mpr ⟨by rw [card_insert_of_notMem (outside_map he U),
      card_map,(mem_powersetCard.mp hu).2],singleton_subset_iff.mpr (mem_insert_self ..)⟩,
      raise_set he hg h⟩
  intro U _ W _ hh
  have hh' := congrArg (fun T : Finset (Fin n) => T.erase v) hh
  dsimp only at hh'
  rw [erase_insert (outside_map he U),erase_insert (outside_map he W)] at hh'
  exact Finset.map_injective σ hh'

theorem raise_source (he : univ.map σ = univ \ {v}) (hg : J.image (Finset.map σ) ⊆ G)
    (hm : m+1=n) (hd : 0 < d) (hk : k+t*d=m) (ha : allSmaller J d k) :
    source G d v k := by
  rintro (_|s) hs hu ⟨l,hl⟩
  · omega
  have ht : t ≤ l := Nat.le_of_mul_le_mul_right (by omega) hd
  refine raise_level he hg hm (ha _ (mem_filter.mpr ⟨mem_range.mpr (by omega),l-t,?_⟩))
  rw [Nat.sub_mul]
  omega

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
