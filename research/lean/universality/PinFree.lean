import PinRebuild
import AnchorTicket

/-!
# Free target coordinates and the completed assignment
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

structure Frame (Z : Finset (Fin n)) (e : Fin n → Fin m)
    (ν : Fin m → Fin r) (ι : Fin r → Fin m) : Prop where
  free : ∀ u, ι u ∉ Z.image e
  cancel : LeftInverse ν ι

theorem frame (hi : Set.InjOn e Z) (hm : Z.card + r = m) (hr : 0 < r) :
    ∃ ν : Fin m → Fin r, ∃ ι, Frame Z e ν ι := by
  have hc : (univ \ Z.image e).card = r := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_image_of_injOn hi]
    omega
  obtain ⟨ν,ι,h⟩ := free_coordinates (e:=id) (Set.injOn_id _) hc hr
  exact ⟨ν,ι,fun u => by simpa using h.free u,h.cancel⟩

def complete (Z : Finset (Fin n)) (e : Fin n → Fin m)
    (ι : Fin r → Fin m) (π : Fin n → Fin r) (v : Fin n) :=
  if v ∈ Z then e v else ι (π v)

theorem keep (hv : v ∈ Z) (e : Fin n → Fin m) (ι : Fin r → Fin m) (π : Fin n → Fin r) :
    complete Z e ι π v = e v := if_pos hv

theorem use_free (hz : Disjoint W Z) (hv : v ∈ W)
    (e : Fin n → Fin m) (ι : Fin r → Fin m) (π : Fin n → Fin r) :
    complete Z e ι π v = ι (π v) := if_neg (disjoint_left.mp hz hv)

theorem Frame.injection (h : Frame Z e ν ι) (he : Set.InjOn e Z)
    (hz : Disjoint W Z) (hi : Set.InjOn π W) :
    Set.InjOn (complete Z e ι π) ↑(Z ∪ W) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · rw [keep hx,keep hy] at hxy
    exact he hx hy hxy
  · rw [keep hx,use_free hz hy] at hxy
    exact (h.free _ (mem_image.mpr ⟨_,hx,hxy⟩)).elim
  · rw [use_free hz hx,keep hy] at hxy
    exact (h.free _ (mem_image.mpr ⟨_,hy,hxy.symm⟩)).elim
  rw [use_free hz hx,use_free hz hy] at hxy
  exact hi hx hy (h.cancel.injective hxy)

theorem project_degree (hi : Injective ι) (hd : Deg J Δ) : Deg (pull univ J ι) Δ := by
  intro v
  let B := (pull univ J ι).filter fun E => v ∈ E
  have hs : pushGraph B ι ⊆ J.filter (fun E => ι v ∈ E) := by
    intro F hf
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
    obtain ⟨hE,hv⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨(mem_filter.mp hE).2,mem_image_of_mem ι hv⟩
  rw [←push_card (C:=B) hi.injOn (subset_univ _)]
  exact (card_le_card hs).trans (hd _)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
