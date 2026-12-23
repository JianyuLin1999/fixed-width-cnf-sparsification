import KeepAdjacent
import KeepSupport

/-!
# The local pair bound is exact precisely for clique or independent neighbourhoods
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

theorem neighbourhood_test (hr : ∀ E ∈ H, E.card = 2) :
    allExtendible H W ↔ neighbourhoods H W := by
  constructor
  · intro he u hu
    rw [←at_vertex hr]
    rintro ⟨P,hp,hl⟩
    have h {R : Finset V} := replace_graph (W:=W) (R:=R) hr (lone hr u) (mem_singleton_self u)
    exact (h (Subset.refl _)).mp (he {u} (singleton_subset_iff.mpr hu)
      (lone hr u) u (mem_singleton_self u) ⟨P,hp,(h (mem_powersetCard.mp hp).1).mpr hl⟩)
  rintro he Y hs hy u hu ⟨P,hp,ha⟩
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hp
  have hh := adjacent (W:=W) hr hy hu
  apply (replace_graph hr hy hu (Subset.refl _)).mpr
  apply legal_sub _ hh
  exact he u (hs hu) ⟨P,mem_powersetCard.mpr ⟨ht.trans hh,hc⟩,
    (replace_graph hr hy hu ht).mp ha⟩

theorem graph_equality (hb : Based H W) (hr : ∀ E ∈ H, E.card = 2)
    (hz : ∀ v, 0 < z v) (hp : Valid p) (hpos : ∀ v, 0 < p v) (hw : ∀ v, 0 < w v) :
    gap H W z p w = fine H W z (fun v => z v * p v) (fun v => w v * p v)
      ↔ neighbourhoods H W := by
  rw [graph hb (fun E he => (hr E he).le) (fun v => (hz v).le) hp (fun v => (hw v).le)]
  exact (fine_iff hz (fun v => mul_pos (hz v) (hpos v)) (fun v =>
    mul_pos (hw v) (hpos v))).trans (neighbourhood_test hr)

end
end Flagship.Containers.Routing.Persistence
