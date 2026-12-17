import PinLight

/-!
# A legal permutation of the free coordinates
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

theorem bijection (hp : Controls n K d Δ D b ρ α η)
    (hr : 0 < r) (hw : W.card = r) (ht : T ⊆ W) (ht' : b*T.card ≤ 3*r)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (h : Frame Z e ν ι) (hz : Z.card ≤ K)
    (ha : Patch J G₀ X Z e a) (hl : admissibleCover G₀ Λ)
    {L₀ : Finset (Host n)} (hv : Valid L₀)
    (hb : Disjoint W (heavy r Δ L₀)) (hc : total r Δ L₀ ≤ r/32)
    (hg : Γ ⊆ touched J Z e Λ) (hs : tally m r Δ Z Γ ≤ 1/64)
    (u : Fin r) (o : Fin m) :
    ∃ π, Set.InjOn π W ∧ obeys (pile u (pull univ J ι) W L₀) π ∧
      obeys (short u (pull univ J ι) D T) π ∧ obeys (queue o Z W e ν J Γ) π ∧
      obeys (exclude T (forbidden J D (Z.image e) ν)) π := by
  have hj' : pull univ J ι ⊆ pairs r := filter_subset ..
  have hd' := project_degree h.cancel.injective hd
  obtain ⟨h₁,h₂,h₃⟩ := buffer_cost hp ht' hj hd hz e ν
  have hv' := valid_sub hl (hg.trans (show touched J Z e Λ ⊆ Λ from filter_subset ..))
  refine four hr hw (fun _ => pile_support hv)
    ⟨fun v => pile_dom u v hj' hd' hv hb,fun y => pile_ran u y hr hj' hd' hv hc W⟩
    (fun _ => short_support ht) ⟨fun v => (short_dom u v hr hj' hd' h₃).trans (by norm_num),
      fun y => short_ran u y hr hj' hd' ((card_le_card ht).trans_eq hw) h₃⟩
    (fun _ => queue_support ha hl hg) ⟨fun _ => (queue_cost o Z W e ν hj hd hv' _).trans hs,
      fun _ => (queue_cost o Z W e ν hj hd hv' _).trans hs⟩
    (fun _ => unary_support ht) ⟨fun v => unary_dom v hr h₂,fun y => unary_ran y _ hr h₁⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
