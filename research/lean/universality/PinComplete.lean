import PinAvoid

/-!
# A cheap family cannot meet all completions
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

theorem completion (hp : Controls n K d Δ D b ρ α η)
    (hm : m+t*d=n) (hm' : 2*m ≤ n)
    (hZ : Z.card+r=m) (hz : Z.card ≤ K) (hs : fits d b r s)
    (hu : rich G d Z s) (ha : rich G d Z ((n-Z.card)%d))
    (hj : J ⊆ pairs m) (hd : Deg J Δ) (ho : One J ρ)
    (hP : Patch J G₀ X Z e (α+4*η)) (hl : admissibleCover G₀ Λ) (hΛ : ∀ C ∈ Λ, One C ρ)
    (hc : Routing.bill (rate n (α+2*η)) Λ ≤ m)
    (he : Disjoint (Z \ X) (exceptional (rate n (α+2*η)) Λ)) :
    ∃ P, available G d P ∧ P.card = m ∧ ∃ f : Fin n → Fin m, Set.InjOn f P ∧
      ∀ C ∈ Λ, vertices C ⊆ P → ¬respects C J f := by
  rcases Nat.eq_zero_or_pos r with h₀|hr
  · have hs₀ : s = 0 := by have := hs.1; omega
    subst s
    refine ⟨Z,zero_option hu,by omega,e,hP.inj,?_⟩
    intro C hc hv h
    obtain ⟨⟨E,hE⟩,_,hh⟩ := hl C hc
    exact disjoint_left.mp hh hE (hP.inside E ((supported hE).trans hv) (h E hE))
  have hn : 0 < n := by omega
  obtain ⟨U,hU,hc',hf⟩ := low_option hp hr hZ hz hs.1 (hs.1.trans (by omega)) hn hu
    hP ho hl hΛ hc he
  obtain ⟨hU,hzU,hau⟩ := option_size hU
  rw [←hU] at hs
  obtain ⟨h₁,h₂⟩ := budget_le hp.space hp.size hc'
  obtain ⟨W,hw,hcW,hzW,hb,ht⟩ := restore hp.size hp.space hm hZ hm' hn ha hau hzU hs h₂
  obtain ⟨ν,ι,h⟩ := frame hP.inj hZ hr
  have hv := valid_sub hl (show trial D U (away Z Λ) ⊆ Λ from
    (filter_subset ..).trans (filter_subset ..))
  obtain ⟨π,hi,ha,hb,hc,hd⟩ := bijection hp hr hcW sdiff_subset ht hj hd h hz hP hl
    hv hb h₁ (filter_subset ..) hf ⟨0,hr⟩ ⟨0,by omega⟩
  exact ⟨Z ∪ W,hw,by rw [card_union_of_disjoint hzW.symm,hcW,hZ],
    complete Z e ι π,h.injection hP.inj hzW hi,fun _ hc' =>
      avoid h hP.inj hZ hj hzW (valid_sub hl Subset.rfl) hi ha hb hc hd hc'⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
