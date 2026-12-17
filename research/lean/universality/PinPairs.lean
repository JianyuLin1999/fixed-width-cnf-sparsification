import PinLayer

/-!
# Exchange a complete deletion for a patch and its disjoint extension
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

def supplied (G : Host n) (d : ℕ) (v : Fin n) (k : ℕ) :=
  3 * (above k {v}).card ≤ 4 * ((above k {v}).filter (available G d)).card

theorem exchange (v : Fin n) (G : Host n) (d j s : ℕ) (hj : 0 < j) :
    ((above (j+s) {v}).filter (available G d)).card * (j+s-1).choose (j-1) ≤
      ∑ Z ∈ above j {v}, (options G d Z s).card := by
  let L := (above (j+s) {v}).filter (available G d)
  let A := L.sigma (α:=fun _ => Finset (Fin n)) (cores v j)
  let B := (above j {v}).sigma (α:=fun _ => Finset (Fin n)) (fun Z => options G d Z s)
  have hc : A.card = L.card * (j+s-1).choose (j-1) := by
    rw [card_sigma]
    refine sum_const_nat fun U hu => ?_
    obtain ⟨hc,hs⟩ := above_iff.mp (mem_filter.mp hu).1
    rw [core_count (singleton_subset_iff.mp hs) hj,hc]
  have he : B.card = ∑ Z ∈ above j {v}, (options G d Z s).card := card_sigma ..
  rw [←he,←hc]
  let f := fun p : Σ _ : Finset (Fin n), Finset (Fin n) =>
    Sigma.mk (β:=fun _ : Finset (Fin n) => Finset (Fin n)) p.2 (p.1 \ p.2)
  have aux (U Z : Finset (Fin n)) (hp : ⟨U,Z⟩ ∈ A) : Z ⊆ U :=
    (mem_powersetCard.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨U,Z⟩ h
    obtain ⟨hU,hZ⟩ := mem_sigma.mp h
    obtain ⟨hU,ha⟩ := mem_filter.mp hU
    obtain ⟨hZ,hv⟩ := mem_filter.mp hZ
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hZ
    have he := (above_iff.mp hU).1
    exact mem_sigma.mpr ⟨above_iff.mpr ⟨hc,singleton_subset_iff.mpr hv⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_sdiff_of_subset hs];omega⟩,sdiff_disjoint,by rwa [union_sdiff_of_subset hs]⟩⟩
  rintro ⟨U,Z⟩ h ⟨U',Z'⟩ h' he
  have hh : Z = Z' := (Sigma.mk.inj he).1
  subst Z'
  have hg : U \ Z = U' \ Z := eq_of_heq (Sigma.mk.inj he).2
  have hu := congrArg (fun P => Z ∪ P) hg
  rw [union_sdiff_of_subset (aux _ _ h),union_sdiff_of_subset (aux _ _ h')] at hu
  rw [hu]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
