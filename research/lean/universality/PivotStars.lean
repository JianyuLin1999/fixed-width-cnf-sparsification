import PivotJanson

/-!
# Sizes of one and two families of potential cliques
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


theorem above_card (T : Finset (Fin n)) (hd : T.card ≤ d) :
    (above d T).card = (n-T.card).choose (d-T.card) := by
  let R := powersetCard (d-T.card) (univ \ T)
  have he : above d T = R.image (fun S => T ∪ S) := by
    ext E
    rw [above_iff]
    constructor
    · rintro ⟨hc,hs⟩
      refine mem_image.mpr ⟨E \ T,mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _)
        Subset.rfl,?_⟩,union_sdiff_of_subset hs⟩
      rw [card_sdiff_of_subset hs,hc]
    intro h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have h' : Disjoint T S := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hs hy)).2 hx
    rw [card_union_of_disjoint h',hc,Nat.add_sub_of_le hd]
    exact ⟨rfl,subset_union_left⟩
  have hi : Set.InjOn (fun S => T ∪ S) R := by
    intro S hS U hU hu
    have hj (S : Finset (Fin n)) (hS : S ∈ R) : (T ∪ S) \ T = S := by
      ext v
      have hv : v ∈ S → v ∉ T := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hS).1 h)).2
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    change T ∪ S = T ∪ U at hu
    exact (hj S hS).symm.trans ((congrArg (· \ T) hu).trans (hj U hU))
  rw [he,card_image_of_injOn hi]
  simp [R,card_powersetCard,card_sdiff_of_subset]

def star (Δ : ℕ) (v : Fin n) := above (Δ+1) {v}

theorem star_size (Δ : ℕ) (v : Fin n) : (star Δ v).card = (n-1).choose Δ := by
  unfold star
  rw [above_card _ (by simp),card_singleton,Nat.add_sub_cancel]

theorem two_stars (hΔ : 2 ≤ Δ) (hv : v ≠ w') :
    2*((n-1).choose Δ) ≤ (star Δ v ∪ star Δ w').card + n^(Δ-1) := by
  have he : star Δ v ∩ star Δ w' = above (Δ+1) {v,w'} := by
    ext E
    simp [star,above_iff,insert_subset_iff]
    tauto
  have h := card_union_add_card_inter (star Δ v) (star Δ w')
  rw [he,star_size,star_size,above_card _ (by rw [card_pair hv];omega),card_pair hv] at h
  have h₁ : (n-2).choose (Δ+1-2) ≤ n^(Δ-1) := by
    rw [show Δ+1-2=Δ-1 by omega]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  omega

end
end Flagship.Containers.Routing.Universality.Pivot
