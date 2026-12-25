import MixWords

/-!
# Each coordinate retains most constraints on average
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable [NeZero r]
variable {E X : Finset (Word r m)}

def slice (r m : ℕ) [NeZero r] (j : Fin m) :=
  (univ : Finset (Word r m)).filter (fun x => x j = 0)

def part (r m k : ℕ) [NeZero r] (j : Fin m) :=
  (family r m k).filter (fun E => j ∉ missing E)

theorem slice_size (j : Fin m) :
    r * (slice r m j).card = Fintype.card (Word r m) := by
  let g : Word r m → ℕ := fun x => if x j = 0 then 1 else 0
  have he (i : Fin r) : (slice r m j).card = ∑ x, g (rotate i x) := by
    rw [Equiv.sum_comp]
    simp only [g,slice,card_filter]
  have hi (x : Word r m) : (∑ i, g (rotate i x)) = 1 := by
    change (∑ i, if x j + i = 0 then 1 else 0) = (1:ℕ)
    simp_rw [show ∀ i : Fin r, x j + i = 0 ↔ i = -x j from fun i => by
      rw [eq_neg_iff_add_eq_zero,add_comm]]
    simp
  calc
    _ = ∑ _ : Fin r, (slice r m j).card := by simp
    _ = ∑ i : Fin r, ∑ x, g (rotate i x) := sum_congr rfl fun i _ => he i
    _ = _ := by rw [sum_comm];simp [hi]

theorem occurrence (he : E ∈ family r m k) :
    m ≤ (univ.filter (fun j => E ∈ part r m k j)).card + k := by
  have ht : (univ.filter (fun j => E ∈ part r m k j)) = univ \ missing E := by
    ext
    simp [part,he]
  rw [ht,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hm := (mem_family.mp he).2.2
  omega

theorem part_hit (j : Fin m) (he : E ∈ part r m k j) :
    ∃ v ∈ E, v ∈ slice r m j := by
  have hm := (mem_filter.mp he).2
  simp [missing] at hm
  obtain ⟨x,hx,hy⟩ := hm
  exact ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

end
end Flagship.Containers.Routing.Rounding.Mixture
