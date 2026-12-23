import RoundClass

/-!
# A test meets at most k captured classes
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def held (C : Graph V) (f : V → V) := C.filter fun T => Captured T f

theorem contact (C : Graph V) (f : V → V) (S : Finset V) :
    ((held C f).filter fun T => (S ∩ T).Nonempty).card ≤ S.card := by
  let g := fun (T : Finset V) (h : (S ∩ T).Nonempty) => h.choose
  let hits := (held C f).filter fun T => (S ∩ T).Nonempty
  have hh (T) (h : T ∈ hits) : (S ∩ T).Nonempty := (mem_filter.mp h).2
  let F (T : Finset V) (h : T ∈ hits) := g T (hh _ h)
  have ha (T) (h : T ∈ hits) : F T h ∈ S ∩ T := (hh T h).choose_spec
  let mask := hits.attach.image fun T => F T.1 T.2
  have hx : mask ⊆ S := by
    intro v hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    exact (mem_inter.mp (ha T.1 T.2)).1
  have he : mask.card = hits.attach.card := by
    apply card_image_iff.mpr
    intro T _ U _ h
    change F T.1 T.2 = F U.1 U.2 at h
    have hu := (mem_inter.mp (ha T.1 T.2)).2
    have hv := (mem_inter.mp (ha U.1 U.2)).2
    apply Subtype.ext
    exact same_class (mem_filter.mp (mem_filter.mp T.2).1).2
      (mem_filter.mp (mem_filter.mp U.2).1).2 hu (h.symm ▸ hv)
  rw [card_attach] at he
  exact he.symm.le.trans (card_le_card hx)

theorem extras (hb : ∀ S ∈ A, 0 ≤ b S)
    (hs : ∀ S ∈ A, S.card ≤ k) (C : Graph V) (f : V → V) :
    ∑ T ∈ C, extra A b T f ≤ (k:ℝ) * ∑ S ∈ A, b S := by
  change ∑ T ∈ C, (if Captured T f then touch A b T else 0) ≤ _
  rw [←sum_filter]
  change ∑ T ∈ held C f, touch A b T ≤ _
  unfold touch
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro S h
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((contact C f S).trans (hs S h))) (hb S h)

end
end Flagship.Containers.Routing.Rounding
