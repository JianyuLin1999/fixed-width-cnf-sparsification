import PermPrescribe

/-!
# Counting the possible values after conditioning on non-neighbours
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι V : Type*} [Fintype V] [DecidableEq V] {W S T : Finset V} {f g : V → Fin m} {v : V}
variable {O : Finset (V → Fin m)} {A : ι → Finset V} {Y : ι → V → Fin m} {I J : Finset ι}

def stable (O : Finset (V → Fin m)) (S : Finset V) (f : V → Fin m) : Prop :=
  ∀ g ∈ O, ∀ v ∈ S, g v = f v → ∀ b, turn (f v) b g ∈ O

omit [Fintype V] in
theorem pin_step (hv : v ∉ S)
    (ho : ∀ g ∈ O, Set.InjOn g (insert v S : Finset V))
    (hs : stable O (insert v S) f) :
    (m-S.card)*(O.filter (fixedAt (insert v S) f)).card ≤ (O.filter (fixedAt S f)).card := by
  let L := (univ : Finset (Fin m)) \ S.image f
  have hl : m-S.card ≤ L.card := by
    rw [show L = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left card_image_le _
  let B := O.filter (fixedAt (insert v S) f)
  let d : Fin m × (V → Fin m) → V → Fin m := fun z => turn (f v) z.1 z.2
  have value : ∀ z ∈ L ×ˢ B, d z v = z.1 := by
    rintro ⟨b,g⟩ hz
    have he := (mem_filter.mp (mem_product.mp hz).2).2 v (mem_insert_self ..)
    exact (congrArg (Equiv.swap (f v) b) he).trans (Equiv.swap_apply_left ..)
  refine (Nat.mul_le_mul_right B.card hl).trans ?_
  rw [←card_product]
  apply card_le_card_of_injOn d
  · rintro ⟨b,g⟩ hz
    obtain ⟨hb,hg⟩ := mem_product.mp hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
    have hh := h₂ v (mem_insert_self ..)
    refine mem_filter.mpr ⟨hs g h₁ v (mem_insert_self ..) hh b,fun x hx => ?_⟩
    have h' : x ∈ insert v S := mem_insert_of_mem hx
    have he := h₂ x h'
    have hn : g x ≠ f v := by
      rw [←hh]
      exact fun e => hv (ho g h₁ h' (mem_insert_self ..) e ▸ hx)
    have hn' : g x ≠ b := fun e => (mem_sdiff.mp hb).2 (mem_image.mpr ⟨x,hx,he.symm.trans e⟩)
    exact (Equiv.swap_apply_of_ne_of_ne hn hn').trans he
  rintro ⟨b,g⟩ hb ⟨c,h⟩ hc he
  have hk : b = c := (value _ hb).symm.trans ((congrFun he v).trans (value _ hc))
  subst c
  have he' := congrArg (turn (f v) b) he
  change turn _ _ (turn (f v) b g) = turn _ _ (turn (f v) b h) at he'
  rw [turn_back,turn_back] at he'
  rw [he']

end
end Flagship.Containers.Routing.Universality.Pivot
