import SplitTight

/-!
# Two disjoint unit sets chosen by opposite halves of the labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

theorem Family.absent (h : Family W w f (m+1)) (hw : ∀ v, 0 < w v)
    (hp : RowAt f J P) (hc : P.card = 2^m) (hi : i ∈ J) (hni : i ∉ P) :
    Disjoint (core W f P) (f i) := by
  refine disjoint_left.mpr fun v hv hh => ?_
  have hs : core W f P \ f i ⊆ (core W f P).erase v := by
    intro u hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ hh),hu⟩
  have he := (h.charge hp hi hni).trans (h.mono hs)
  have hl := h.tight hp hc
  unfold mass at he hl
  rw [sum_erase_eq_sub hv,hl] at he
  linarith [hw v]

structure Half (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (m : ℕ) (P : Finset I) (S D : Finset V) : Prop where
  size : P.card = 2^m
  shared : core W f P = S
  mass_one : mass w S = 1
  skip : ∀ i ∈ P, Disjoint D (f i)

theorem Half.ne (hp : Half W w f m P S D) : P.Nonempty :=
  card_pos.mp (by rw [hp.size]; positivity)

theorem Half.sub (hp : Half W w f m P S D) : S ⊆ W := by
  rw [←hp.shared]
  exact filter_subset _ _

theorem Half.inside (hp : Half W w f m P S D) (hi : i ∈ P) : S ⊆ f i := by
  rw [←hp.shared]
  exact core_in hi

theorem Half.apart (hp : Half W w f m P S D) : Disjoint S D := by
  obtain ⟨i,hi⟩ := hp.ne
  exact (hp.skip i hi).symm.mono_left (hp.inside hi)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
