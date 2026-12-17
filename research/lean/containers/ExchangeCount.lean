import ExchangeBarrier

/-!
# Counting every circuit rejection by a deletion in the same system
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

theorem reject_erase (h : ∀ w ∈ X, f w ≤ f v) (P : Finset V → Prop) :
    rejected P f (X.erase v) = (rejected P f X).erase v := by
  ext w
  simp only [rejected,mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨hn,hw⟩,ht⟩
    exact ⟨hn,hw,struck_mono ht (erase_subset _ _)⟩
  · rintro ⟨hn,hw,_,Y,hy,hp,hf,hs⟩
    have hv : v ∉ Y := fun he => (hs v he).not_ge (h w hw)
    exact ⟨⟨hn,hw⟩,mem_erase.mpr ⟨hn,hw⟩,Y,subset_erase.mpr ⟨hy,hv⟩,hp,hf,hs⟩

theorem exchange_count (h : ExchangeOn P C) (f : V → ℕ) (hx : X ⊆ C)
    (hi : I ⊆ X) (hl : P I) :
    (rejected P f X).card + I.card ≤ X.card := by
  induction X using Finset.strongInductionOn generalizing I with
  | _ X ih =>
    rcases eq_empty_or_nonempty X with rfl | hn
    · have hI := subset_empty.mp hi
      simp [hI,rejected]
    obtain ⟨v,hv,hm⟩ := exists_max_image X f hn
    have hh (Z : Finset V) := @ih _ (erase_ssubset hv) Z ((erase_subset v X).trans hx)
    have he : X.card = (X.erase v).card + 1 := by
      conv_lhs => rw [←insert_erase hv,card_insert_of_notMem (notMem_erase v X)]
    by_cases hr : v ∈ rejected P f X
    · obtain ⟨_,Y,hy,hp,h₀,-⟩ := (mem_filter.mp hr).2
      obtain ⟨Z,hz,hZ,hu⟩ := replace_last h hx hy hp h₀ hi hl
      have ha := hh Z hz hZ
      rw [reject_erase hm,card_erase_of_mem hr] at ha
      omega
    · have ha := hh _ (erase_subset_erase v hi)
        (h.down (erase_subset v I) (hi.trans hx) hl)
      rw [reject_erase hm,erase_eq_of_notMem hr] at ha
      have hb : I.card ≤ (I.erase v).card + 1 := by
        by_cases hu : v ∈ I
        · rw [card_erase_of_mem hu]; omega
        · rw [erase_eq_of_notMem hu]; omega
      omega

theorem charge_local (h : ExchangeOn P C) (f : V → ℕ) (hi : I ⊆ X)
    (hl : P (I ∩ C)) :
    (rejected P f (X ∩ C)).card ≤ ((X \ I) ∩ C).card := by
  have hs : I ∩ C ⊆ X ∩ C := inter_subset_inter hi Subset.rfl
  have hh := exchange_count h f inter_subset_right hs hl
  have he : (X \ I) ∩ C = (X ∩ C) \ (I ∩ C) := by ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [he,card_sdiff_of_subset hs]
  omega



end
end Flagship.Containers.Routing
