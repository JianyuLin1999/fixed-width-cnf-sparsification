import ThetaDegrees

/-!
# The cost of one and two distinct designated edges
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem paired_hit {w : V} (hv : v ∈ W) (hw : w ∈ W) (hne : v ≠ w)
    (h₁ : {v} ∈ H) (h₂ : {w} ∈ H) (ha : 0 ≤ a) :
    chance a + chance a - chance a ^ 2 ≤ hit W a H := by
  let A : Graph V := {{v}}
  let B : Graph V := {{w}}
  let G : Graph V := {{v,w}}
  have hs : law W a (fun X => fired A X + fired B X - fired G X) ≤ law W a (fired H) := by
    apply law_mono ha
    intro X _
    by_cases ht : Legal H X
    · have h₃ : v ∉ X := fun hx => ht _ h₁ (singleton_subset_iff.mpr hx)
      have h₄ : w ∉ X := fun hx => ht _ h₂ (singleton_subset_iff.mpr hx)
      simp only [fired,okay,if_pos ht]
      simp [A,B,G,Legal,insert_subset_iff,h₃,h₄]
    by_cases h₃ : v ∈ X <;> by_cases h₄ : w ∈ X <;>
      simp only [fired,okay,if_neg ht] <;> norm_num [A,B,G,Legal,insert_subset_iff,h₃,h₄]
  rw [law_sub',law_add',fired_law,fired_law,fired_law,fired_law,
    show A = {{v}} from rfl,show B = {{w}} from rfl,show G = {{v,w}} from rfl,
    sure_edge (singleton_subset_iff.mpr hv),sure_edge (singleton_subset_iff.mpr hw),
    sure_edge (insert_subset hv (singleton_subset_iff.mpr hw)),card_pair hne,card_singleton,
    card_singleton,pow_one] at hs
  exact hs

theorem spoke_exists (hh : ∀ E ∈ H, v ∈ E ∧ E.card = 2 ∧ E ⊆ W)
    {E : Finset V} (he : E ∈ H) :
    ∃ x ∈ W.erase v, E.erase v = {x} ∧ {x} ∈ spokes H v := by
  obtain ⟨hv,hc,hs⟩ := hh E he
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (E.erase v).card = 1 by
    rw [card_erase_of_mem hv,hc])
  have hy : x ∈ E.erase v := by rw [hx]; exact mem_singleton_self _
  exact ⟨x,erase_subset_erase v hs hy,hx,mem_image.mpr ⟨E,he,hx⟩⟩

theorem spoke_two (hh : ∀ E ∈ H, v ∈ E ∧ E.card = 2 ∧ E ⊆ W)
    (ht : 1 < H.card) (ha : 0 ≤ a) :
    chance a + chance a - chance a ^ 2 ≤ hit (W.erase v) a (spokes H v) := by
  obtain ⟨E,he,F,hf,hne⟩ := one_lt_card.mp ht
  obtain ⟨x,hx,he',h₁⟩ := spoke_exists hh he
  obtain ⟨y,hy,hf',h₂⟩ := spoke_exists hh hf
  refine paired_hit hx hy ?_ h₁ h₂ ha
  intro heq
  apply hne
  calc
    E = insert v (E.erase v) := (insert_erase (hh _ he).1).symm
    _ = insert v (F.erase v) := by rw [he',hf',heq]
    _ = F := insert_erase (hh _ hf).1


end
end Flagship.Containers.Routing
