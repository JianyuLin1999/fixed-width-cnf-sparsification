import GateCurve

/-!
# Covers for conjunctions and disjunctions on disjoint supports
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

def pairFamily (A B : Graph V) := (A ×ˢ B).image (fun z => z.1 ∪ z.2)

theorem pair_legal (A B : Graph V) (Y : Finset V) :
    Legal (pairFamily A B) Y ↔ Legal A Y ∨ Legal B Y := by
  constructor
  · intro h
    by_contra! hh
    have h₁ := hh.1
    have h₂ := hh.2
    unfold Legal at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨E,he,hx⟩ := h₁
    obtain ⟨F,hf,hy⟩ := h₂
    exact h _ (mem_image_of_mem (fun z : Finset V × Finset V => z.1 ∪ z.2)
      (show (E,F) ∈ A ×ˢ B from mem_product.mpr ⟨he,hf⟩)) (union_subset hx hy)
  · intro h Z hz hs
    obtain ⟨⟨E,F⟩,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨he,hf⟩ := mem_product.mp ht
    rcases h with h|h
    · exact h E he (subset_union_left.trans hs)
    · exact h F hf (subset_union_right.trans hs)

theorem pair_based (ha : Based A U) (hb : Based B T) :
    Based (pairFamily A B) (U ∪ T) := by
  intro Z hz
  obtain ⟨⟨E,F⟩,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨he,hf⟩ := mem_product.mp ht
  exact ⟨(ha _ he).1.mono subset_union_left,union_subset_union (ha E he).2 (hb F hf).2⟩

theorem union_based (ha : Based A U) (hb : Based B T) :
    Based (A ∪ B) (U ∪ T) := by
  intro Z hz
  rcases mem_union.mp hz with he|he
  · exact ⟨(ha _ he).1,(ha _ he).2.trans subset_union_left⟩
  · exact ⟨(hb _ he).1,(hb _ he).2.trans subset_union_right⟩

theorem extract_pair (hd : Disjoint U T) (he : E ⊆ U) (hf : F ⊆ T) :
    ((E ∪ F) ∩ U, (E ∪ F) ∩ T) = (E,F) := by
  ext v <;> simp only [mem_inter,mem_union] <;>
    have hh : v ∈ U → v ∈ T → False := fun h h' => disjoint_left.mp hd h h' <;> grind

theorem pair_bill (hd : Disjoint U T) (ha : Based A U) (hb : Based B T) (q : ℝ) :
    bill q (pairFamily A B) = bill q A * bill q B := by
  let f := fun z : Finset V × Finset V => z.1 ∪ z.2
  let g := fun Z : Finset V => (Z ∩ U,Z ∩ T)
  have he : Set.LeftInvOn g f ↑(A ×ˢ B) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact extract_pair hd (ha z.1 hx).2 (hb z.2 hy).2
  rw [bill_sum,bill_sum,bill_sum,pairFamily,sum_image he.injOn,sum_product,sum_mul]
  apply sum_congr rfl
  intro E hE
  rw [mul_sum]
  apply sum_congr rfl
  intro F hF
  change q^(E ∪ F).card = _
  rw [card_union_of_disjoint (hd.mono (ha E hE).2 (hb F hF).2),pow_add]



end
end Flagship.Containers.Routing
