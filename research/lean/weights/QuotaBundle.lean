import ProfileReplace

/-!
# Building a test simultaneously in several disjoint blocks
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}

variable {area : J → Finset V}

def Recipe (q : ℝ) (ρ : J → Graph V) (area : J → Finset V) (cost : J → ℝ)
    (labels : Finset J) : Prop :=
  (∀ j ∈ labels, bill q (ρ j) ≤ cost j ∧ ∀ F ∈ ρ j, F.Nonempty ∧ F ⊆ area j) ∧
  ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → Disjoint (area i) (area j)

def Includes (ρ : J → Graph V) (labels : Finset J) (E : Finset V) :=
  ∀ j ∈ labels, ∃ F ∈ ρ j, F ⊆ E

omit [DecidableEq V] in
theorem nonneg_bill (hq : 0 ≤ q) (H : Graph V) : 0 ≤ bill q H := by
  rw [bill_sum];exact sum_nonneg (fun _ _ => by positivity)

theorem combine (hq : 0 ≤ q) (H G : Graph V) (hd : ∀ X ∈ H, ∀ Y ∈ G, Disjoint X Y) :
    bill q ((H ×ˢ G).image (fun z => z.1 ∪ z.2)) ≤ bill q H * bill q G := by
  rw [bill_sum,bill_sum,bill_sum]
  apply (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans
  rw [sum_product,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro X hx
  rw [mul_sum]
  exact sum_congr rfl (fun Y hy => by rw [card_union_of_disjoint (hd _ hx _ hy),pow_add])

theorem bundle (hq : 0 ≤ q) (h : Recipe q ρ area cost labels) :
    ∃ G : Graph V, bill q G ≤ ∏ j ∈ labels, cost j ∧
      (∀ F ∈ G, (labels.Nonempty → F.Nonempty) ∧ F ⊆ labels.biUnion area) ∧
      ∀ E, Includes ρ labels E → ∃ F ∈ G, F ⊆ E := by
  induction labels using Finset.induction_on with
  | empty => exact ⟨{∅},by simp [bill_sum]⟩
  | @insert j labels hj ih =>
    have h₀ := h.1 j (mem_insert_self ..)
    have h₁ : Recipe q ρ area cost labels :=
      ⟨fun _ hi => h.1 _ (mem_insert_of_mem hi),fun _ hi _ hu =>
        h.2 _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hu)⟩
    obtain ⟨G,hb,hg,hc⟩ := ih h₁
    have hd : Disjoint (area j) (labels.biUnion area) := by
      refine (disjoint_biUnion_right ..).mpr fun v hv => h.2 _ (mem_insert_self ..)
        _ (mem_insert_of_mem hv) ?_
      rintro rfl;contradiction
    refine ⟨(ρ j ×ˢ G).image (fun z => z.1 ∪ z.2),?_,?_,?_⟩
    · rw [prod_insert hj]
      apply (combine hq _ _ (fun X hx Y hy => hd.mono (h₀.2 X hx).2 (hg Y hy).2)).trans
      exact mul_le_mul h₀.1 hb (nonneg_bill hq _) ((nonneg_bill hq _).trans h₀.1)
    · intro E he
      obtain ⟨⟨X,Y⟩,hh,rfl⟩ := mem_image.mp he
      obtain ⟨hx,hy⟩ := mem_product.mp hh
      rw [biUnion_insert]
      exact ⟨fun _ => (h₀.2 _ hx).1.mono subset_union_left,
        union_subset_union (h₀.2 _ hx).2 (hg _ hy).2⟩
    · intro E he
      obtain ⟨X,hx,h₁⟩ := he j (mem_insert_self ..)
      obtain ⟨Y,hy,h₂⟩ := hc E (fun i hi => he i (mem_insert_of_mem hi))
      exact ⟨_,mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,union_subset h₁ h₂⟩

end
end Flagship.Containers.Routing.Profile
