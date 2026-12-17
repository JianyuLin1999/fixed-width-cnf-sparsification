import OriginalClauses

/-!
# A long clause or a literal copy of an input clause for nearly every unit of cost
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


open Flagship.Projected Typical
variable {Y A : Type} {β δ : ℝ} {t : ℕ}

theorem alt_restricted [Fintype V] {Z : Finset (Finset V)} (hZ : Uniform k (fun U => U ∈ Z))
    {f : V → A} (hf : Function.Injective f) (F : CNF A) :
    (relevant k Z ((supports F).image (Cube.restrict f))).card ≤ (alternatives k Z f F).card := by
  rw [supports,image_image]
  apply alt_count hZ hf
  intro C _ hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  exact in_support.mp (restrict_iff.mp hv)

theorem alt_supports [Fintype V] {Z : Finset (Finset V)} (hZ : Uniform k (fun U => U ∈ Z))
    (F : CNF V) :
    (relevant k Z (supports F)).card ≤ (alternatives k Z id F).card := by
  apply alt_count hZ Function.injective_id
  intro C _ hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  exact in_support.mp hv

theorem copied_or_long (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    (J : Finset Y) (F : Y → CNF (Board k t w))
    (hδ : 0 ≤ δ) (h : ready k t w β J.card δ)
    (hh : (distance (J.biUnion fun i => models (F i)) (board k t w):ℝ) ≤ δ*(board k t w).card) :
    ∃ i ∈ J, (1-2*β)*cost k t w < ((alternatives k (board k t w) id (F i)).card:ℝ) := by
  obtain ⟨h₁,h₂⟩ := h.paid hk hw hb hδ
  by_contra! hn
  let D := J.image fun i => models (F i)
  have hD : ∀ W ∈ D, Inaccurate (recallFee k t w β) (precisionFee k t w β) (board k t w) W := by
    intro W hW
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hW
    exact relevant_piece hk hw hb hb' hgap he (controlled (F i)) ((Nat.cast_le.mpr
      (alt_supports (board_uniform hk) (F i))).trans (hn i hi))
  have hu : D.biUnion id = J.biUnion fun i => models (F i) := by ext; simp [D]
  exact impossible (recall_positive _ _ _ _).le (precision_positive _ _ _ _).le
    (board_nonempty hk) hD h₁ h₂ ⟨D,Subset.rfl,card_image_le,by rwa [hu]⟩

theorem book_origin [Fintype V] {B : Y → Type} [∀ i, Fintype (B i)] (J : Finset Y)
    (F : ∀ i, CNF (V ⊕ B i)) (W : Finset (Finset V)) (hh : W ∈ book J F) :
    ∃ i ∈ J, Controlled (exposed (F i)) W := by
  obtain ⟨i,hi,hW⟩ := mem_biUnion.mp hh
  obtain ⟨b,_,rfl⟩ := mem_image.mp hW
  exact ⟨i,hi,project_rules (F i) b⟩

theorem projected_copies (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    {B : Y → Type} [∀ i, Fintype (B i)] (J : Finset Y)
    (F : (i : Y) → CNF (Board k t w ⊕ B i))
    (hδ : 0 ≤ δ) (h : ready k t w β (witnesses J B) δ)
    (hh : (distance (J.biUnion fun i => project (F i)) (board k t w):ℝ) ≤ δ*(board k t w).card) :
    ∃ i ∈ J, (1-2*β)*cost k t w < ((alternatives k (board k t w) Sum.inl (F i)).card:ℝ) := by
  obtain ⟨h₁,h₂⟩ := h.paid hk hw hb hδ
  by_contra! hn
  have hD : ∀ W ∈ book J F, Inaccurate (recallFee k t w β) (precisionFee k t w β)
      (board k t w) W := by
    intro W hW
    obtain ⟨i,hi,hc⟩ := book_origin J F W hW
    exact relevant_piece hk hw hb hb' hgap he hc ((Nat.cast_le.mpr
      (alt_restricted (board_uniform hk) Sum.inl_injective (F i))).trans (hn i hi))
  exact impossible (recall_positive _ _ _ _).le (precision_positive _ _ _ _).le
    (board_nonempty hk) hD h₁ h₂ ⟨book J F,Subset.rfl,book_size J F,by rwa [book_evaluation]⟩

end
end Robust.Explicit
