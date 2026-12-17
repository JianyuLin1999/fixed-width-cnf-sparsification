import PriceBound
import ProjectedDictionary

/-!
# Success events with an auxiliary-variable budget

We may always choose the same canonical witness alphabet. The statements
on arbitrary families allow overlapping pieces and nonuniform alphabets.
-/
namespace Typical.Budget
open Finset Flagship.Projected Flagship.Grouping ProjectedDictionary
open scoped Classical
noncomputable section
variable {n k w p a M : ℕ} {δ : ℝ} {I : Type} {aux : I → Type}

def catalogue (n a w p : ℕ) : Dictionary n :=
  (book (Fin n) a w p).image points

def event (n k w a p M : ℕ) (δ : ℝ) :=
  successes (edges n k) (catalogue n a w p) M δ

theorem piece_iff {U : Finset (Point n)} :
    U ∈ catalogue n a w p ↔ ∃ F : CNF (Fin n ⊕ Fin (min a (p-1))),
      Width F w ∧ F.card ≤ p ∧ piece F = U := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hs
    obtain ⟨hc,hp⟩ := mem_small.mp hf
    exact ⟨F,fun C hC => (mem_small.mp (hc hC)).2,hp,rfl⟩
  rintro ⟨F,hw,hp,rfl⟩
  exact mem_image_of_mem points (bounded_mem hw hp (by simp))

theorem accepts (H : Graph n k) (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : J.card ≤ M) (hb : ∀ i ∈ J, Proj (F i) ∈ book (Fin n) a w p)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      δ * (solutions (edges n k) H).card) :
    H ∈ event n k w a p M δ := by
  let D := J.image fun i => piece (F i)
  have hd : D ⊆ catalogue n a w p := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem points (hb i hi)
  have he : D.biUnion id = accepted J F := by ext x; simp [D,accepted]
  exact mem_filter.mpr ⟨mem_univ _,D,hd,card_image_le.trans hM,he.symm ▸ herr⟩

theorem family [∀ i, Fintype (aux i)] (H : Graph n k) (J : Finset I)
    (F : ∀ i, CNF (Fin n ⊕ aux i)) (hM : J.card ≤ M)
    (hw : ∀ i ∈ J, Width (F i) w) (hp : ∀ i ∈ J, (F i).card ≤ p)
    (ha : ∀ i ∈ J, Fintype.card (aux i) ≤ a)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      δ * (solutions (edges n k) H).card) :
    H ∈ event n k w a p M δ :=
  accepts H J F hM (fun i hi => bounded_mem (hw i hi) (hp i hi) (ha i hi)) herr

theorem unique_family (H : Graph n k) (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : J.card ≤ M) (hw : ∀ i ∈ J, Width (F i) 2) (hp : ∀ i ∈ J, (F i).card ≤ p)
    (hu : ∀ i ∈ J, Flagship.Projected.Unique (F i))
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      δ * (solutions (edges n k) H).card) :
    H ∈ event n k 2 0 p M δ :=
  accepts H J F hM (fun i hi => binary_mem (hw i hi) (hp i hi) (hu i hi)) herr

theorem event_iff {H : Graph n k} :
    H ∈ event n k w a p M δ ↔
      ∃ T : Finset (CNF (Fin n ⊕ Fin (min a (p-1)))), T.card ≤ M ∧
        (∀ F ∈ T, Width F w ∧ F.card ≤ p) ∧
        (distance (T.biUnion piece) (solutions (edges n k) H) : ℝ) ≤
          δ * (solutions (edges n k) H).card := by
  constructor
  · intro h
    obtain ⟨D,hd,hm,herr⟩ := (mem_filter.mp h).2
    choose f hf using fun U : ↥D => piece_iff.mp (hd U.property)
    let T := D.attach.image f
    have ht : T.card ≤ M := card_image_le.trans (by simpa using hm)
    have hs : ∀ F ∈ T, Width F w ∧ F.card ≤ p := by
      intro F hF
      obtain ⟨U,_,rfl⟩ := mem_image.mp hF
      exact ⟨(hf U).1,(hf U).2.1⟩
    have he : T.biUnion piece = D.biUnion id := by
      ext x
      constructor
      · intro hx
        obtain ⟨F,hF,hx⟩ := mem_biUnion.mp hx
        obtain ⟨U,_,rfl⟩ := mem_image.mp hF
        rw [(hf U).2.2] at hx
        exact mem_biUnion.mpr ⟨U.val,U.property,hx⟩
      intro hx
      obtain ⟨U,hU,hx⟩ := mem_biUnion.mp hx
      let u : ↥D := ⟨U,hU⟩
      refine mem_biUnion.mpr ⟨f u,mem_image_of_mem f (mem_attach _ u),?_⟩
      rw [(hf u).2.2]
      exact hx
    exact ⟨T,ht,hs,he.symm ▸ herr⟩
  rintro ⟨T,hM,hT,herr⟩
  exact family (aux:=fun _ => Fin (min a (p-1))) H T id hM
    (fun F hF => (hT F hF).1) (fun F hF => (hT F hF).2) (by simp) herr

end
end Typical.Budget
