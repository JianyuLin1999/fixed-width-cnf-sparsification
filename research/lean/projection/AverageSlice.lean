import JoinWires

/-!
# Freezing the unused coordinates of a relative approximation
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

open Typical
variable [DecidableEq V] [Fintype A] [DecidableEq A] {e : A × B ≃ V}
    {S : Finset A} {T : Finset B} {R U : Finset V} {D : Finset (Finset V)}
    {M : ℕ} {δ : ℝ}

def fiber (e : A × B ≃ V) (b : B) (U : Finset V) :=
  univ.filter (fun a => e (a,b) ∈ U)

omit [DecidableEq A] in
@[simp] theorem fiber_iff {a : A} {b : B} :
    a ∈ fiber e b U ↔ e (a,b) ∈ U := by simp [fiber]

omit [DecidableEq A] in
theorem fiber_count (e : A × B ≃ V) (T : Finset B) (U : Finset V) :
    ∑ b ∈ T, (fiber e b U).card ≤ U.card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => e (x.2,x.1)) (fun _ h =>
    fiber_iff.mp (mem_sigma.mp h).2) ?_
  rintro ⟨b,a⟩ _ ⟨d,c⟩ _ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective he)
  rfl

theorem fiber_cost (e : A × B ≃ V) (T : Finset B) (U R : Finset V) :
    ∑ b ∈ T, distance (fiber e b U) (fiber e b R) ≤ distance U R := by
  have hf (b : B) (U R : Finset V) :
      fiber e b U \ fiber e b R = fiber e b (U \ R) := by ext; simp
  simp only [distance,hf,sum_add_distrib]
  exact Nat.add_le_add (fiber_count _ _ _) (fiber_count _ _ _)

theorem average (ht : T.Nonempty) (hs : ∀ a b, e (a,b) ∈ R ↔ a ∈ S ∧ b ∈ T)
    (hd : (distance U R:ℝ) ≤ δ*R.card) :
    ∃ b ∈ T, (distance (fiber e b U) S:ℝ) ≤ δ*S.card := by
  have he : R = (S ×ˢ T).image e := by
    ext v
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective v
    simp [hs,e.injective.eq_iff]
  have hc : R.card = S.card*T.card := by rw [he,card_image_of_injective _ e.injective,card_product]
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (fiber_cost e T U R)
  rw [Nat.cast_sum] at hu
  rw [hc,Nat.cast_mul] at hd
  apply exists_le_of_sum_le ht
  calc
    _ = ∑ b ∈ T, (distance (fiber e b U) (fiber e b R):ℝ) := by
      refine sum_congr rfl fun b hb => ?_
      rw [show fiber e b R = S by ext; simp [hs,hb]]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith only [hu,hd]

def library (e : A × B ≃ V) (T : Finset B) (D : Finset (Finset V)) :=
  T.biUnion fun b => D.image (fiber e b)

theorem library_card (e : A × B ≃ V) (T : Finset B) (D : Finset (Finset V)) :
    (library e T D).card ≤ T.card*D.card := by
  refine card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans ?_)
  simp

theorem freeze (ht : T.Nonempty) (hs : ∀ a b, e (a,b) ∈ R ↔ a ∈ S ∧ b ∈ T)
    (h : represents D M δ R) :
    represents (library e T D) M δ S := by
  obtain ⟨C,hc,hm,he⟩ := h
  obtain ⟨b,hb,hh⟩ := average ht hs he
  refine ⟨C.image (fiber e b),?_,card_image_le.trans hm,?_⟩
  · intro W hw
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ (hc hu)⟩
  have hi : (C.image (fiber e b)).biUnion id = fiber e b (C.biUnion id) := by
    ext
    simp
  rwa [hi]

end
end Robust.Cube
