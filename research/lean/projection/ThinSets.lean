import ShortTree

/-!
# Application of the transcript to samples with low conflict
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X L R : Type} [Fintype L] [Fintype R] {G : Matrix L R}
  {θ z ρ η K : ℝ} {q : ℕ} {A : Finset L} {Z : Finset R}

def low (η : ℝ) (A : Finset L) (Z : Finset R) : Record L R → Prop
  | .inl D => hits A D ≤ η
  | .inr D => hits Z D ≤ η

def short (z : ℝ) (R : Type) [Fintype R] := ⌊size R / z⌋₊

theorem root_capacity (hz : 0 < z) (R : Type) [Fintype R] :
    size R < ((short z R:ℝ)+1)*z :=
  (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one _)

theorem low_tree (hg : Wide G ρ z) (hθ : 0 < θ) (hz : 0 < z)
    (hr : θ*size R ≤ η) (hl : θ*z*short z R+K ≤ θ*z*η) :
    ∃ D : Finset (Record L R), D.card ≤ Typical.volume (Fintype.card L) (short z R) ∧
      (∀ s ∈ D, Fat ρ s) ∧
      ∀ A Z, ((conflict G A Z).card:ℝ) ≤ K → ∃ s ∈ D, low η A Z s := by
  obtain ⟨D,hd,hf,ht⟩ := tree hg hθ.le hz
    (show (∅ : Finset L).card + Fintype.card L = Fintype.card L by simp)
    (show size R < ((∅ : Finset R).card:ℝ)+((short z R:ℝ)+1)*z by
      simpa using root_capacity hz R)
  refine ⟨D,hd,hf,?_⟩
  intro A Z h
  obtain ⟨s,hs,hp⟩ := ht A Z
  refine ⟨s,hs,?_⟩
  cases s with
  | inl D =>
    simp only [Pays,hits,inter_empty,card_empty,Nat.cast_zero,zero_add,loss,sdiff_empty] at hp
    exact le_of_mul_le_mul_left (hp.trans ((add_le_add_right h _).trans hl)) (mul_pos hθ hz)
  | inr D =>
    simp [Pays,hits] at hp
    exact hp.trans hr

def incid (A : X → Finset L) (Z : X → Finset R) (x : X) := A x ×ˢ Z x

def Spread (A : X → Finset L) (Z : X → Finset R) (S : Finset X) (ρ η β : ℝ) : Prop :=
  ∀ s : Record L R, Fat ρ s →
    ((S.filter fun x => low η (A x) (Z x) s).card:ℝ) ≤ β*S.card

theorem few (A : X → Finset L) (Z : X → Finset R) {S T : Finset X} {β : ℝ}
    (ht : T ⊆ S) (hβ : 0 ≤ β) (hs : Spread A Z S ρ η β) (hg : Wide G ρ z)
    (hθ : 0 < θ) (hz : 0 < z) (hr : θ*size R ≤ η)
    (hl : θ*z*short z R+K ≤ θ*z*η) :
    ((T.filter fun x => ((conflict G (A x) (Z x)).card:ℝ) ≤ K).card:ℝ) ≤
      (Typical.volume (Fintype.card L) (short z R):ℝ)*(β*S.card) := by
  obtain ⟨D,hd,hf,h⟩ := low_tree hg hθ hz hr hl
  let f := fun s => S.filter fun x => low η (A x) (Z x) s
  have hu : (T.filter fun x => ((conflict G (A x) (Z x)).card:ℝ) ≤ K) ⊆ D.biUnion f := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨s,h₁,h₂⟩ := h _ _ hx'
    exact mem_biUnion.mpr ⟨s,h₁,mem_filter.mpr ⟨ht hx,h₂⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun s h₁ => hs s (hf s h₁))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)

end
end Robust
