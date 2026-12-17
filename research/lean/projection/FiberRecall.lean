import LeadingCoefficient

/-!
# Transferring a recall and precision bound through exact padding
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

open Typical
variable [DecidableEq V] [Fintype A] [DecidableEq A] {e : A × B ≃ V}
    {S : Finset A} {T : Finset B} {R U : Finset V} {D : Finset (Finset V)}
    {τ π : ℝ}

theorem intersect_count (hs : ∀ a b, e (a,b) ∈ R ↔ a ∈ S ∧ b ∈ T) (U : Finset V) :
    (U ∩ R).card ≤ ∑ b ∈ T, (fiber e b U ∩ S).card := by
  rw [← card_sigma]
  let g : V → (Σ _ : B, A) := fun v => ⟨(e.symm v).2,(e.symm v).1⟩
  apply card_le_card_of_injOn g
  · intro v hv
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective v
    obtain ⟨hu,hr⟩ := mem_inter.mp hv
    obtain ⟨ha,hb⟩ := (hs a b).mp hr
    simp [g,ha,hb,hu]
  intro v _ w _ he
  have hh := congrArg (fun z : Σ _ : B, A => (z.2,z.1)) he
  exact e.symm.injective hh

theorem fiber_recall (hs : ∀ a b, e (a,b) ∈ R ↔ a ∈ S ∧ b ∈ T)
    (hp : 0 ≤ π) (hh : ∀ W ∈ library e T D, Inaccurate τ π S W) :
    ∀ U ∈ D, Inaccurate τ π R U := by
  have he : R = (S ×ˢ T).image e := by
    ext v
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective v
    simp [hs,e.injective.eq_iff]
  have hc : R.card = S.card*T.card := by rw [he,card_image_of_injective _ e.injective,card_product]
  intro U hu
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (intersect_count hs U)
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (fiber_count e T U)
  rw [Nat.cast_sum] at h₁ h₂
  have h₃ (b) (hb : b ∈ T) : ((fiber e b U ∩ S).card:ℝ) ≤ τ*S.card + π*(fiber e b U).card :=
    hh _ (mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ hu⟩)
  unfold Inaccurate
  refine h₁.trans ((sum_le_sum h₃).trans ?_)
  rw [sum_add_distrib,← mul_sum _ _ π,sum_const,nsmul_eq_mul,hc,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h₂ hp]

end
end Robust.Cube
