import IncidenceTails

/-!
# Two simultaneous incidence estimates

Every large rectangle must have a typical lower count. The upper
deviation is paid for just one set fixed before the random input.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {L R : Type} [Fintype L] [Fintype R] {q s b ρ : ℝ}

theorem size_prod (L R : Type) [Fintype L] [Fintype R] :
    size (L × R) = size L * size R := by simp [size]

theorem rect (U : Finset L) (V : Finset R) :
    remain univ U V = Uᶜ ×ˢ Vᶜ := by ext; simp

theorem inside_rect (H : Matrix L R) (U : Finset L) (V : Finset R) :
    remain H U V = H ∩ (Uᶜ ×ˢ Vᶜ) := by ext; simp

theorem complement_size {S : Type} [Fintype S] (U : Finset S) :
    ((Uᶜ).card:ℝ) = size S - U.card := by
  rw [card_compl,Nat.cast_sub (card_le_univ U),size]

theorem rect_lower {U : Finset L} {V : Finset R}
    (hu : thin (4*ρ) U) (hv : thin (4*ρ) V) :
    (1-8*ρ)*size (L × R) ≤ ((Uᶜ ×ˢ Vᶜ).card:ℝ) := by
  rw [size_prod,card_product,Nat.cast_mul,complement_size,complement_size]
  linarith only [mul_le_mul_of_nonneg_right hu (size_nn R),
    mul_le_mul_of_nonneg_left hv (size_nn L),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) (Nat.cast_nonneg (α:=ℝ) V.card)]

def failRate (L R : Type) [Fintype L] [Fintype R] (ρ b q s : ℝ) :=
  (size L+size R)*Real.log 2 + (s*b-intensity q*intensity s*((1-8*ρ)*size (L × R)))

theorem spans_failure (L R : Type) [Fintype L] [Fintype R] (hq : 0 ≤ q) (hs : 0 ≤ s)
    (ρ b : ℝ) :
    mass (source q) (univ.filter fun H : Matrix L R => ¬Spans H ρ b) ≤
      Real.exp (failRate L R ρ b q s) := by
  let D := (univ : Finset (Finset L × Finset R)).filter fun t =>
    thin (4*ρ) t.1 ∧ thin (4*ρ) t.2
  let f := fun t : Finset L × Finset R =>
    univ.filter fun H : Matrix L R => ((H ∩ (t.1ᶜ ×ˢ t.2ᶜ)).card:ℝ) < b
  let K := Real.exp (s*b-intensity q*intensity s*((1-8*ρ)*size (L × R)))
  have h₁ : (univ.filter fun H : Matrix L R => ¬Spans H ρ b) ⊆ D.biUnion f := by
    intro H hH
    have he := (mem_filter.mp hH).2
    unfold Spans at he
    push Not at he
    obtain ⟨U,V,hu,hv,h⟩ := he
    rw [inside_rect] at h
    exact mem_biUnion.mpr ⟨(U,V),mem_filter.mpr ⟨mem_univ _,hu,hv⟩,
      mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have h₂ (t) (ht : t ∈ D) : mass (source q) (f t) ≤ K := by
    obtain ⟨_,hu,hv⟩ := mem_filter.mp ht
    apply (lower_tail _ hq hs b).trans
    apply Real.exp_le_exp.mpr
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (rect_lower hu hv)
      (mul_nonneg (intensity_nn hq) (intensity_nn hs)))
  refine (mass_cover (source_nn hq) D f h₁ h₂).trans ?_
  rw [failRate,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (Nat.cast_le.mpr (card_le_univ D)).trans ?_
  rw [add_mul,Real.exp_add,size,size,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by norm_num)]
  simp

theorem small_tail (L R : Type) [Fintype L] [Fintype R] (hq : 0 ≤ q) (hs : 0 ≤ s)
    (J b : ℝ) : Tail (L:=L) (R:=R) (source q) J b (Real.exp (q*Real.exp s*J - s*b)) := by
  intro D hD
  exact (upper_tail D hq hs b).trans (Real.exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_left hD (by positivity)) le_rfl))

end
end Robust
