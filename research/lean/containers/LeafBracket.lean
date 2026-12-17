import LeafAvoid

/-!
# A two-sided bound for the actual avoidance probability
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}


open Sprinkle Universality

def safeChance (s n m : ℕ) (p : ℝ) : ℝ :=
  coin univ p (fun I => mark (Legal (garden s n m) I))

theorem chance_lower (hs : 0 < s) (n m : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (1-p)^(n*(s+1)*m) ≤ safeChance s n m p := by
  obtain ⟨P,hP,hf⟩ := stock_hits hs n
  let D := P ×ˢ (univ : Finset (Fin m))
  have hd : D.card = n*(s+1)*m := by
    unfold D
    rw [card_product,hP,card_univ,Fintype.card_fin]
  rw [←hd,←missed,safeChance]
  apply coin_mono hp hu
  intro I _
  by_cases hh : D ⊆ Iᶜ
  · have hi : Legal (garden s n m) I := by
      intro E he hE
      obtain ⟨F,hF,a,rfl⟩ := in_blow.mp he
      obtain ⟨v,hv,hv'⟩ := hf _ hF
      exact mem_compl.mp (hh (mem_product.mpr ⟨hv,mem_univ (a v)⟩))
        (hE ((in_copy (z := (v,a v))).mpr ⟨hv',rfl⟩))
    simp [mark,hi,hh]
  · simpa [mark,hh] using mark_nonneg (Legal (garden s n m) I)

theorem chance_upper (hs : 0 < s) (n : ℕ) (hm : 0 < m)
    (hp : 0 ≤ p) (hu : p ≤ 1) :
    safeChance s n m p ≤ 2^(2*s*n) * (1-p)^(n*(s+1)*m) := by
  let D := fun a : State s n => outside a ×ˢ (univ : Finset (Fin m))
  let f := fun (a : State s n) (I : Finset (Point s n m)) => mark (D a ⊆ Iᶜ)
  have hb (I) (_ : I ⊆ univ) :
      mark (Legal (garden s n m) I) ≤ ∑ a, f a I := by
    have hf (a) (_ : a ∈ univ) : 0 ≤ f a I := mark_nonneg _
    by_cases h : Legal (garden s n m) I
    · obtain ⟨a,ha⟩ := outside_missed hm I h
      have hh : D a ⊆ Iᶜ := ha
      exact le_trans (by simp [f,mark,h,hh]) (single_le_sum hf (mem_univ a))
    · simpa [h,mark] using sum_nonneg hf
  refine (coin_mono hp hu hb).trans ?_
  rw [coin_sum _ _ _ f]
  calc
    _ ≤ ∑ _a : State s n, (1-p)^(n*(s+1)*m) := by
      apply sum_le_sum
      intro a _
      unfold f
      rw [missed]
      apply pow_le_pow_of_le_one (sub_nonneg.mpr hu) (by linarith)
      unfold D
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (outside_size hs a)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_finset,
        Fintype.card_fin,Fintype.card_fin,←pow_mul]
      push_cast
      rfl

end
end Flagship.Containers.Routing.Leaves
