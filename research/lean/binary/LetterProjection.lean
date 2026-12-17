import LetterRestore

/-!
# Section control on arbitrary coordinate lists
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


def supportAt (Z : Finset (Fin m → Fin M)) (i : Fin m) : Finset (Fin M) :=
  Z.image (· i)

theorem Flat.fibers (hf : Flat I W q) (hz : Z ⊆ W) (hj : J ⊆ I) :
    (Z.card : ℝ) ≤ W.card * q^J.card * ∏ i ∈ J, ((supportAt Z i).card:ℝ) := by
  let f : (Fin m → Fin M) → (∀ i, i ∈ J → Fin M) := fun w i _ => w i
  let P := J.pi (β := fun _ => Fin M) (supportAt Z)
  have hmap : Set.MapsTo f (Z : Set _) (P : Set _) := fun w hw =>
    mem_pi.mpr fun i _ => mem_image.mpr ⟨w,hw,rfl⟩
  have hc : (P.card:ℝ) = ∏ i ∈ J, ((supportAt Z i).card:ℝ) := by
    rw [show P = _ from rfl]
    unfold P
    rw [card_pi,Nat.cast_prod]
  rw [← hc,mul_comm,← nsmul_eq_mul, ← sum_const,card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  refine sum_le_sum fun y _ => hf J hj _ ((filter_subset _ _).trans hz) ?_
  intro w hw v hv i hi
  have he := (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
  exact congrFun (congrFun he i) hi

theorem Flat.single (hf : Flat I W q) (hz : Z ⊆ W) {i : Fin m} (hi : i ∈ I)
    (ha : (supportAt Z i).card ≤ a) :
    (Z.card:ℝ) ≤ W.card * q * a := by
  have hu := hf.fibers hz (singleton_subset_iff.mpr hi)
  simp only [card_singleton,pow_one,prod_singleton] at hu
  rcases le_or_gt 0 q with hq|hq
  · exact hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by positivity))
  have hx := hf {i} (singleton_subset_iff.mpr hi) ∅ (empty_subset _)
    (by simp)
  simp only [card_empty,Nat.cast_zero,card_singleton,pow_one] at hx
  exact hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hx)

theorem Flat.source (hf : Flat I W q) (hq : 0 ≤ q) (hz : Z ⊆ W)
    {i : Fin m} {b : Fin M} (hi : i ∈ I) (he : ∀ w ∈ Z, w i = b)
    (hj : J ⊆ I) (hn : i ∉ J) (ha : ∀ j ∈ J, (supportAt Z j).card ≤ a) :
    (Z.card:ℝ) ≤ W.card * q * (a*q)^J.card := by
  have hu := hf.fibers hz (insert_subset hi hj)
  rw [card_insert_of_notMem hn,prod_insert hn] at hu
  have h₁ : ((supportAt Z i).card:ℝ) ≤ 1 := by
    have hl : supportAt Z i ⊆ {b} := by
      intro c hc
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      exact mem_singleton.mpr (he w hw)
    exact_mod_cast (card_le_card hl).trans (card_singleton b).le
  have h₂ : (∏ j ∈ J, ((supportAt Z j).card:ℝ)) ≤ a^J.card := by
    rw [← prod_const]
    exact prod_le_prod (by intros; positivity) (fun j hj => Nat.cast_le.mpr (ha j hj))
  refine hu.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) zero_le_one) (by positivity)).trans_eq ?_)
  rw [pow_succ,mul_pow]
  ring

end
end Flagship.Binary
