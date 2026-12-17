import LetterBudgetTwo

/-!
# Finding a frequently used source letter outside a short list
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


variable {i : Fin m} {j : Fin m} {r₀ : Fin h} {f : Fin h → Fin m × Fin h}

def unitsAt (W : Finset (Fin m → Fin M)) (i : Fin m) (A : Finset (Fin M)) :=
  W.filter fun w => w i ∈ A

theorem Flat.count (hf : Flat I W q) (hi : i ∈ I) (A : Finset (Fin M)) :
    ((unitsAt W i A).card:ℝ) ≤ W.card * q * A.card := by
  refine hf.single (filter_subset _ _) hi (card_le_card ?_)
  intro b hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp hw).2

def avoids (Y : Alphabet h M) (A : Finset (Fin h)) :=
  univ.filter fun u => Disjoint A (Y u)

def containsPt (Y : Alphabet h M) (v : Fin h) := univ.filter fun u => v ∈ Y u

def knows (Y : Alphabet h M) (w : Fin m → Fin M) (p : Fin m × Fin h) :=
  p.2 ∈ Y (w p.1)

theorem freq_card {f : Fin M → X} (P : X → Prop) [DecidablePred P] :
    (univ.filter fun i => P (f i)).card = freq f P := by
  unfold freq
  congr 1
  ext
  simp

theorem Flat.member_bound (hf : Flat I W q) (hy : Regular Y N a ρ)
    (hj : j ∈ I) (v : Fin h) :
    ((W.filter fun w => v ∈ Y (w j)).card:ℝ) ≤ W.card * q * a := by
  have hv := hy.point v
  rw [← freq_card] at hv
  refine hf.single (filter_subset _ _) hj ((card_le_card ?_).trans hv)
  intro b hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩

theorem Flat.frequent (hf : Flat I W q) (hw : W.Nonempty) (hi : i ∈ I)
    (hs : Slack h M N a T q) {A : Finset (Fin M)} (hc : A.card ≤ 4*h*T) :
    ∃ v ∉ A, W.card * (q*(N*q) + q*(a*q)^T) <
      ((W.filter fun w => w i = v).card:ℝ) := by
  by_contra! hb
  let L := W.filter fun w => w i ∉ A
  have hl : L.card = ∑ v ∈ Aᶜ, (L.filter fun w => w i = v).card :=
    card_eq_sum_card_fiberwise (f := fun w : Fin m → Fin M => w i) (s := L) (t := Aᶜ) (fun _ hw => mem_compl.mpr (mem_filter.mp hw).2)
  let y := q*(N*q) + q*(a*q)^T
  have hq := hs.nn
  have hpos : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  have hh : (L.card:ℝ) ≤ M * (W.card*y) := by
    rw [hl,Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => W.card*y) ?_).trans ?_
    · intro v hv
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb v (mem_compl.mp hv))
      exact filter_subset_filter _ (filter_subset _ _)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_univ _).trans_eq (Fintype.card_fin _))) (by unfold y; positivity)
  have h₁ : ((unitsAt W i A).card:ℝ) ≤ W.card * q * (4*h*T:ℝ) :=
    (hf.count hi A).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))
  have heq : ((unitsAt W i A).card:ℝ) + L.card = W.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := W) (fun w : Fin m → Fin M => w i ∈ A)
  have h₂ := mul_lt_mul_of_pos_left hs.fan hpos
  unfold y at hh
  linarith only [hh,h₁,heq,h₂]

end
end Flagship.Binary
