import RankBounds

/-!
# Pairing the ends of an interval, with exact rounding

For odd interval length the middle record occurs twice in one table.
The image of the first coordinate counts the tables, including singles.
-/
namespace Typical.Ranks
open Finset Extensions Signal Induced Blocks Packing Filter Links Face Trials Tables
open scoped Classical Topology
noncomputable section
variable {n a b : ℕ} {v w : Fin n} {x y : ℝ}

def lineup (n a b : ℕ) := (univ : Finset (Fin n × Fin n)).filter fun p =>
  (a ≤ p.1.val ∧ p.1 ≤ p.2 ∧ p.2.val < b ∧ p.1.val+p.2.val+1 = a+b) ∨
  (b ≤ p.1.val ∧ p.1 = p.2)

def slots (n a b : ℕ) := (n-b) + ((a+b+1)/2-a)

theorem covers (hb : b ≤ n) (hv : a ≤ v.val) :
    ∃ p ∈ lineup n a b, v = p.1 ∨ v = p.2 := by
  by_cases h : b ≤ v.val
  · exact ⟨(v,v),mem_filter.mpr ⟨mem_univ _,Or.inr ⟨h,rfl⟩⟩,Or.inl rfl⟩
  let w : Fin n := ⟨a+b-1-v.val,by omega⟩
  have hw : w.val = a+b-1-v.val := rfl
  rcases le_total v w with e|e
  · exact ⟨(v,w),mem_filter.mpr ⟨mem_univ _,Or.inl ⟨hv,e,
      show w.val < b by omega,show v.val+w.val+1 = a+b by omega⟩⟩,Or.inl rfl⟩
  exact ⟨(w,v),mem_filter.mpr ⟨mem_univ _,Or.inl ⟨show a ≤ w.val by omega,e,
    show v.val < b by omega,show w.val+v.val+1 = a+b by omega⟩⟩,Or.inr rfl⟩

theorem lineup_size (n a b : ℕ) : (lineup n a b).card ≤ slots n a b := by
  let Q := Ico b n ∪ Ico a ((a+b+1)/2)
  have hs : Q.card ≤ slots n a b := by
    apply (card_union_le _ _).trans
    rw [Nat.card_Ico,Nat.card_Ico]
    exact le_rfl
  apply le_trans _ hs
  apply card_le_card_of_injOn (fun p => p.1.val)
  · rintro ⟨v,w⟩ h
    rcases (mem_filter.mp h).2 with ⟨hv,hle,hw,he⟩ | ⟨hv,_⟩
    · dsimp only at hle he
      exact mem_union_right _ (mem_Ico.mpr ⟨hv,show v.val < (a+b+1)/2 by omega⟩)
    exact mem_union_left _ (mem_Ico.mpr ⟨hv,v.isLt⟩)
  rintro ⟨v,w⟩ h ⟨r,t⟩ h' he
  have h₁ := (mem_filter.mp h).2
  have h₂ := (mem_filter.mp h').2
  change v.val = r.val at he
  apply Prod.ext <;> apply Fin.ext <;> dsimp only at * <;> omega

theorem slot_bound (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (n : ℕ) :
    (slots n (maskSize x n) (maskSize y n):ℝ) ≤ FirstWindow.need x y*n+2 := by
  let a := maskSize x n
  let b := maskSize y n
  have hab : a ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _))
  have hb : b ≤ n := Nat.cast_le.mp ((Nat.floor_le
    (mul_nonneg (hx.trans hxy) (Nat.cast_nonneg n))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hy))
  have ht : 2*slots n a b + (a+b) ≤ 2*n+1 := by unfold slots; omega
  have he := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at he
  have h₁ : x*n < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : y*n < (b:ℝ)+1 := Nat.lt_floor_add_one _
  unfold FirstWindow.need
  linarith only [he,h₁,h₂]

end
end Typical.Ranks
