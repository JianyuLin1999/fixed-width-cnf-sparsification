import FamilyDensity

/-!
# A one-step upper bound for a floored power of density

The extra linear allowance decreases with every extension. The floor
can be fixed by the caller, in particular at the old potential itself.
-/
namespace Typical.Extensions
open Finset Induced
open scoped Classical
noncomputable section
variable {n k p Q t : ℕ} {H : Graph n k} {X : Point n} {h a σ s B : ℝ}
variable {F : Finset (Point n)} {v : Fin n}

def level (H : Graph n k) (F : Finset (Point n)) (p Q : ℕ) (a s : ℝ) (X : Point n) :=
  freq H F p X + s + ((Q:ℝ) - X.card)*a

def floorPower (H : Graph n k) (F : Finset (Point n)) (p Q t : ℕ) (a s B : ℝ)
    (X : Point n) := max B (level H F p Q a s X ^ t)

theorem level_lower (H : Graph n k) (F : Finset (Point n)) (p : ℕ)
    (ha : 0 ≤ a) (s : ℝ) (hq : X.card ≤ Q) :
    freq H F p X + s ≤ level H F p Q a s X :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hq)) ha)

theorem level_nonneg (H : Graph n k) (F : Finset (Point n)) (p : ℕ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hq : X.card ≤ Q) :
    0 ≤ level H F p Q a s X :=
  (add_nonneg (freq_nonneg _ _ _ _) hs).trans (level_lower H F p ha s hq)

theorem ordinary_child (ha : 0 ≤ a) (hs : 0 ≤ s) (B : ℝ) (t : ℕ)
    (hq : X.card+1 ≤ Q) (hv : v ∈ nexts H X)
    (he : v ∉ exceptional H F p a X) :
    floorPower H F p Q t a s B (insert v X) ≤ floorPower H F p Q t a s B X := by
  have hf : freq H F p (insert v X) ≤ freq H F p X + a :=
    le_of_not_gt fun hh => he (mem_filter.mpr ⟨hv,hh⟩)
  have hc := card_insert_of_notMem (mem_nexts.mp hv).1
  have hn := level_nonneg H F p ha hs (X:=insert v X) (Q:=Q) (by omega)
  apply max_le_max le_rfl (pow_le_pow_left₀ hn _ _)
  rw [level,level,hc,Nat.cast_add,Nat.cast_one]
  linarith

theorem any_child (hk : 0 < k) (hn : 0 < n) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hb : 0 ≤ B) (t : ℕ) (hq : X.card+1 ≤ Q) (hv : v ∈ nexts H X) :
    floorPower H F p Q t a s B (insert v X) ≤
      floorPower H F p Q t a s B X / ratio n k X.card p ^ t := by
  have hp := ratio_pos hn k X.card p
  have hu := ratio_le hn k X.card p
  have hc := card_insert_of_notMem (mem_nexts.mp hv).1
  have hz := level_nonneg H F p ha hs (X:=insert v X) (Q:=Q) (by omega)
  have hl : ratio n k X.card p * level H F p Q a s (insert v X) ≤
      level H F p Q a s X := by
    have h₀ : 0 ≤ ((Q:ℝ) - (insert v X).card)*a :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) ha
    have hh := mul_le_of_le_one_left (add_nonneg hs h₀) hu
    rw [level,level]
    rw [hc,Nat.cast_add,Nat.cast_one] at hh ⊢
    linarith [freq_child (p:=p) hk hn F hv]
  rw [floorPower,floorPower,le_div_iff₀ (by positivity),mul_comm _ (ratio _ _ _ _ ^ t),
    mul_max_of_nonneg _ _ (pow_nonneg hp.le t)]
  apply max_le_max (mul_le_of_le_one_left hb (pow_le_one₀ hp.le hu)) _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hp.le hz) hl _

theorem Control.step (c : Control H p Q h a σ) (F : Finset (Point n))
    (hs : 0 ≤ s) (hb : 0 ≤ B) (hq : X.card+1+p ≤ Q) (ht : X.card+p*(t+1) ≤ Q) :
    (∑ v ∈ nexts H X, floorPower H F p Q t a s B (insert v X)) ≤
    (1+2*σ) * loss n k X.card * floorPower H F p Q t a s B X := by
  let E := exceptional H F p a X
  let z := floorPower H F p Q t a s B X
  let q := ratio n k X.card p
  have hz : 0 ≤ z := hb.trans (le_max_left _ _)
  have hx (v) (hv : v ∈ nexts H X) : floorPower H F p Q t a s B (insert v X) ≤
      z + if v ∈ E then z/q^t else 0 := by
    by_cases he : v ∈ E
    · rw [if_pos he]
      exact (any_child c.hk c.size c.alpha.le hs hb t (by omega) hv).trans
        (le_add_of_nonneg_left hz)
    rw [if_neg he,add_zero]
    exact ordinary_child c.alpha.le hs B t (by omega) hv he
  have hc : E ⊆ nexts H X := filter_subset _ _
  have he : (E.card:ℝ)/q^t ≤ σ*loss n k X.card :=
    exceptional_cost c.size c.alpha c.pos ht c.budget (c.exceptions hq F)
  have ho := (c.rows.single (X:=X) (by omega)).2
  have hu := mul_le_mul_of_nonneg_right c.ordinary (loss_pos c.size k X.card).le
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hc,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,show (E.card:ℝ)*(z/q^t) = ((E.card:ℝ)/q^t)*z by ring,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hz

end
end Typical.Extensions
