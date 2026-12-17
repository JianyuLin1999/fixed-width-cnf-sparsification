import WordFixed

/-!
# Choosing all dimensions with a fixed input rank
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ}

theorem dim_bounds (hk : 2 ≤ k) (ha : a ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hm : (k:ℝ)^2 ≤ a*δ^2*m) : 12 ≤ m ∧ 1 ≤ δ*m := by
  have h₀ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (4:ℝ) ≤ a*δ^2*m := (by nlinarith : (4:ℝ) ≤ (k:ℝ)^2).trans hm
  have h₂ : a*δ^2 ≤ δ/4 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg δ)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
  refine ⟨?_,by linarith⟩
  exact_mod_cast (show (12:ℝ) ≤ m by
    linarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) m)])

theorem fit [AddGroup J] [Nontrivial J] (hm : 12 ≤ Fintype.card ι)
    (ht : 0 < t) (hb : 4*Fintype.card (ι → J) ≤ l*t) : Fit ι J l t := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd : 2 ≤ Fintype.card J := Fintype.one_lt_card
  have hi : 1 ≤ Fintype.card ι := by omega
  have hn : 4*Fintype.card J ≤ Fintype.card (ι → J) ∧
      Fintype.card (ι × J) ≤ Fintype.card (ι → J) := by
    rw [Fintype.card_prod,Fintype.card_fun]
    have h := square_d hm hd
    have ha : Fintype.card ι * Fintype.card J ≤ Fintype.card J ^2 * Fintype.card ι ^2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    exact ⟨(Nat.mul_le_mul_right _ (by omega : 4 ≤ Fintype.card ι)).trans (ha.trans h),ha.trans h⟩
  have hl : 0 < l := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hb
    exact (by positivity : 0 < 4*(Fintype.card (ι → J):ℝ)).not_ge hb
  refine ⟨hl,ht.le,hn.1,by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (ι → J))],?_⟩
  apply pair_ok
  obtain ⟨e⟩ := (inferInstance : Nonempty (ι × J))
  have hk : 1 ≤ size ι J := by
    rw [← real_cell e]
    have h₁ : 0 < (cell e).card :=
      card_pos.mpr ⟨fun _ => e.2,mem_cell.mpr rfl⟩
    exact_mod_cast h₁
  have hu : (Fintype.card (ι × J):ℝ) ≤ Fintype.card (ι → J) := by exact_mod_cast hn.2
  linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ (l:ℝ)*t by positivity)]

theorem small_alpha (hs : 0 < s) (hs' : s ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) :
    0 < s*ε^2/8 ∧ s*ε^2/8 ≤ ε := by
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg ε)]

def threshold (k : ℕ) (s c ε : ℝ) := (k:ℝ)^2 / ((s*ε^2/8)*(c^k/4)^2)

theorem choose_size (hk : 2 ≤ k) (hs : 0 < s) (hs' : s ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c) (hc' : c ≤ 1/8)
    (hm : threshold k s c ε ≤ (m:ℝ)) :
    12 ≤ m ∧ 1 ≤ c^k/4*m ∧ (k:ℝ)^2 ≤ s*ε^2/8*(c^k/4)^2*m := by
  have hp := (small_alpha hs hs' he he').1
  have hj := (small_alpha hs hs' he he').2.trans he'
  have hδ : c^k/4 ≤ 1/4 := by
    linarith [pow_le_one₀ hc.le (show c ≤ 1 by linarith) (n:=k)]
  have h₁ : (k:ℝ)^2 ≤ s*ε^2/8*(c^k/4)^2*m := by
    rw [mul_comm _ (m:ℝ),← div_le_iff₀ (by positivity)]
    exact hm
  have hh := dim_bounds hk hj (by positivity) hδ h₁
  exact ⟨hh.1,hh.2,h₁⟩

end
end Flagship.Containers.Routing.Sprinkle.Words
