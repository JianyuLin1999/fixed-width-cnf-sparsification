import WordBasis

/-!
# The forbidden tests all have exactly half the input rank
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ}

def cut (ι J : Type) [Fintype ι] [Fintype J] (l : ℕ) (t c : ℝ) :=
  rare (spread ι J l) univ ∅ t c (Fintype.card J)

theorem in_cut {A : Finset (Sheet ι J l)} :
    A ∈ cut ι J l t c ↔ A.Nonempty ∧ A.card ≤ Fintype.card J ∧
      (∃ E ∈ spread ι J l, A ⊆ E) ∧
      Z (spread ι J l) univ t A < c^A.card * Z (spread ι J l) univ t ∅ := by
  simp only [cut,rare,mem_filter,mem_powerset,subset_univ,true_and,empty_union]

theorem cut_based : Based (cut ι J l t c) univ :=
  fun _ h => ⟨(in_cut.mp h).1,subset_univ _⟩

structure Fit (ι J : Type) [Fintype ι] [Fintype J] (l : ℕ) (t : ℝ) : Prop where
  hl : 0 < l
  ht : 0 ≤ t
  hn : 4*Fintype.card J ≤ Fintype.card (ι → J)
  hb : Fintype.card (ι → J) ≤ l*t
  hpair : Fintype.card (ι × J) * Real.exp (size ι J * (-(l*t)/2)) ≤ 1/2

variable [AddGroup J] [Nontrivial J] [Nonempty ι]

theorem upper_zero (h : Fit ι J l t) :
    Z (spread ι J l) univ t ∅ ≤
      2*Fintype.card (ι × J)*Real.exp (size ι J * -(l*t)) := by
  have hh := high h.ht h.hl h.hn h.hb ∅
  rw [show downstairs (∅ : Finset (Sheet ι J l)) = ∅ by simp [downstairs],
    holes_empty,card_univ] at hh
  have hr : 1 ≤ (Fintype.card (ι × J):ℝ) := by
    exact_mod_cast show 1 ≤ Fintype.card (ι × J) from Fintype.card_pos
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

omit [Nonempty ι] in
theorem lower_zero (h : Fit ι J l t) :
    Fintype.card (ι × J) * (Real.exp (size ι J * -(l*t))/2) ≤ Z (spread ι J l) univ t ∅ := by
  have hh := low h.ht h.hpair ∅
  rwa [show downstairs (∅ : Finset (Sheet ι J l)) = ∅ by simp [downstairs],
    holes_empty,card_univ] at hh

theorem half_rank (h : Fit ι J l t) (hc : 0 ≤ c) (hs : c ≤ 1/8)
    {A : Finset (Sheet ι J l)} (ha : A ∈ cut ι J l t c) : A.card = Fintype.card J := by
  obtain ⟨hn,hd,_,he⟩ := in_cut.mp ha
  by_contra! hh
  have hA : (downstairs A).card ≤ A.card := card_image_le
  have hk := short_ratio hc hs (downstairs A) (hn.image _) (hA.trans_lt (lt_of_le_of_ne hd hh))
  have hj := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc (show c ≤ 1 by linarith) hA)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (ι × J)))
  have hu : 4*c^A.card*Fintype.card (ι × J) ≤ (holes (downstairs A)).card := by linarith
  apply he.not_ge
  apply (mul_le_mul_of_nonneg_left (upper_zero h) (pow_nonneg hc A.card)).trans
  apply le_trans _ (low h.ht h.hpair A)
  linarith [mul_le_mul_of_nonneg_right hu (Real.exp_pos (size ι J * -(l*t))).le]

theorem saturated_cut (h : Fit ι J l t) (hc : 0 < c) (hs : c ≤ 1)
    (hm : 1 ≤ δ * Fintype.card ι) (hd : 4*δ ≤ c^Fintype.card J)
    {A : Finset (Sheet ι J l)} (ha : A.card ≤ Fintype.card J) (hh : dense (downstairs A) δ) :
    A ∈ cut ι J l t c := by
  have hn : A.Nonempty := by
    obtain ⟨x,hx⟩ := hh.1
    obtain ⟨y,hy,_⟩ := mem_image.mp hx
    exact ⟨y,hy⟩
  refine in_cut.mpr ⟨hn,ha,(all_short h.hn h.hl ha).2,?_⟩
  have hk := pow_le_pow_of_le_one hc.le hs ha
  have h₁ : Fintype.card ι ≤ Fintype.card (ι × J) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have h₂ : (holes (downstairs A)).card + (1:ℝ) <
      c^A.card * Fintype.card (ι × J)/2 := by
    have he := mul_le_mul_of_nonneg_right (hd.trans hk) (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
    have hj := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr h₁) (pow_nonneg hc.le A.card)
    linarith [hh.2.2]
  apply lt_of_le_of_lt (high h.ht h.hl h.hn h.hb A)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (lower_zero h) (pow_nonneg hc.le A.card))
  linarith [mul_lt_mul_of_pos_right h₂ (Real.exp_pos (size ι J * -(l*t)))]

end
end Flagship.Containers.Routing.Sprinkle.Words
