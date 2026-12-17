import Volume

/-!
# Extension sets with a prescribed amount of overlap

The denominator is a collision-free upper estimate on the number of
choices. A union of previously selected vertex sets costs at most one
linear factor per repeated vertex.
-/
namespace Typical.Moments
open Finset Extensions Blocks
open scoped Classical
noncomputable section
variable {n k i t u : ℕ} {X R U : Point n} {F : Graph n k} {W δ : ℝ}

def choices (X : Point n) (t : ℕ) := (sets n t).filter (Disjoint X)
@[simp] theorem mem_choices : U ∈ choices X t ↔ U.card = t ∧ Disjoint X U := by
  simp [choices]

theorem overlap_count (X R : Point n) (t u : ℕ) :
    ((choices X t).filter (fun U => (U ∩ R).card = u)).card ≤
      R.card.choose u * n.choose (t-u) := by
  rw [← card_powersetCard u R,← card_sets n (t-u),← card_product]
  apply card_le_card_of_injOn (fun U => (U ∩ R,U \ R))
  · intro U hu
    obtain ⟨hU,hi⟩ := mem_filter.mp hu
    have he := card_inter_add_card_sdiff U R
    rw [(mem_choices.mp hU).1,hi] at he
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hi⟩,
      mem_sets.mpr (show (U \ R).card = t-u by omega)⟩
  · intro U _ V _ he
    have h := congrArg (fun z : Point n × Point n => z.2 ∪ z.1) he
    simpa only [sdiff_union_inter] using h

theorem choose_ratio (hn : 0 < n) (hu : u ≤ t) :
    (n.choose (t-u):ℝ) ≤ ((t:ℝ)/n)^u * ((n:ℝ)^t/t.factorial) := by
  apply (Nat.choose_le_pow_div _ _).trans
  have hh : (t.factorial:ℝ) ≤ (t-u).factorial * (t:ℝ)^u := by
    have h := Nat.mul_le_mul_left (t-u).factorial (Nat.descFactorial_le_pow t u)
    rw [Nat.factorial_mul_descFactorial hu] at h
    exact_mod_cast h
  have hf := fact_pos t
  have hg := fact_pos (t-u)
  rw [div_pow]
  field_simp
  have he : (n:ℝ)^(t-u) * n^u = (n:ℝ)^t := by rw [← pow_add,Nat.sub_add_cancel hu]
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)^t by positivity),
    congrArg (fun x : ℝ => x*t.factorial) he]

theorem overlap_sum (hn : 0 < n) (X R : Point n) (t : ℕ) (hw : 0 ≤ W)
    (h₁ : (R.card:ℝ) * t * W / n ≤ 1) (h₂ : (t:ℝ) * (R.card * t * W / n) ≤ δ) :
    ∑ U ∈ choices X t, W^(U ∩ R).card ≤
      (1+δ)*((n:ℝ)^t/t.factorial) := by
  let x := (R.card:ℝ) * t * W / n
  have hx : 0 ≤ x := by unfold x; positivity
  let A := (n:ℝ)^t/t.factorial
  have ha : 0 ≤ A := by unfold A; positivity
  have hg (U) (hU : U ∈ choices X t) : (U ∩ R).card ∈ range (t+1) := by
    rw [mem_range,Nat.lt_succ_iff,← (mem_choices.mp hU).1]
    exact card_le_card inter_subset_left
  rw [← sum_fiberwise_of_maps_to (g:=fun U => (U ∩ R).card) hg]
  have hrow (u) (hu : u ∈ range (t+1)) :
      ∑ U ∈ (choices X t).filter (fun U => (U ∩ R).card = u), W^(U ∩ R).card ≤ x^u*A := by
    rw [sum_congr rfl (show ∀ U ∈ (choices X t).filter (fun U => (U ∩ R).card = u),
      W^(U ∩ R).card = W^u from fun _ h => congrArg _ (mem_filter.mp h).2),
      sum_const,nsmul_eq_mul]
    have hc := (overlap_count X R t u).trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow R.card u))
    have hd := (Nat.cast_le.mpr hc : (_:ℝ) ≤ _)
    rw [Nat.cast_mul,Nat.cast_pow] at hd
    apply (mul_le_mul_of_nonneg_right hd (show 0 ≤ W^u by positivity)).trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (choose_ratio hn (Nat.le_of_lt_succ (mem_range.mp hu)))
        (show 0 ≤ (R.card:ℝ)^u by positivity)) (show 0 ≤ W^u by positivity)).trans_eq
    unfold x A
    rw [div_pow,div_pow,mul_pow,mul_pow]
    ring
  apply (sum_le_sum hrow).trans
  rw [← sum_mul,sum_range_succ',pow_zero]
  apply mul_le_mul_of_nonneg_right _ ha
  have hh := sum_le_card_nsmul (range t) (fun u => x^(u+1)) x
    (fun u _ => pow_le_of_le_one hx h₁ (Nat.succ_ne_zero u))
  rw [card_range,nsmul_eq_mul] at hh
  rw [add_comm 1]
  exact add_le_add_left (hh.trans h₂) 1

/-- The largest possible saving due to a previous list of extensions. -/
theorem shared_edges (hF : F ⊆ edges n k (X ∪ R)) (hu : Disjoint X U) :
    (fresh k X U ∩ F).card ≤ (X.card+(U ∩ R).card).choose k - X.card.choose k := by
  rw [← fresh_card k (hu.mono_right (inter_subset_left (s₂:=R)))]
  apply card_le_card
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  obtain ⟨hs,hx⟩ := mem_fresh.mp h₁
  have hr := (mem_filter.mp (hF h₂)).2
  apply mem_fresh.mpr
  refine ⟨?_,hx⟩
  intro v hv
  by_cases h : v ∈ X
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_inter.mpr ⟨(mem_union.mp (hs hv)).resolve_left h,
    (mem_union.mp (hr hv)).resolve_left h⟩)

def Secant (k i t : ℕ) (W : ℝ) : Prop :=
  ∀ u ≤ t, (2:ℝ)^((i+u).choose k - i.choose k) ≤ W^u

def fee (F : Graph n k) := 1/(2:ℝ)^F.card

theorem fee_pos (F : Graph n k) : 0 < fee F := by unfold fee; positivity

theorem fee_union (F G : Graph n k) :
    fee (F ∪ G) = fee F * (2:ℝ)^(G ∩ F).card * fee G := by
  have hc := card_union_add_card_inter F G
  rw [inter_comm] at hc
  have he := congrArg (fun a : ℕ => (2:ℝ)^a) hc
  simp only [pow_add] at he
  unfold fee
  field_simp
  linarith

theorem overlapping (hF : F ⊆ edges n k (X ∪ R)) (hu : U ∈ choices X t)
    (hs : Secant k X.card t W) :
    fee (F ∪ fresh k X U) ≤
      fee F * W^(U ∩ R).card / 2^((X.card+t).choose k - X.card.choose k) := by
  obtain ⟨ht,hd⟩ := mem_choices.mp hu
  have hi : (U ∩ R).card ≤ t := (card_le_card inter_subset_left).trans ht.le
  have he := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (shared_edges hF hd)).trans
    (hs _ hi)
  rw [fee_union,show fee (fresh k X U) = 1/(2:ℝ)^(fresh k X U).card from rfl,fresh_card _ hd,ht,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (fee_pos _).le) (by positivity)

structure Sparse (n k i t b : ℕ) (W δ : ℝ) : Prop where
  size : 0 < n
  nonneg : 0 ≤ W
  err : 0 ≤ δ
  secant : Secant k i t W
  base : (b:ℝ)*t*t*W/n ≤ 1
  small : (t:ℝ)*((b:ℝ)*t*t*W/n) ≤ δ

theorem sum_overlapping {b : ℕ} (hs : Sparse n k X.card t b W δ)
    (hF : F ⊆ edges n k (X ∪ R)) (hr : R.card ≤ b*t) :
    ∑ U ∈ choices X t, fee (F ∪ fresh k X U) ≤
      fee F * ((1+δ)*ideal n k X.card t) := by
  have hw := hs.nonneg
  have he : (R.card:ℝ)*t*W/n ≤ (b:ℝ)*t*t*W/n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity))
      hw) (by positivity)
  have ho := overlap_sum hs.size X R t hw (he.trans hs.base)
    ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans hs.small)
  apply (sum_le_sum fun U hu => overlapping hF hu hs.secant).trans
  rw [← sum_div,← mul_sum]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ho (fee_pos _).le)
    (show 0 ≤ (2:ℝ)^((X.card+t).choose k - X.card.choose k) by positivity)).trans_eq
  unfold ideal Extensions.volume
  ring

end
end Typical.Moments
