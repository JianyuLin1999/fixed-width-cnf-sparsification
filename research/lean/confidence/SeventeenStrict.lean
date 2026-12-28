import TraceRarePrice
import SplitWidthGraph

/-!
# Strict lower prices for three and six labels in a focused family
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q : Finset I} {m : ℕ}

/-- Singleton rows make the omitted sets pairwise disjoint. Each has
weight strictly above one by separation. -/
theorem rareRows.one_strict (h : rareRows W f J 1) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f J) (hp : 1 < J.card) :
    (J.card : ℝ) - 1 < left W w f T J := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hp
  let L := living W f J
  let α := mass w (L \ f j)
  have hα : 1 < α := by
    refine (hs i hi j hj hij).trans_le (a.mono ?_)
    intro v hv
    obtain ⟨hvi,hvj⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(ho i).1 hvi,⟨filter_subset _ _,
      fun ht => (mem_omissions.mp (ht hi)).2 hvi⟩,
      ⟨j,mem_omissions.mpr ⟨hj,hvj⟩⟩,v,rfl⟩,hvj⟩
  have eq (k) (hk : k ∈ J) : mass w (L \ f k) = α :=
    add_right_cancel ((joint_omitted ho hk).trans (joint_omitted ho hj).symm)
  have hsum : (J.card : ℝ) * α ≤ mass w L := by
    calc
      _ = ∑ k ∈ J, mass w (L \ f k) := by rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
      _ ≤ mass w L := by
        rw [incidences (Subset.rfl : J ⊆ J),mass]
        refine sum_le_sum fun v hv => mul_le_of_le_one_right (a.pos v) ?_
        exact_mod_cast (card_le_card inter_subset_right).trans (h v hv)
  have hh : α + left W w f T J = mass w L := joint_omitted ho hj
  have hn : (1 : ℝ) < J.card := by exact_mod_cast hp
  linarith only [hsum,hh,mul_pos (sub_pos.mpr hn) (sub_pos.mpr hα)]

theorem Family.three_strict (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f J) (hp : 3 ≤ J.card) : 2 < left W w f T J := by
  by_contra! hu
  have h : rareRows W f J 1 := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    exact a.cut_base (hs.sub hr.sub.1) (by linarith only [a.price_drop hr,hu])
  have hn : (3:ℝ) ≤ J.card := by exact_mod_cast hp
  linarith only [h.one_strict a ho hs (by omega),hn,hu]

/-- At price at most three each row has at most two labels. A two-label
row has price above one, so its pool pays for fewer than four further
labels. -/
theorem Family.six_separated (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f J) (hp : 6 ≤ J.card) : 3 < left W w f T J := by
  by_contra! hu
  have hn : (6:ℝ) ≤ J.card := by exact_mod_cast hp
  by_cases ht : rareRows W f J 1
  · linarith only [ht.one_strict a ho hs (by omega),hn,hu]
  have h : rareRows W f J 2 := by
    intro v hv
    have hr := (mem_filter.mp hv).2
    by_contra! hbig
    have h₁ := a.three_strict ho (hs.sub hr.sub.1) hbig
    linarith only [a.price_drop hr,h₁,hu]
  unfold rareRows at ht
  push Not at ht
  obtain ⟨v,hv,hv'⟩ := ht
  have hr := (mem_filter.mp hv).2
  have h₁ : 1 < left W w f T (omissions f J v) :=
    lt_of_not_ge fun he => hv'.not_ge (a.cut_base (hs.sub hr.sub.1) he)
  have h₂ : ((omissions f J v).card:ℝ) ≤ 2 := by exact_mod_cast h v hv
  have hh := h.pool a ho hr
  push_cast at hh
  linarith only [hn,h₁,h₂,hh,left_drop (T:=T) (w:=w) (W:=W) hr (le_refl _),hu]

theorem Failure.six_strict (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hs : P ⊆ J) (hp : 6 ≤ P.card) : 3 < left W w f T P :=
  (of_optima hw hr hc a.fam.inj ho).six_separated ho (a.separated.sub hs) hp

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
