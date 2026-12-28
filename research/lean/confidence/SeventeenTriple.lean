import SeventeenChoice

/-!
# Complementary triples on six labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

def block3 (W : Finset V) (f : I → Finset V) (Q A : Finset I) :=
  (living W f Q).filter fun v => omissions f Q v = A

theorem SixChoice.triple_pool (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 3) :
    extra W w f Q A < 7/6 := by
  have h := a.bad.fam.three_strict ho (a.bad.separated.sub (ha.sub.1.trans a.row.sub.1)) he.ge
  linarith only [a.cheap,h,left_drop (W:=W) (w:=w) (T:=T) ha (le_refl _)]

theorem SixChoice.opposite (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 3) :
    RowAt f Q (Q \ A) := by
  by_contra h
  have hh := a.bad.fam.cover ha (b:=2) (by
    intro R hr hd
    have hs : R ⊆ Q \ A := fun i hi => mem_sdiff.mpr
      ⟨hr.sub.1 hi,fun hm => disjoint_left.mp hd hm hi⟩
    have ht : R.card < (Q \ A).card := card_lt_card ⟨hs,
      fun hm => h (Subset.antisymm hs hm ▸ hr)⟩
    rw [card_sdiff_of_subset ha.sub.1,a.size,he] at ht
    exact_mod_cast Nat.le_of_lt_succ ht)
  rw [a.size,he] at hh
  push_cast at hh
  linarith only [hh,a.triple_pool ho ha he]

theorem SixChoice.block_mass (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 3) :
    2/3 < mass w (block3 W f Q A) := by
  have hb := a.opposite ho ha he
  have hc : (Q \ A).card = 3 := by rw [card_sdiff_of_subset ha.sub.1,a.size,he]
  let U := pool W f Q (Q \ A)
  have h : (A.card:ℝ) ≤ 2 * mass w U + mass w (U.filter fun v => omissions f Q v = A) := by
    refine (a.bad.fam.count hb ha.sub.1 disjoint_sdiff_self_left).trans ?_
    rw [mass,mass,sum_filter,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    next hv' =>
      rw [hv',inter_self,he]
      push_cast
      linarith
    next hv' =>
      obtain ⟨hr,hd⟩ := hb.neighbor hv
      have hs : omissions f Q v ⊆ A := fun j hj => by_contra fun hn =>
        disjoint_left.mp hd (mem_sdiff.mpr ⟨hr.sub.1 hj,hn⟩) hj
      have ht := card_lt_card (show omissions f Q v ⊂ A from
        ⟨hs,fun hu => hv' (Subset.antisymm hs hu)⟩)
      have h₂ : ((A ∩ omissions f Q v).card:ℝ) ≤ 2 := by
        exact_mod_cast (card_le_card inter_subset_right).trans (by omega : (omissions f Q v).card ≤ 2)
      linarith only [mul_le_mul_of_nonneg_left h₂ (a.bad.fam.pos v)]
  have h₁ : mass w U < 7/6 := a.triple_pool ho hb hc
  have h₂ := a.bad.fam.mono (show U.filter (fun v => omissions f Q v = A) ⊆
      block3 W f Q A from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,(hb.neighbor hv).1⟩,hv'⟩)
  rw [he] at h
  push_cast at h
  linarith only [h,h₁,h₂]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
