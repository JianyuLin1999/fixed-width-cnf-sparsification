import SeventeenCommon

/-!
# A six-row of maximum pool weight
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

structure SixChoice (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ)
    (J Q : Finset I) : Prop where
  bad : Failure W w f T J 4
  n : J.card = 17
  low : left W w f T J < 5
  bound : ∀ R, RowAt f J R → R.card ≤ 6
  row : RowAt f J Q
  size : Q.card = 6
  high : ∀ R, RowAt f J R → R.card = 6 → extra W w f J R ≤ extra W w f J Q

theorem Failure.choose_six (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5)
    (hu : ∀ R, RowAt f J R → R.card ≤ 6) : ∃ Q, SixChoice W w f T J Q := by
  let D := J.powerset.filter fun R => RowAt f J R ∧ R.card = 6
  obtain ⟨v,hv,hb⟩ := a.above_third ho
  have hp := (mem_filter.mp hv).2
  have hs := hu _ hp
  have hd : D.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr hp.sub.1,hp,by omega⟩⟩
  obtain ⟨Q,hq,hey⟩ := exists_max_image D (extra W w f J) hd
  obtain ⟨_,hr,he⟩ := mem_filter.mp hq
  exact ⟨Q,a,hn,hz,hu,hr,he,fun R hR heR =>
    hey R (mem_filter.mpr ⟨mem_powerset.mpr hR.sub.1,hR,heR⟩)⟩

theorem SixChoice.cost (a : SixChoice W w f T J Q) :
    11/6 ≤ extra W w f J Q := by
  have h := a.bad.fam.cover a.row (b:=6) (fun R hr _ => by exact_mod_cast a.bound R hr)
  rw [a.size,a.n] at h
  push_cast at h
  linarith only [h]

theorem SixChoice.cheap (a : SixChoice W w f T J Q) :
    left W w f T Q < 19/6 := by
  linarith only [a.low,left_drop (T:=T) a.row a.cost]

theorem SixChoice.gap (a : SixChoice W w f T J Q) :
    left W w f T Q - 3 < 2 - extra W w f J Q := by
  linarith only [a.low,left_drop (T:=T) (w:=w) (W:=W) a.row (le_refl _)]

theorem SixChoice.outside (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (hk : k ∈ J \ Q) :
    ∃ P, RowAt f J P ∧ Disjoint Q P ∧ P.card = 6 ∧ k ∉ P := by
  by_contra! h
  have hh := a.bad.fam.row_test a.row ((erase_subset k (J \ Q)).trans sdiff_subset)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_of_mem_erase h')).2 h) (k:=5) (by
      intro R hr hd
      have hs : (J \ Q).erase k ∩ R ⊆ R := inter_subset_right
      have he := a.bound _ hr
      by_contra! hb
      have ht := card_le_card hs
      have hm := h R hr hd (by omega)
      have hu := eq_of_subset_of_card_le hs (by omega)
      exact (mem_erase.mp (mem_inter.mp (hu.symm ▸ hm)).1).1 rfl)
  rw [card_erase_of_mem hk,card_sdiff_of_subset a.row.sub.1,a.size,a.n] at hh
  norm_num at hh
  have h₁ := a.bad.fam.six_separated ho (a.bad.separated.sub a.row.sub.1) a.size.ge
  linarith only [a.gap,h₁,hh]

theorem SixChoice.through_all (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (hk : k ∈ J \ Q) (hi : i ∈ Q) :
    2 - extra W w f J Q ≤ mass w ((living W f Q \ f k) \ f i) := by
  obtain ⟨P,hp,hd,he,hn⟩ := a.outside ho hk
  exact (sub_le_sub_left (a.high _ hp he) _).trans
    (a.bad.through_mass a.n hp a.row (by rw [a.size]; decide) hd.symm
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun h =>
        (mem_union.mp h).elim hn (mem_sdiff.mp hk).2⟩) hi)

theorem SixChoice.omit_bound (a : SixChoice W w f T J Q) (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ Q) : mass w (living W f Q \ f i) < 30/11 := by
  let L := living W f J
  let α := mass w (L \ f i)
  have eq (k) (hk : k ∈ J) : mass w (L \ f k) = α :=
    add_right_cancel ((joint_omitted ho hk).trans (joint_omitted ho (a.row.sub.1 hi)).symm)
  have hh : (J.card:ℝ) * α ≤ 6 * mass w L := by
    calc
      _ = ∑ k ∈ J, mass w (L \ f k) := by rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
      _ ≤ 6 * mass w L := by
        rw [incidences (Subset.rfl : J ⊆ J),mul_comm,mass,sum_mul]
        refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.bad.fam.pos v)
        exact_mod_cast (card_le_card inter_subset_right).trans (a.bound _ (mem_filter.mp hv).2)
  have he : α + left W w f T J = mass w L := joint_omitted ho (a.row.sub.1 hi)
  rw [a.n,←he] at hh
  push_cast at hh
  have hl : α < 30/11 := by linarith only [a.low,hh]
  exact lt_of_le_of_lt (a.bad.fam.mono (sdiff_subset_sdiff (living_sub a.row.sub.1) Subset.rfl)) hl

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
