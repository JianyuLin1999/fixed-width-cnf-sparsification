import SeventeenGridSlack

/-!
# An upper bound for the internal mass extended through an outside label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

/-- Since each trace meets A at most once, the omitted masses at A
count each vertex outside Y at most once. -/
theorem account (h : Family W w f T) (hw : ∀ v, 0 < w v)
    (ha : A ⊆ Q) (he : A.card = 3)
    (hz : ∀ i ∈ A, ∀ j ∈ A, link w U f i j = 0)
    (hb : ∀ i ∈ Q, mass w (U \ f i) = β) (hy : Y ⊆ U) :
    mass w Y + 3*β ≤ mass w U + ∑ i ∈ A, mass w (Y \ f i) := by
  have hx : ∑ i ∈ A, mass w ((U \ Y) \ f i) ≤ mass w (U \ Y) := by
    rw [omit_count]
    refine sum_le_sum fun v hv => mul_le_of_le_one_right (h.pos v) ?_
    have hu : (omissions f A v).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hi,hi'⟩ := mem_omissions.mp hi
      obtain ⟨hj,hj'⟩ := mem_omissions.mp hj
      exact left_unique hw hz v (mem_sdiff.mp hv).1 i hi j hj hi' hj'
    exact_mod_cast hu
  have hp (i) (hi : i ∈ A) : mass w ((U \ Y) \ f i) = β - mass w (Y \ f i) := by
    rw [←hb i (ha hi),show (U \ Y) \ f i = (U \ f i) \ (Y \ f i) by ext; simp; tauto]
    exact sum_sdiff_eq_sub (sdiff_subset_sdiff hy Subset.rfl)
  rw [sum_congr rfl hp,sum_sub_distrib,sum_const,nsmul_eq_mul,he] at hx
  push_cast at hx
  have hh : mass w (U \ Y) + mass w Y = mass w U := sum_sdiff hy
  linarith only [hx,hh]

theorem through (h : Family W w f T) (hw : ∀ v, 0 < w v)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Q ⊆ J) (hk : k ∈ J)
    (hd : Separated w f Q) (he : Q.card = 6)
    (hm : ∀ S, RowAt f Q S → S.card ≤ 2)
    (hp : left W w f T Q < 19/6)
    (hb : ∀ i ∈ Q, mass w (living W f Q \ f i) = β)
    (hu : mass w (living W f Q) = β + left W w f T Q)
    (hy : ∀ j ∈ Q, ∃ v ∈ living W f Q \ f k, v ∉ f j) :
    mass w (living W f Q \ f k) < (β-1) + 1/3 := by
  let U := living W f Q
  let Y := U \ f k
  let t := link w U f
  have hq := link_budget h ho he hm hd hp hb hu
  obtain ⟨A,ha,hea,hza,hzb⟩ := hq.parts
  let B := Q \ A
  have hs' : B ⊆ Q := sdiff_subset
  have hbe : B.card = 3 := by unfold B; rw [card_sdiff_of_subset ha,he,hea]
  obtain ⟨i,hi,hi'⟩ := two_good (Y:=Y) hw sdiff_subset hza hea hbe
    (fun j hj => hy j (hs' hj))
  have h₁ : (∑ i ∈ A, mass w (Y \ f i)) + total t A B ≤
      ((β-1) + β) + 2 * (3*(β-1)) := by
    rw [total,←sum_add_distrib,←add_sum_erase A _ hi]
    refine add_le_add (exceptional h hw ho hs hk hi ha hea hza hm (hb i (ha hi)) hy) ?_
    calc
      _ ≤ ∑ _x ∈ A.erase i, 3*(β-1) := by
        refine sum_le_sum fun x hx => ?_
        have hx' := mem_of_mem_erase hx
        exact ordinary h ho hs hk (ha hx') (fun hh => (mem_sdiff.mp hh).2 hx')
          (hb x (ha hx')) hq hm hs' hbe (hi' x hx)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,hea];norm_num
  have h₂ : total t A B = 6*β - mass w U := by
    have hv := (link_total (U:=U) h he (fun v hv =>
      ⟨card_pos.mpr (mem_filter.mp hv).2.ne,hm _ (mem_filter.mp hv).2⟩) hb).1
    have hz₁ : total t A A = 0 := sum_eq_zero fun x hx => sum_eq_zero (hza x hx)
    have hz₂ : total t B B = 0 := sum_eq_zero fun x hx => sum_eq_zero (hzb x hx)
    linarith only [hv,hq.split ha,hz₁,hz₂]
  have h₃ := account (U:=U) (Y:=Y) h hw ha hea hza hb sdiff_subset
  change mass w Y < _
  linarith only [h₁,h₂,h₃,hp,hu]

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
