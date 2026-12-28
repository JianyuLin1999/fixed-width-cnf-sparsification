import QuadAxesPacking

/-!
# The incidence budget permits at most four axes
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B C X Y : Finset I}

theorem QuadLow.pay (a : QuadLow W w f T Q) :
    (quadAll f Q).card * (8:ℝ) ≤ ∑ v ∈ living W f Q, w v *
      (((octMiss (quadAll f Q) (omissions f Q v)).card * (omissions f Q v).card : ℕ) : ℝ) := by
  let R := omissions f Q
  calc
    _ = ∑ _A ∈ quadAll f Q, (8:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ A ∈ quadAll f Q, ∑ v ∈ (living W f Q).filter (fun v => Disjoint A (R v)),
        w v * ((R v).card:ℝ) := by
      refine sum_le_sum fun A ha => ?_
      obtain ⟨ha,he⟩ := mem_quadAll.mp ha
      have hh := a.fam.count ha (Q:=Q \ A) sdiff_subset disjoint_sdiff_self_right
      rw [card_sdiff_of_subset ha.sub.1,a.size,he] at hh
      norm_num at hh
      refine hh.trans (le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card inter_subset_right)) (a.fam.pos v)) ?_)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ =>
        mul_nonneg (a.fam.pos v) (Nat.cast_nonneg _))
      intro v hv
      obtain ⟨hr,hd⟩ := ha.neighbor hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hr⟩,hd⟩
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      simp only [octMiss,R,Nat.cast_mul]
      ring

theorem QuadLow.tariff (a : QuadLow W w f T Q) (hr : RowAt f Q R)
    (hn : 10 ≤ (quadAll f Q).card) :
    10 * ((octMiss (quadAll f Q) R).card * R.card) ≤ (quadAll f Q).card * (16 - R.card) := by
  rcases a.small R hr with h|h
  · by_cases ht : R.card ≤ 2
    · obtain ⟨i,hi⟩ := hr.ne
      have hs : octMiss (quadAll f Q) R ⊆ octAway (quadAll f Q) i :=
        fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
          fun h' => disjoint_left.mp (mem_filter.mp h).2 h' hi⟩
      have hu := a.balance (hr.sub.1 hi)
      have hx := card_le_card hs
      have hh := Nat.mul_le_mul_right (octMiss (quadAll f Q) R).card ht
      rw [mul_comm R.card,mul_comm 2] at hh
      have := Nat.mul_le_mul_left (quadAll f Q).card (show 14 ≤ 16 - R.card by omega)
      omega
    have hx := Nat.mul_le_mul (a.limit_three hr (by omega)) h
    have := Nat.mul_le_mul hn (show 12 ≤ 16 - R.card by omega)
    omega
  have hs : octMiss (quadAll f Q) R ⊆ {Q \ R} := by
    intro A ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨ha,he⟩ := mem_quadAll.mp ha
    refine mem_singleton.mpr (eq_of_subset_of_card_le
      (fun _ hi => mem_sdiff.mpr ⟨ha.sub.1 hi,disjoint_left.mp hd hi⟩) ?_)
    rw [card_sdiff_of_subset hr.sub.1,a.size,h,he]
  have := card_le_card hs
  rw [card_singleton] at this
  rw [h]
  omega

theorem QuadLow.axis_count (a : QuadLow W w f T Q) : (quadAll f Q).card = 8 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by rw [a.size];decide)
  have hh := a.balance hi
  have hl := a.lower
  by_contra! h
  have hn : 10 ≤ (quadAll f Q).card := by omega
  have ht := a.fam.marker_cost Q
  rw [a.size] at ht
  push_cast at ht
  have hs : 10 * ((quadAll f Q).card * (8:ℝ)) ≤
      (quadAll f Q).card * (16 * left W w f T Q) := by
    refine (mul_le_mul_of_nonneg_left a.pay (by norm_num : (0:ℝ) ≤ 10)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [mul_left_comm,mul_left_comm (↑(quadAll f Q).card:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (a.fam.pos v)
    have hu := Nat.cast_le (α:=ℝ) |>.mpr (a.tariff (mem_filter.mp hv).2 hn)
    rw [Nat.cast_mul,Nat.cast_mul (quadAll f Q).card] at hu
    exact_mod_cast hu
  have hp : (0:ℝ) < (quadAll f Q).card := by exact_mod_cast (show 0 < (quadAll f Q).card by omega)
  linarith only [hs,mul_lt_mul_of_pos_left a.low hp,hp]

theorem QuadLow.cube (a : QuadLow W w f T Q) : QuadCube f Q (quadAll f Q) :=
  ⟨a.size,a.axis_count,fun _ h => mem_quadAll.mp h,a.compl,a.distinguish⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
