import SixCrossing

/-!
# Distributing demands on both sides of a partition
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem commute {ι : Type*} (D : Finset ι) (g : ι → Finset I → ℝ) :
    ∑ i ∈ D, a.bill A (g i) = a.bill A (fun R => ∑ i ∈ D, g i R) := by
  simp only [bill,mul_sum]
  exact sum_comm

theorem allocate {ι : Type*} (D : Finset ι) (s b : ι → Finset I)
    (hs : ∀ i ∈ D, a.row A (s i)) (hb : ∀ i ∈ D, b i ⊆ A \ s i)
    {n : ℕ} (hn : 0 < n) (he : ∀ i ∈ D, (b i).card = n)
    (hc : ∀ R, a.row A R →
      (∑ i ∈ D, if Disjoint (s i) R then (b i ∩ R).card else 0) ≤ n) :
    (D.card:ℝ) ≤ a.β A + a.z A := by
  have hd (i) (hi : i ∈ D) : (n:ℝ) ≤ a.bill A
      (fun R => mark (Disjoint (s i) R) * (b i ∩ R).card) := by
    rw [← he i hi]
    exact a.demand (hs i hi) ((hb _ hi).trans sdiff_subset)
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb _ hi h')).2 h)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  rw [mul_comm (n:ℝ),← nsmul_eq_mul,← sum_const,a.total,a.times]
  refine (sum_le_sum hd).trans ?_
  rw [a.commute]
  apply a.less
  intro R hr
  rw [mul_one]
  have h := Nat.cast_le (α:=ℝ) |>.mpr (hc R hr)
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mark,ite_mul,one_mul,zero_mul] using h

theorem eight_weight (hh : H ⊆ a.J) (he : H.card = 8) (hz : a.z H < 7/2) :
    6 ≤ a.β H + a.z H := by
  obtain ⟨D,d,c,_⟩ := a.cube hh he hz
  have pay (R) (hr : a.row H R) :
      (∑ A ∈ D, if Disjoint A R then ((H \ A) ∩ R).card else 0) ≤ 4 := by
    have hn := c.avoid (E:=octMiss D R) (filter_subset _ _) hr.sub.1 hr.ne
      (fun _ h => (mem_filter.mp h).2)
    have h₄ := (a.oct hh he hz).small R hr
    rw [← sum_filter]
    refine (sum_le_sum (fun A (_ : A ∈ octMiss D R) => card_le_card
      (inter_subset_right : (H \ A) ∩ R ⊆ R))).trans ?_
    rw [sum_const,smul_eq_mul]
    generalize (octMiss D R).card = s at *
    obtain ⟨h₁,h₂⟩ := hn
    interval_cases s <;> norm_num at h₂ ⊢ <;> omega
  have h := a.allocate D id (fun S => H \ S) (fun _ h => (d.half _ h).1)
    (fun _ _ => Subset.rfl) (n:=4) (by decide) (fun S hs => by
      rw [card_sdiff_of_subset (d.half _ hs).1.sub.1,he,(d.half _ hs).2]) pay
  simpa [d.size] using h

/-! ## Six units of active weight on seven labels -/

open Seven

def tips : Fin 6 → Finset (Fin 7) :=
  ![{2,4},{1,4},{1,2},{3,5},{3,6},{5,6}]

def tipCount (R : Finset (Fin 7)) : ℕ :=
  ∑ i : Fin 6, if Disjoint (side (Seven.opposite i)) R then (tips i ∩ R).card else 0

set_option maxHeartbeats 2000000 in
theorem tip_count (S : Finset (Fin 7)) (hn : S.Nonempty)
    (h : S.card ≤ 2 ∨ ∃ i, S = side i) : tipCount S ≤ 2 := by
  rcases h with h|⟨i,rfl⟩
  · have test : ∀ i j : Fin 7, tipCount {i,j} ≤ 2 := by decide
    have h' := card_pos.mpr hn
    by_cases he : S.card = 2
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp he
      exact test i j
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    simpa using test i i
  exact (show ∀ i, tipCount (side i) ≤ 2 by decide) i

theorem seven (hh : H ⊆ a.J) (he : H.card = 7) (hz : a.z H < 7/2) :
    Seven a.W a.w a.f a.T H :=
  a.fam.quad_seven_model a.opt (a.focus.separated.sub hh) he hz

theorem seven_weight (hh : H ⊆ a.J) (he : H.card = 7) (hz : a.z H < 7/2) :
    6 ≤ a.β H + a.z H := by
  obtain ⟨g,b⟩ := (a.seven hh he hz).model a.opt
  let s (i : Fin 6) := (side (Seven.opposite i)).image g
  let m (i : Fin 6) := (tips i).image g
  have sub (i) (_ : i ∈ univ) : m i ⊆ H \ s i := by
    unfold m s
    rw [← b.image,← image_sdiff _ _ b.inj]
    exact image_mono g ((show ∀ i, tips i ⊆ univ \ side (Seven.opposite i) by decide) i)
  have cap (R) (hr : a.row H R) :
      (∑ i ∈ univ, if Disjoint (s i) R then (m i ∩ R).card else 0) ≤ 2 := by
    obtain ⟨S,rfl⟩ := b.pull hr.sub.1
    have hl : S.card ≤ 2 ∨ ∃ i, S = side i := by
      by_cases h : S.card ≤ 2
      · exact Or.inl h
      obtain ⟨i,hi⟩ := b.cover _ hr (by rw [card_image_of_injective _ b.inj];omega)
      exact Or.inr ⟨i,image_injective b.inj hi.symm⟩
    have hu := tip_count S (by simpa using hr.ne) hl
    unfold s m
    simpa only [disjoint_iff_inter_eq_empty,← image_inter _ _ b.inj,
      card_image_of_injective _ b.inj,image_eq_empty,tipCount] using hu
  have h := a.allocate univ s m (fun _ _ => b.rows _) sub (n:=2) (by decide) (fun i _ => by
    unfold m
    rw [card_image_of_injective _ b.inj]
    exact (show ∀ i, (tips i).card = 2 by decide) i) cap
  simpa using h

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
