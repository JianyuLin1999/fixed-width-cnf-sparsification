import QuadAxesMiss

/-!
# The sixteen labels form a four-dimensional cube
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

theorem QuadLow.shape (a : QuadLow W w f T Q) (R) (hr : RowAt f Q R) :
    (R ∈ quadAll f Q ∨ R.card ≤ 4 ∧ 2 ≤ (octMiss (quadAll f Q) R).card) ∧
      16 ≤ R.card * 2 ^ (octMiss (quadAll f Q) R).card := by
  rcases a.small R hr with hs|he
  · obtain ⟨A,ha,h⟩ := a.container hr hs
    obtain ⟨D,d,c⟩ := a.local_axes ha
    obtain ⟨ha₀,h₁⟩ := mem_quadAll.mp ha
    have hh : RowAt f A R := by
      obtain ⟨v,hv⟩ := hr.witness
      refine ⟨⟨h,fun t => ?_⟩,hr.ne,v,?_⟩
      · have := card_le_card t
        omega
      rw [omissions_inside ha₀.sub.1,hv,inter_eq_right.mpr h]
    obtain ⟨ht,hp⟩ := d.miss_power (a.oct ha₀ h₁) c hh
    have hm := a.raise_missing ha d hh
    refine ⟨Or.inr ⟨hs,by omega⟩,?_⟩
    have hx := Nat.mul_le_mul_left R.card (Nat.pow_le_pow_right (n:=2) (by decide) hm)
    rw [pow_succ,←mul_assoc] at hx
    omega
  have ha := mem_quadAll.mpr ⟨hr,he⟩
  have ht : Q \ R ∈ octMiss (quadAll f Q) R :=
    mem_filter.mpr ⟨a.compl R ha,disjoint_sdiff_self_right.symm⟩
  have hm : 1 ≤ (octMiss (quadAll f Q) R).card := card_pos.mpr ⟨_,ht⟩
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) hm
  refine ⟨Or.inl ha,?_⟩
  rw [he]
  omega

/-- At price below 9/2, excluding traces of size five to seven forces
four complementary axes and each smaller trace fills its entire face. -/
theorem Family.quad_axes (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f Q) (he : Q.card = 16) (hz : left W w f T Q < 9/2)
    (ht : ∀ R, RowAt f Q R → R.card ≤ 4 ∨ R.card = 8) :
    ∃ K, QuadCube f Q K ∧ ∀ R, RowAt f Q R →
      (R ∈ K ∨ R.card ≤ 4 ∧ 2 ≤ (octMiss K R).card) ∧ 16 ≤ R.card * 2^(octMiss K R).card := by
  have h : QuadLow W w f T Q := ⟨a,he,hz,ht,
    fun _ h => a.three_strict ho (hs.sub h),hs,fun i => (ho i).1⟩
  exact ⟨_,h.cube,h.shape⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
