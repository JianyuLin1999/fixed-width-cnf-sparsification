import ShallowProject
import ShallowCheap

/-!
# Balancing singleton charges across all directions
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


omit [DecidableEq B] in
theorem Layout.load (hn : Layout R s m) (hs : 1 ≤ s) (hne : S.Nonempty)
    (hq : 0 < q) (hu : q ≤ 1) (hm : m*q^s = q) :
    ((univ.filter fun i => S ⊆ site (R i)).card:ℝ)*localFee q s S ≤ q^S.card := by
  by_cases h : 1 < S.card
  · have hx : (univ.filter fun i => S ⊆ site (R i)).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      by_contra he
      exact h.not_ge ((card_le_card (subset_inter
        (mem_filter.mp hi).2 (mem_filter.mp hj).2)).trans (hn.2.1 i j he))
    refine (mul_le_of_le_one_left (by unfold localFee; positivity)
      (show ((univ.filter fun i => S ⊆ site (R i)).card : ℝ) ≤ 1 by exact_mod_cast hx)).trans ?_
    exact pow_le_pow_of_le_one hq.le hu (le_max_left ..)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr hne; omega)
  simp only [singleton_subset_iff,hn.2.2,localFee,card_singleton,max_eq_right hs,pow_one,hm,le_refl]

omit [DecidableEq B] in
theorem Layout.join (hn : Layout R s m) (hs : 1 ≤ s) (hne : ∀ S ∈ C, S.Nonempty)
    (hq : 0 < q) (hu : q ≤ 1) (hm : m*q^s = q) :
    ∑ i, charge (R i) C q s ≤ bill q C := by
  simp only [charge,localTests,sum_filter,bill_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro S ht
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact hn.load hs (hne _ ht) hq hu hm

variable [Fintype V]

theorem Layout.floor (hn : Layout R s m) (hs : 1 ≤ s) (hH : rich H k l univ)
    (hq : 0 < q) (hu : q ≤ 1) (hm : m*q^s = q) (hl : q^s ≤ l*(q^s)^k) :
    Heavy q (q*Fintype.card V/(2*s)) (allRows R H) := by
  intro C hc
  have hh (i : J) (_ : i ∈ univ) :
      ((site (R i)).card : ℝ)*q^s ≤ 2*s*charge (R i) C q s := by
    have ht := (hn.1 i).row_price hH (fun S h => (hc.2 S h).1)
      (fun G h => hc.1 _ (all_mem.mpr ⟨i,mem_image.mpr ⟨G,h,rfl⟩⟩)) hq hu hl
    rw [(hn.1 i).count,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) s)]
  have h := sum_le_sum hh
  rw [←sum_mul,hn.total,mul_assoc,hm,←mul_sum] at h
  have ht := hn.join hs (fun S h => (hc.2 S h).1) hq hu hm
  have hs' : 0 < s := hs
  rw [div_le_iff₀ (by positivity),mul_comm q,mul_comm (bill q C)]
  exact h.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end
end Flagship.Containers.Routing.Traces.Rows
