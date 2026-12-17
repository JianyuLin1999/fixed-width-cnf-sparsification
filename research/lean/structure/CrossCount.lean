import CrossSplit
import MarkedReport

/-!
# Count only the nonempty companion lists on the pivotal core
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


def marked (H : Graph V) (Z : Finset V) :=
  ((core H Z).powerset.erase ∅).filter (Clash H)

theorem special (hb : Based H W) (ha : 0 < a) (q : ℝ) :
    law W a (fun X => okay H X * bill q (extra H X)) =
      law W a (fun Z => bill (q/odds a) (marked H Z)) := by
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have h := transport hb (odds a) (fun F => if Clash H F then (q/odds a)^F.card else 0)
  simp only [mul_ite,mul_zero,←mul_pow,mul_div_cancel₀ _ hw.ne'] at h
  simp only [law,extra,marked,bill_sum,sum_filter,h]

theorem possible (Z : Finset V) (hs : Sparse H d) :
    ∃ L : V → Finset V, (∀ v, (L v).card ≤ d) ∧
      ∀ S ∈ marked H Z, ∃ v ∈ core H Z, insert v (S.erase v) = S ∧
        S.erase v ∈ (L v).powerset.erase ∅ := by
  by_cases hz : Legal H Z
  · have hc : core H Z = ∅ := by ext; simp [core,hz]
    exact ⟨fun _ => ∅,by simp,by simp [marked,hc]⟩
  unfold Legal at hz
  push Not at hz
  obtain ⟨C,hc,hh⟩ := hz
  obtain ⟨L,hl,hL⟩ := hs C hc
  refine ⟨L,hl,?_⟩
  intro S hS
  obtain ⟨hm,h⟩ := mem_filter.mp hS
  have hin := mem_powerset.mp (mem_erase.mp hm).2
  have h0 : core H Z ⊆ C := fun v hv => (mem_filter.mp hv).2.2 C hc hh
  obtain ⟨v,hv,hv'⟩ := hL S (hin.trans h0) h
  refine ⟨v,hin hv,insert_erase hv,mem_erase.mpr ⟨?_,mem_powerset.mpr hv'⟩⟩
  rw [←nonempty_iff_ne_empty,←card_pos,card_erase_of_mem hv]
  exact Nat.sub_pos_of_lt h.1

theorem small_binomial (hx : 0 ≤ x) (hk : (k:ℝ)*x ≤ 1/4) :
    (1+x)^k-1 ≤ 1/3 := by
  have hp : 1+x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hc := pow_le_pow_left₀ (by linarith : 0 ≤ 1+x) hp k
  rw [←Real.exp_nat_mul] at hc
  have he := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  linarith [hc.trans ((Real.exp_le_exp.mpr hk).trans he)]

theorem count (hs : Sparse H d) (hx : 0 ≤ x) (hd : (d:ℝ)*x ≤ 1/4) (Z : Finset V) :
    bill x (marked H Z) ≤ x/3 * (core H Z).card := by
  obtain ⟨L,hl,hL⟩ := possible Z hs
  rw [bill_sum]
  have h := pay_by_decoding (marked H Z)
    ((core H Z).sigma fun v => (L v).powerset.erase ∅) (fun S => x^S.card)
    (fun p => x * x^p.2.card) (fun p => insert p.1 p.2)
    (fun _ _ => by positivity)
  refine le_trans (h ?_) ?_
  · intro S hs
    obtain ⟨v,hv,he,hm⟩ := hL S hs
    refine ⟨⟨v,S.erase v⟩,mem_sigma.mpr ⟨hv,hm⟩,he,?_⟩
    change x^S.card ≤ x * x^(S.erase v).card
    have hh : (S.erase v).card + 1 = S.card :=
      (card_insert_of_notMem (notMem_erase v S)).symm.trans (congrArg card he)
    rw [←pow_succ',hh]
  rw [sum_sigma,mul_comm (x/3),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v _
  change ∑ S ∈ (L v).powerset.erase ∅, x * x^S.card ≤ x/3
  rw [←mul_sum,power_sum]
  have hv : ((L v).card:ℝ) * x ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl v) hx).trans hd
  exact (mul_le_mul_of_nonneg_left (small_binomial hx hv) hx).trans_eq (by ring)

end
end Flagship.Containers.Routing.Cross
