import ShallowLocal

/-!
# The cost of all nonempty subsets of a single trace
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem binary (j : ℕ) : 2^(j+1) ≤ (3:ℕ)^j + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp : 0 < (3:ℕ)^j := by positivity
    rw [pow_succ (2:ℕ),pow_succ (3:ℕ)]
    omega

theorem choices (hn : T.Nonempty) :
    ((T.powerset.erase ∅).card : ℝ) ≤ 3^(T.card-1) := by
  have hp := card_pos.mpr hn
  have h := binary (T.card-1)
  rw [Nat.sub_add_cancel hp] at h
  rw [card_erase_of_mem (by simp : ∅ ∈ T.powerset),card_powerset]
  have hk := Nat.sub_le_iff_le_add.mpr h
  exact_mod_cast hk

omit [DecidableEq V] in
theorem entry (hq : 0 ≤ q) (hb : 0 < b) (hb' : b ≤ 1) (hw : b ≤ w)
    (hn : F.Nonempty) (hs : F ⊆ T) :
    w * (q^T.card / w^F.card) ≤ q * (q/b)^(T.card-1) := by
  have hw' := hb.trans_le hw
  have h₁ : b^(T.card-1) ≤ w^(F.card-1) :=
    (pow_le_pow_of_le_one hb.le hb' (Nat.sub_le_sub_right (card_le_card hs) 1)).trans
      (pow_le_pow_left₀ hb.le hw _)
  have he : w^(F.card-1)*w = w^F.card := by
    rw [←pow_succ,Nat.sub_add_cancel (card_pos.mpr hn)]
  have he' : q*q^(T.card-1) = q^T.card := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (card_pos.mpr (hn.mono hs))]
  rw [div_pow,←mul_div_assoc q,he',←he,←mul_div_assoc,mul_comm w,mul_div_mul_right _ _ hw'.ne']
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h₁

theorem one_view (hq : 0 ≤ q) (hb : 0 < b) (hb' : b ≤ 1) (hw : b ≤ w)
    (hn : T.Nonempty) :
    (∑ F ∈ T.powerset.erase ∅, w * (q^T.card / w^F.card)) ≤
      q * (3*q/b)^(T.card-1) := by
  refine (sum_le_sum (s:=T.powerset.erase ∅) (fun F h =>
    entry hq hb hb' hw (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
      (mem_powerset.mp (mem_erase.mp h).2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (choices hn) (by positivity)).trans_eq ?_
  rw [mul_div_assoc,mul_pow]
  ring

end
end Flagship.Containers.Routing.Traces
