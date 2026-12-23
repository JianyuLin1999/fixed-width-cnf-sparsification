import ShallowLaminar

/-!
# Nontrivial deletions within a laminar layer
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem remaining (T : Finset V) :
    8*(many T).card ≤ 3*T.card*2^(T.card-1) := by
  have he := card_union_of_disjoint (separate T)
  rw [←split,card_erase_of_mem (by simp : ∅ ∈ T.powerset),card_powerset,
    first,card_powersetCard,Nat.choose_one_right] at he
  by_cases h : T.card < 6
  · generalize (many T).card = r at he ⊢
    generalize T.card = n at he h ⊢
    interval_cases n <;> norm_num at he ⊢ <;> omega
  have ht : 1 ≤ T.card := by omega
  have hs : 2^T.card = (2:ℕ)^(T.card-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel ht]
  have hw := Nat.mul_le_mul_right ((2:ℕ)^(T.card-1)) (show 16 ≤ 3*T.card by omega)
  omega

def weight (x : ℝ) (k : ℕ) :=
  if k = 0 then 0 else (3/8)*(k+1)*(2*x)^k

theorem layer_cost (hq : 0 ≤ q) (ha : 0 < a) (ha' : a ≤ 1) (hw : a ≤ w)
    (ht : T.Nonempty) :
    (∑ F ∈ many T, w*(q^T.card/w^F.card)) ≤ q*weight (q/a) (T.card-1) := by
  have h₀ := card_pos.mpr ht
  by_cases h : T.card = 1
  · have hz : many T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun F hf => ?_
      have hh := (belong.mp hf).2.trans (card_le_card (belong.mp hf).1)
      omega
    simp [hz,h,weight]
  have hc : ((many T).card : ℝ) ≤ 3/8*T.card*2^(T.card-1) := by
    have h' : (8:ℝ)*(many T).card ≤ 3*T.card*2^(T.card-1) := by exact_mod_cast remaining T
    linarith
  have hu (F : Finset V) (hf : F ∈ many T) :
      w*(q^T.card/w^F.card) ≤ q*(q/a)^(T.card-1) := by
    obtain ⟨hs,hc⟩ := belong.mp hf
    exact entry hq ha ha' hw (card_pos.mp (by omega)) hs
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [weight,if_neg (by omega),Nat.cast_sub h₀,Nat.cast_one,sub_add_cancel,mul_pow]
  ring

end
end Flagship.Containers.Routing.Traces
