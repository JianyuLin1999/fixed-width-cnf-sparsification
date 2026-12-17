import AdaptiveBudgets

/-!
# Adaptively chosen induced vertex sets and the full range of superlinear budgets
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]


def sendEdge (e : Fin m ↪ Fin n) (S : Edge m k) : Edge n k :=
  ⟨S.val.map e,mem_powersetCard.mpr
    ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp S.property).2⟩⟩

theorem send_inj (e : Fin m ↪ Fin n) : Injective (sendEdge (k:=k) e) :=
  fun _ _ h => Subtype.ext (Finset.map_injective e (congrArg Subtype.val h))

def inducedBits (e : Fin m ↪ Fin n) (x : Edge n k → Bool) :=
  fun i => x (sendEdge e i)

theorem induced_law (μ : Law Bool) (e : Fin m ↪ Fin n) :
    (μ.iid (Edge n k)).Carries (inducedBits e) (μ.iid (Edge m k)) :=
  μ.restrict (send_inj e)

def large (n k m : ℕ) (δ : ℝ) :=
  2*k ≤ m ∧ 4*(m:ℝ)*log n ≤ powerLoss m k δ

theorem scale_large (hm : 2*k ≤ m) (hk : 2 ≤ k)
    (hh : 4*((2:ℝ)^k * k.factorial)*log n ≤ (m:ℝ)^((k:ℝ)-1-δ)) : large n k m δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht := volume_price hm
  rw [rpow_sub hm',rpow_sub hm',rpow_natCast,rpow_one] at hh
  refine ⟨hm,?_⟩
  rw [le_div_iff₀ (by positivity),le_div_iff₀ hm'] at hh
  rw [powerLoss,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^k * k.factorial by positivity)
  exact le_trans (le_of_eq (by ring)) (hh.trans ht)

theorem union_cost (hn : 3 ≤ n) (hk : 2 ≤ k) (hm : m ≤ n) (hh : large n k m δ) :
    (Fintype.card (Fin m ↪ Fin n):ℝ) * ((k*(m:ℝ)^k+1)*(3*exp (-powerLoss m k δ))) ≤
    1/(n:ℝ)^2 := by
  have hu := hh.1
  have hv : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hn' : (1:ℝ) ≤ n := by linarith
  have hc : (Fintype.card (Fin m ↪ Fin n):ℝ) ≤ (n:ℝ)^m := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have ht : k*(m:ℝ)^k + 1 ≤ (n:ℝ)^(k+2) := by
    have he : (k:ℝ)*m^k ≤ (n:ℝ)^(k+1) := by
      rw [pow_succ']
      exact mul_le_mul hk' (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _)
        (by positivity) (by positivity)
    rw [show k+2 = k+1+1 by rfl,pow_succ _ (k+1)]
    nlinarith [one_le_pow₀ (n:=k+1) hn']
  rw [exp_neg,←div_eq_mul_inv,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  apply le_trans _ (exp_le_exp.mpr hh.2)
  have hf : exp (4*(m:ℝ)*log n) = (n:ℝ)^(4*m) := by
    rw [show 4*(m:ℝ) = ↑(4*m:ℕ) by push_cast;rfl,exp_nat_mul,exp_log (by positivity)]
  rw [hf]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (mul_le_mul ht hv (by norm_num) (by positivity)) (by positivity) (by positivity))
    (by positivity))
  rw [←pow_succ,←pow_add,←pow_add]
  exact pow_le_pow_right₀ hn' (by omega)

end
end Typical.Boxes
