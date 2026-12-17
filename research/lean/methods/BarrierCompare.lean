import BarrierTotal

/-!
# The comparison on each side of the cutoff
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def bump (W : Finset V) (s : ℕ) (p t : ℝ) :=
  trunc W s (odds t) / trunc W s (odds (p/4))

omit [DecidableEq V] in
theorem one_le_bump (g : Params W D k s p t) : 1 ≤ bump W s p t := by
  have hu := odds_nonneg (by linarith [g.hp] : (0:ℝ) ≤ p/4)
  exact (one_le_div (trunc_pos hu W s)).mpr (trunc_le hu g.odds_order W s)

theorem short_part (g : Params W D k s p t) (K : Graph V) :
    chunk W s (odds t) (Sprinkle.Z K D t) ≤
    bump W s p t * chunk W s (odds (p/4)) (Sprinkle.Z K D (p/4)) := by
  have hu : (0:ℝ) ≤ p/4 := by linarith [g.hp]
  apply le_trans (b:=chunk W s (odds t) (Sprinkle.Z K D (p/4)))
  · apply sum_le_sum
    exact fun X _ => mul_le_mul_of_nonneg_left (decay hu g.early _ _ _)
      (pow_nonneg (odds_nonneg g.positive.le) _)
  rw [bump,div_mul_eq_mul_div,le_div_iff₀ (trunc_pos (odds_nonneg hu) W s),
      mul_comm (trunc W s (odds t))]
  exact truncated_order (Z_anti hu K D) (odds_nonneg hu) g.odds_order _ _

theorem whole (g : Params W D k s p t) (hD : base D p t * 12^k ≤ 1)
    (ha : Allows (family W D k s) (W ∪ D) X K) :
    ratio K (W ∪ D) t (p/4) ≤ base W p t * bump W s p t := by
  have hu : (0:ℝ) ≤ p/4 := by linarith [g.hp]
  have hb := one_le_bump g
  apply raw_bound g.sep g.hp (zero_le_one.trans hb)
  rw [op,op,← sum_filter_add_sum_filter_not W.powerset (fun S => S.card ≤ s),
    ← sum_filter_add_sum_filter_not W.powerset (fun S => S.card ≤ s)
      (fun S => odds (p/4) ^ S.card * Sprinkle.Z K D (p/4) S),mul_add]
  apply add_le_add (short_part g K)
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  obtain ⟨hh,hc⟩ := mem_filter.mp hS
  exact (charged g ha (mem_powerset.mp hh) (Or.inl (lt_of_not_ge hc))).trans
    (mul_le_mul_of_nonneg_right (hD.trans hb)
      (mul_nonneg (pow_nonneg (odds_nonneg hu) _) (Z_nonneg hu _ _ _)))

end
end Flagship.Containers.Routing.RatioBound.Barrier
