import BarrierMass

/-!
# An upper bound depending on the size of the core intersection
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def envelope (W D : Finset V) (k s : ℕ) (t p : ℝ) (S : Finset V) :=
  (if S.card ≤ s then base W p t * 12^k else 0) +
    (if S.card ≤ k-1 then base W p t * (base D p t * 12^k) else 0)

theorem envelope_bound (g : Params W D k s p t) (hS : S ⊆ W) (hY : Y ⊆ D) :
    score (family W D k s) (W ∪ D) t p (S ∪ Y) ≤ envelope W D k s t p S := by
  have hb := base_pos W p t
  have hD := base_pos D p t
  have he : (S ∪ Y) ∩ W = S := by
    ext v
    have hm : v ∈ Y → v ∉ W := fun h => disjoint_left.mp g.sep.symm (hY h)
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h₀,hW⟩ => h₀.resolve_right fun h => hm h hW,
      fun h => ⟨Or.inl h,hS h⟩⟩
  rw [envelope]
  split
  · apply (general g _).trans
    apply le_add_of_nonneg_right
    split <;> positivity
  · rename_i hs
    rw [zero_add]
    split
    · exact penalized g (by rwa [he,lt_iff_not_ge])
    · rename_i hk
      have hh : ¬ Legal (family W D k s) (S ∪ Y) := by
        rw [clear,he];omega
      rw [score,val_zero hh]

omit [DecidableEq V] in
theorem envelope_total (W D : Finset V) (k s : ℕ) (a t p : ℝ) :
    op W (odds a) (envelope W D k s t p) =
      base W p t * 12^k * (trunc W s (odds a) + base D p t * trunc W (k-1) (odds a)) := by
  rw [op,trunc,trunc,chunk,chunk,sum_filter,sum_filter]
  simp only [envelope,mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  split_ifs <;> ring

theorem mass_top (g : Params W D k s p t) (ha : 0 ≤ a) :
    total (family W D k s) (W ∪ D) a t p ≤
      Real.exp (D.card*a) * (base W p t * 12^k *
        (trunc W s (odds a) + base D p t * trunc W (k-1) (odds a))) := by
  rw [←envelope_total,Real.exp_nat_mul,←odds_one,←cube_eval,total,op,op,split_cube g.sep,
    mul_comm, sum_mul]
  apply sum_le_sum
  intro S hS
  rw [mul_sum]
  apply sum_le_sum
  intro Y hY
  have h₁ := mem_powerset.mp hS
  have h₂ := mem_powerset.mp hY
  rw [card_union_of_disjoint (g.sep.mono h₁ h₂),pow_add,mul_right_comm (odds a ^ S.card)
    (envelope W D k s t p S)]
  exact mul_le_mul_of_nonneg_left (envelope_bound g h₁ h₂)
    (mul_nonneg (pow_nonneg (odds_nonneg ha) _) (pow_nonneg (odds_nonneg ha) _))

end
end Flagship.Containers.Routing.RatioBound.Barrier
