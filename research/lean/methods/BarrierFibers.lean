import BarrierBlocks

/-!
# Product law with the second block conditioned on the first
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem law_split (hd : Disjoint W D) (t : ℝ) (K : Graph V) :
    Sprinkle.Z K (W ∪ D) t ∅ =
      op W (odds t) (Sprinkle.Z K D t) / (Real.exp t)^W.card := by
  rw [start,law,op,split_cube hd,card_union_of_disjoint hd,pow_add,op]
  unfold Sprinkle.Z law op
  simp only [←mul_div_assoc,←sum_div]
  rw [div_div]
  apply congrArg₂ (· / ·)
  · apply sum_congr rfl
    intro X hx
    rw [mul_sum]
    apply sum_congr rfl
    intro Y hy
    rw [card_union_of_disjoint (hd.mono (mem_powerset.mp hx) (mem_powerset.mp hy)),pow_add]
    ring
  · ring

theorem just_empty (t u : ℝ)
    (h : ∀ Y ⊆ D, Legal K (X ∪ Y) → Y = ∅) :
    Sprinkle.Z K D t X = Real.exp (D.card*(u-t)) * Sprinkle.Z K D u X := by
  by_cases hx : Legal K X
  · have hh (b : ℝ) : Sprinkle.Z K D b X = 1 / (Real.exp b)^D.card := by
      rw [Sprinkle.Z,law,op,sum_eq_single ∅]
      · simp [okay,hx]
      · intro Y hy hn
        exact mul_eq_zero_of_right _ (if_neg (fun hl => hn (h Y (mem_powerset.mp hy) hl)))
      · simp
    rw [hh,hh,mul_sub,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul]
    field_simp
  · rw [Z_zero hx,Z_zero hx,mul_zero]

theorem below_level (hd : Disjoint W D) (s : ℕ) (t : ℝ) :
    Sprinkle.Z (W.powersetCard (s+1)) (W ∪ D) t ∅ =
      trunc W s (odds t) / (Real.exp t)^W.card := by
  rw [law_split hd,op,trunc,chunk,sum_filter]
  apply congrArg (· / ((Real.exp t)^W.card))
  apply sum_congr rfl
  intro X hx
  have hx' := mem_powerset.mp hx
  have h₁ : Sprinkle.Z (W.powersetCard (s+1)) D t X = if X.card ≤ s then 1 else 0 := by
    rw [Sprinkle.Z,←law_const D t (if X.card ≤ s then 1 else 0)]
    apply law_congr
    intro Y hy
    have hh : (X ∪ Y) ∩ W = X := by
      ext v
      have hm : v ∈ Y → v ∉ W := fun h => disjoint_left.mp hd.symm (hy h)
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h₀,hW⟩ => h₀.resolve_right fun h => hm h hW,
        fun h => ⟨Or.inl h,hx' h⟩⟩
    simp only [okay,level_legal,hh,Nat.lt_succ_iff]
  simp [h₁]

end
end Flagship.Containers.Routing.RatioBound.Barrier
