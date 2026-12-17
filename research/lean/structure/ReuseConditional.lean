import ReusePrice

/-!
# Paying once for a repeated variable
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {L : Finset (V × Fin m) → Prop}
variable {O M K D₀ : Finset (V × Fin m)} {J₀ : Graph (V × Fin m)}

theorem blank (h : S ⊆ W) (a : ℝ) :
    accept W a (fun Y => Disjoint Y S) = Real.exp (-(a*S.card)) := by
  have he : law S a (testFn (fun Y => Disjoint Y S)) = Real.exp (-(a*S.card)) := by
    unfold law op
    rw [sum_eq_single_of_mem ∅ (by simp)]
    · rw [Real.exp_neg,mul_comm a,Real.exp_nat_mul]
      simp [testFn]
    intro Y hy hy'
    rw [mem_powerset] at hy
    have hn : ¬ Disjoint Y S := fun h => hy' ((disjoint_self_iff_empty _).mp (h.mono_right hy))
    simp [testFn,hn]
  have hd : Disjoint (W \ S) S := sdiff_disjoint
  unfold accept
  conv_lhs => rw [←sdiff_union_of_subset h]
  rw [law_product hd (f:=fun _ => 1) (g:=testFn (fun Y => Disjoint Y S)) ?_,
    law_const,one_mul,he]
  intro X hx Y _
  simp [testFn,disjoint_union_left,hd.mono_left hx]

theorem on_members (hd : K ⊆ sheet m W)
    (hL : ∀ X ⊆ W, Legal H X → L (sheet m X)) (hr : ReadTree L O i)
    (hY : Y ⊆ W) (he : Legal H (downstairs K ∪ Y)) :
    L (K ∪ sheet m Y) := by
  have h₁ := hL _ (union_subset (below.mp hd) hY) he
  rw [sheets] at h₁
  exact hr.down h₁ (union_subset_union (below.mpr Subset.rfl) Subset.rfl)

theorem conditional (hb : Based H W) (hq : 0 ≤ q) (ht : 0 ≤ t) (hy : Heavy q y H)
    (hs : Simple H L) (hL : ∀ X ⊆ W, Legal H X → L (sheet m X)) (hr : ReadTree L O i)
    (ho : O ⊆ sheet m W) (hd : K ⊆ sheet m W)
    (hm : Menu L O (sheet m W) K q (m:ℝ) t c) :
    law W (4*(m:ℝ)^2*q*t) (fun Y => okay H (downstairs K ∪ Y)) ≤
      Real.exp (-(2*(m:ℝ)^2*t*y))*c := by
  obtain ⟨ι,f,D,G,hg,hh,hw⟩ := hm
  let M := fun i Y => testFn (fun Y => Disjoint Y (downstairs (D i))) Y
  have hl : ∀ Y ⊆ W, okay H (downstairs K ∪ Y) ≤ ∑ i, M i Y := by
    intro Y hY
    have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ M i Y := by
      intro i _
      unfold M testFn
      split <;> norm_num
    by_cases hi : Legal H (downstairs K ∪ Y)
    · obtain ⟨i,hi'⟩ := hh _ (up hY _) (on_members hd hL hr hY hi)
      refine le_trans ?_ (single_le_sum (f:=fun j => M j Y) hn (mem_univ i))
      simp [M,testFn,okay,hi,miss_iff.mp hi']
    simpa [okay,hi] using sum_nonneg hn
  refine (law_mono (by positivity : 0 ≤ 4*(m:ℝ)^2*q*t) hl).trans ?_
  rw [law_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hu := below.mp ((hg i).1.trans ho)
  exact (blank hu _).le.trans (charge hb hq hs (hg i) ht hy)

end
end Flagship.Containers.Routing.Reused
